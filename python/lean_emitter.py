"""Translate parsed Huawei Ascend MLIR Linalg IR into executable Lean 4 verification tasks."""
from __future__ import annotations

from fractions import Fraction
import shutil
import subprocess
import time
from pathlib import Path
from typing import Dict, List


def _resolve_lake_bin() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    return "lake"

from frontend.package import CasePackage, KernelSide, bind_ascend_launch_args
from frontend.parser import KernelFunc, Stmt


def _lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def _lean_opt_nat(v: int | None) -> str:
    return "none" if v is None else f"some {v}"


def _lean_opt_str(v: str | None) -> str:
    return "none" if v is None else f"some {_lean_str(v)}"


def _float_to_fval(x: float) -> str:
    fr = Fraction(str(x))
    if fr.denominator == 1:
        return f"FVal.finite {{ num := {fr.numerator}, den := 1 }}"
    return f"FVal.finite {{ num := {fr.numerator}, den := {fr.denominator} }}"


def _build_var_map(kf: KernelFunc) -> Dict[str, int]:
    vmap: Dict[str, int] = {}
    nxt = 0
    for p in kf.params:
        vmap[p.name] = nxt
        nxt += 1

    def _visit(stmts: List[Stmt]) -> None:
        nonlocal nxt
        for s in stmts:
            if s.dst is not None and s.dst not in vmap:
                vmap[s.dst] = nxt
                nxt += 1
            if s.op == "scf.if":
                _visit(s.args["then"])

    _visit(kf.body)
    return vmap


def _build_buf_map(pkg: CasePackage) -> Dict[str, int]:
    bmap: Dict[str, int] = {"__sync_block_lock": 0, "__workspace": 1}
    for idx, bname in enumerate(sorted(pkg.buffers.keys()), start=2):
        bmap[bname] = idx
    return bmap


def _emit_int_op(expr: str, vmap: Dict[str, int]) -> str:
    if expr.startswith("%"):
        return f"(.var {vmap[expr]})"
    return f"(.lit ({int(expr)}))"


def _emit_stmt(s: Stmt, vmap: Dict[str, int], indent: str = "    ") -> str:
    op = s.op
    a = s.args
    if op == "arith.constant":
        if a["dtype"] == "f32":
            return f"{indent}.constF32 {vmap[s.dst]} ({_float_to_fval(float(a['value']))})"
        is_idx = "true" if a["dtype"] == "index" else "false"
        return f"{indent}.constInt {vmap[s.dst]} ({int(a['value'])}) {is_idx}"
    if op in {"arith.addi", "arith.subi", "arith.muli", "arith.minsi", "arith.maxsi"}:
        ctor = op.split(".")[1]
        return f"{indent}.scalarBin {vmap[s.dst]} .{ctor} {vmap[a['lhs']]} {vmap[a['rhs']]}"
    if op == "arith.cmpi":
        return f"{indent}.cmpiSlt {vmap[s.dst]} {vmap[a['lhs']]} {vmap[a['rhs']]}"
    if op in {"arith.extsi", "arith.trunci", "arith.index_cast", "arith.sitofp"}:
        cmap = {"extsi": "extsi", "trunci": "trunci", "index_cast": "indexCast", "sitofp": "sitofp"}
        return f"{indent}.cast {vmap[s.dst]} .{cmap[op.split('.')[1]]} {vmap[a['src']]}"
    if op == "memref.reinterpret_cast":
        return (
            f"{indent}.memrefReinterpretCast {vmap[s.dst]} {vmap[a['src']]} "
            f"{_emit_int_op(str(a['offset']), vmap)} {int(a['size'])} {_emit_int_op(str(a['stride']), vmap)}"
        )
    if op == "memref.alloc":
        is_flt = "true" if a["dtype"] == "f32" else "false"
        return f"{indent}.memrefAlloc {vmap[s.dst]} {int(a['size'])} {is_flt}"
    if op == "memref.subview":
        return (
            f"{indent}.memrefSubview {vmap[s.dst]} {vmap[a['src']]} "
            f"{_emit_int_op(str(a['offset']), vmap)} {_emit_int_op(str(a['size']), vmap)} {int(a['stride'])}"
        )
    if op == "memref.copy":
        return f"{indent}.memrefCopy {vmap[a['src']]} {vmap[a['dst']]}"
    if op == "bufferization.to_tensor":
        return f"{indent}.bufToTensor {vmap[s.dst]} {vmap[a['src']]}"
    if op == "tensor.empty":
        return f"{indent}.tensorEmpty {vmap[s.dst]} {int(a['size'])}"
    if op == "linalg.fill_memref":
        return f"{indent}.linalgFillMemRef {vmap[a['val']]} {vmap[a['out']]}"
    if op == "linalg.fill_tensor":
        return f"{indent}.linalgFillTensor {vmap[s.dst]} {vmap[a['val']]} {int(a['size'])}"
    if op in {"arith.addf", "arith.subf", "arith.mulf", "arith.maxnumf", "arith.minnumf"}:
        ctor = op.split(".")[1]
        return f"{indent}.tensorBin {vmap[s.dst]} .{ctor} {vmap[a['lhs']]} {vmap[a['rhs']]}"
    if op == "math.absf":
        return f"{indent}.tensorAbsF {vmap[s.dst]} {vmap[a['src']]}"
    if op == "arith.cmpf":
        return f"{indent}.tensorCmpF {vmap[s.dst]} .{a['pred']} {vmap[a['lhs']]} {vmap[a['rhs']]}"
    if op == "arith.ori":
        return f"{indent}.tensorOri {vmap[s.dst]} {vmap[a['lhs']]} {vmap[a['rhs']]}"
    if op == "arith.select":
        return f"{indent}.tensorSelect {vmap[s.dst]} {vmap[a['cond']]} {vmap[a['t']]} {vmap[a['f']]}"
    if op == "scf.if":
        unlikely = "true" if a["unlikely"] else "false"
        inner = ",\n".join(_emit_stmt(sub, vmap, indent + "  ") for sub in a["then"])
        return f"{indent}.scfIf {vmap[a['cond']]} [\n{inner}\n{indent}] {unlikely}"
    if op == "tensor.extract_slice":
        return (
            f"{indent}.tensorExtractSlice {vmap[s.dst]} {vmap[a['src']]} "
            f"{_emit_int_op(str(a['offset']), vmap)} {_emit_int_op(str(a['size']), vmap)} {int(a['stride'])}"
        )
    if op == "bufferization.materialize_in_destination":
        return f"{indent}.bufMaterialize {vmap[a['src']]} {vmap[a['dst']]}"
    if op == "return":
        return f"{indent}.ret"
    raise ValueError(f"Cannot emit Lean AST for op {op}")


def emit_kernel_def(def_name: str, kf: KernelFunc, vmap: Dict[str, int]) -> str:
    params_lines = []
    for p in kf.params:
        if p.is_memref:
            kind = f".memref {_lean_str(p.dtype)} ({_lean_opt_nat(p.divisibility)}) ({_lean_opt_nat(p.tensor_kind)})"
        elif p.dtype == "f32":
            kind = ".scalarF32"
        else:
            kind = ".scalarI32"
        params_lines.append(f"    {{ name := {_lean_str(p.name)}, kind := {kind} }}")
    params_block = ",\n".join(params_lines)
    body_block = ",\n".join(_emit_stmt(s, vmap) for s in kf.body)
    attrs = (
        f"{{ syncBlockLockArgIdx := {_lean_opt_nat(kf.attrs.sync_block_lock_arg_idx)}, "
        f"workspaceArgIdx := {_lean_opt_nat(kf.attrs.workspace_arg_idx)}, "
        f"mixMode := {_lean_opt_str(kf.attrs.mix_mode)}, "
        f"parallelMode := {_lean_opt_str(kf.attrs.parallel_mode)}, "
        f"globalKernel := {_lean_opt_str(kf.attrs.global_kernel)} }}"
    )
    return (
        f"def {def_name} : KernelFunc :=\n"
        f"  {{ name := {_lean_str(kf.name)}\n"
        f"  , params := [\n{params_block}\n    ]\n"
        f"  , attrs := {attrs}\n"
        f"  , body := [\n{body_block}\n    ]\n"
        f"  }}\n"
    )


def _emit_env_def(
    env_name: str, side: KernelSide, buffers_spec: Dict[str, dict], vmap: Dict[str, int], bmap: Dict[str, int]
) -> str:
    bound = bind_ascend_launch_args(side, side.grid, [0, 0, 0])
    entries: List[str] = []
    for k, desc in bound.items():
        vid = vmap[k]
        if desc[0] == "memref":
            buf_name = desc[1]
            bid = bmap[buf_name]
            cap = 4 if buf_name.startswith("__") else int(buffers_spec[buf_name]["storage_elements"])
            entries.append(
                f"  ({vid}, .view {{ bufId := {bid}, offset := 0, sizes := [{cap}], strides := [1] }})"
            )
        else:
            ty = desc[1]
            val = desc[2]
            if ty == "fp32":
                entries.append(f"  ({vid}, .scalar (.f32 ({_float_to_fval(float(val))})))")
            else:
                entries.append(f"  ({vid}, .scalar (.i32 ({int(val)})))")
    return f"def {env_name} : Env := [\n" + ",\n".join(entries) + "\n]\n"


def _emit_store_def(
    store_name: str, pkg: CasePackage, override_inputs: Dict[str, str], bmap: Dict[str, int]
) -> str:
    entries: List[str] = [
        f"  ({bmap['__sync_block_lock']}, List.replicate 4 (.i32 0))",
        f"  ({bmap['__workspace']}, List.replicate 4 (.i32 0))",
    ]
    for bname, binfo in pkg.buffers.items():
        bid = bmap[bname]
        cap = int(binfo["storage_elements"])
        if bname in override_inputs:
            entries.append(f"  ({bid}, {override_inputs[bname]})")
        else:
            init = ".f32 FVal.zero" if "float" in binfo["dtype"] else ".i32 0"
            entries.append(f"  ({bid}, List.replicate {cap} ({init}))")
    return f"def {store_name} : BufferStore := [\n" + ",\n".join(entries) + "\n]\n"


def _run_lake_lean(task_file: Path, linalg_root: Path, proof_module: str | None) -> Dict[str, object]:
    t0 = time.monotonic()
    proc = subprocess.run(
        [_resolve_lake_bin(), "env", "lean", str(task_file)],
        cwd=str(linalg_root),
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = round(time.monotonic() - t0, 3)
    return {
        "lean_task_file": str(task_file),
        "lean_exit_code": proc.returncode,
        "lean_checked": proc.returncode == 0,
        "elapsed_sec": elapsed,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
        "curated_proof_module": proof_module,
    }


def emit_and_check_lean(pkg: CasePackage, out_dir: Path, linalg_root: Path) -> Dict[str, object]:
    """Emit standalone Lean 4 verification task from parsed Ascend Linalg IR and run `lake env lean`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    task_file = out_dir / "VerifyTask.lean"
    bmap = _build_buf_map(pkg)
    out_bid = bmap["output0"]

    lines = [
        "import LinalgVerify",
        "",
        "open LinalgVerify",
        "set_option maxRecDepth 2048",
        "",
    ]

    if pkg.mode == "pair":
        assert pkg.before is not None and pkg.after is not None
        vb = _build_var_map(pkg.before.kernel)
        va = _build_var_map(pkg.after.kernel)
        lines.append(emit_kernel_def("beforeKernel", pkg.before.kernel, vb))
        lines.append(emit_kernel_def("afterKernel", pkg.after.kernel, va))
        lines.append(_emit_env_def("beforeEnv", pkg.before, pkg.buffers, vb, bmap))
        lines.append(_emit_env_def("afterEnv", pkg.after, pkg.buffers, va, bmap))

        if set(pkg.inputs) == {"input0", "input1"}:
            lines.append(_emit_store_def("finiteStore", pkg, {
                "input0": "[.f32 (FVal.ofInt (-2)), .f32 FVal.zero, .f32 (FVal.ofInt 3)]",
                "input1": "[.f32 (FVal.ofInt 1), .f32 (FVal.ofInt (-4)), .f32 (FVal.ofInt 2)]",
            }, bmap))
        else:
            lines.append(_emit_store_def("finiteStore", pkg, {
                "input0": "[.f32 (FVal.ofInt (-1)), .f32 (.finite QVal.half), .f32 (FVal.ofInt 2)]",
            }, bmap))
            lines.append(_emit_store_def("nanStore", pkg, {
                "input0": "[.f32 .nan, .f32 FVal.zero, .f32 FVal.zero]",
            }, bmap))

        lines.extend([
            "def sameOutput (s0 : BufferStore) : Bool :=",
            f"  match denoteOutput beforeKernel beforeEnv s0 {out_bid}, denoteOutput afterKernel afterEnv s0 {out_bid} with",
            "  | .ok ob, .ok oa => listBeq ob oa",
            "  | _, _ => false",
            "",
            "theorem emitted_finite_probe_equiv : sameOutput finiteStore = true := by decide",
            "",
        ])
        if pkg.case_id == "flagos_flaggems_clamp":
            lines.extend([
                "theorem emitted_nan_probe_diff : sameOutput nanStore = false := by decide",
                f"abbrev curatedUniversalFinite := @_root_.{pkg.proof_module}.finite_inputs_equivalent",
                f"abbrev curatedNanWitness := @_root_.{pkg.proof_module}.nan_counterexample_diff",
                "",
            ])
        else:
            lines.extend([
                f"abbrev curatedUniversalSym := @_root_.{pkg.proof_module}.universal_symbolic_equiv",
                "",
            ])
    else:
        assert pkg.kernel is not None
        vk = _build_var_map(pkg.kernel.kernel)
        lines.append(emit_kernel_def("ascendDiagKernel", pkg.kernel.kernel, vk))
        lines.append(_emit_env_def("diagEnv", pkg.kernel, pkg.buffers, vk, bmap))
        lines.append(_emit_store_def("diagStore", pkg, {
            "input0": "(List.range 60).map (fun (i : Nat) => .i32 (100 + Int.ofNat i))",
        }, bmap))
        lines.extend([
            "def diagMatchesSpec : Bool :=",
            f"  match denoteOutput ascendDiagKernel diagEnv diagStore {out_bid} with",
            "  | .ok out => out == ((diagSpec ((List.range 60).map (fun (i : Nat) => 100 + Int.ofNat i)) 6 10 10 6).map .i32)",
            "  | .error _ => false",
            "",
            "theorem emitted_diag_safe_and_matches_spec : diagMatchesSpec = true := by decide",
            f"abbrev curatedParametricSafety := @_root_.{pkg.proof_module}.parametric_diag_read_in_bounds",
            "",
        ])
        if pkg.oob_control is not None:
            vo = _build_var_map(pkg.oob_control.kernel)
            lines.append(emit_kernel_def("ascendDiagOobKernel", pkg.oob_control.kernel, vo))
            lines.extend([
                "def diagOobFails : Bool :=",
                f"  match denoteOutput ascendDiagOobKernel diagEnv diagStore {out_bid} with",
                "  | .error (.outOfBounds _ _ _ _) => true",
                "  | _ => false",
                "",
                "theorem emitted_diag_oob_caught : diagOobFails = true := by decide",
                "",
            ])

    task_file.write_text("\n".join(lines), encoding="utf-8")
    return _run_lake_lean(task_file, linalg_root, pkg.proof_module)


def emit_and_check_custom_lean(
    pkg: CasePackage, screen_result: Dict[str, object], out_dir: Path, linalg_root: Path
) -> Dict[str, object]:
    """Emit standalone Lean 4 verification task for live-edited custom MLIR and run `lake env lean`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    task_file = out_dir / "VerifyTask.lean"
    bmap = _build_buf_map(pkg)
    out_bid = bmap["output0"]
    verdict = str(screen_result.get("verdict", ""))

    lines = [
        "import LinalgVerify",
        "",
        "open LinalgVerify",
        "set_option maxRecDepth 2048",
        "",
    ]

    if pkg.mode == "pair":
        assert pkg.before is not None and pkg.after is not None
        vb = _build_var_map(pkg.before.kernel)
        va = _build_var_map(pkg.after.kernel)
        lines.append(emit_kernel_def("beforeKernel", pkg.before.kernel, vb))
        lines.append(emit_kernel_def("afterKernel", pkg.after.kernel, va))
        lines.append(_emit_env_def("beforeEnv", pkg.before, pkg.buffers, vb, bmap))
        lines.append(_emit_env_def("afterEnv", pkg.after, pkg.buffers, va, bmap))

        if set(pkg.inputs) == {"input0", "input1"}:
            lines.append(_emit_store_def("finiteStore", pkg, {
                "input0": "[.f32 (FVal.ofInt (-2)), .f32 FVal.zero, .f32 (FVal.ofInt 3)]",
                "input1": "[.f32 (FVal.ofInt 1), .f32 (FVal.ofInt (-4)), .f32 (FVal.ofInt 2)]",
            }, bmap))
            lines.append(_emit_store_def("nanStore", pkg, {
                "input0": "[.f32 .nan, .f32 .posInf, .f32 FVal.zero]",
                "input1": "[.f32 FVal.one, .f32 FVal.zero, .f32 FVal.one]",
            }, bmap))
        else:
            lines.append(_emit_store_def("finiteStore", pkg, {
                "input0": "[.f32 (FVal.ofInt (-1)), .f32 (.finite QVal.half), .f32 (FVal.ofInt 2)]",
            }, bmap))
            lines.append(_emit_store_def("nanStore", pkg, {
                "input0": "[.f32 .nan, .f32 FVal.zero, .f32 FVal.zero]",
            }, bmap))

        lines.extend([
            "def sameOutput (s0 : BufferStore) : Bool :=",
            f"  match denoteOutput beforeKernel beforeEnv s0 {out_bid}, denoteOutput afterKernel afterEnv s0 {out_bid} with",
            "  | .ok ob, .ok oa => listBeq ob oa",
            "  | _, _ => false",
            "",
        ])
        if verdict == "SAFE_AND_EQUIVALENT":
            lines.extend([
                "theorem custom_finite_probe_equiv : sameOutput finiteStore = true := by decide",
                "theorem custom_special_probe_equiv : sameOutput nanStore = true := by decide",
                "",
            ])
        elif verdict == "COUNTEREXAMPLE_OUTPUT_DIFF":
            cx = screen_result.get("counterexample") or {}
            probe_name = cx.get("probe", "") if isinstance(cx, dict) else ""
            if "nan" in str(probe_name) or "ieee" in str(probe_name):
                lines.extend([
                    "theorem custom_finite_probe_equiv : sameOutput finiteStore = true := by decide",
                    "theorem custom_special_probe_diff : sameOutput nanStore = false := by decide",
                    "",
                ])
            else:
                lines.extend([
                    "theorem custom_finite_probe_diff : sameOutput finiteStore = false := by decide",
                    "",
                ])
        elif verdict == "BOUNDS_VIOLATION":
            if screen_result.get("before_error"):
                lines.extend([
                    "def customBeforeOob : Bool :=",
                    f"  match denoteOutput beforeKernel beforeEnv finiteStore {out_bid} with",
                    "  | .error (.outOfBounds _ _ _ _) => true",
                    "  | _ => false",
                    "theorem custom_before_oob_caught : customBeforeOob = true := by decide",
                    "",
                ])
            if screen_result.get("after_error"):
                lines.extend([
                    "def customAfterOob : Bool :=",
                    f"  match denoteOutput afterKernel afterEnv finiteStore {out_bid} with",
                    "  | .error (.outOfBounds _ _ _ _) => true",
                    "  | _ => false",
                    "theorem custom_after_oob_caught : customAfterOob = true := by decide",
                    "",
                ])
    else:
        assert pkg.kernel is not None
        vk = _build_var_map(pkg.kernel.kernel)
        lines.append(emit_kernel_def("customKernel", pkg.kernel.kernel, vk))
        lines.append(_emit_env_def("customEnv", pkg.kernel, pkg.buffers, vk, bmap))
        lines.append(_emit_store_def("customStore", pkg, {
            "input0": "(List.range 60).map (fun (i : Nat) => .i32 (100 + Int.ofNat i))",
        }, bmap))
        if verdict == "SAFE_AND_SPEC_EQUIVALENT":
            lines.extend([
                "def customDiagMatchesSpec : Bool :=",
                f"  match denoteOutput customKernel customEnv customStore {out_bid} with",
                "  | .ok out => out == ((diagSpec ((List.range 60).map (fun (i : Nat) => 100 + Int.ofNat i)) 6 10 10 6).map .i32)",
                "  | .error _ => false",
                "theorem custom_diag_safe_and_matches_spec : customDiagMatchesSpec = true := by decide",
                "",
            ])
        elif verdict == "BOUNDS_VIOLATION":
            lines.extend([
                "def customKernelOob : Bool :=",
                f"  match denoteOutput customKernel customEnv customStore {out_bid} with",
                "  | .error (.outOfBounds _ _ _ _) => true",
                "  | _ => false",
                "theorem custom_kernel_oob_caught : customKernelOob = true := by decide",
                "",
            ])

    task_text = "\n".join(lines)
    task_file.write_text(task_text, encoding="utf-8")
    res = _run_lake_lean(task_file, linalg_root, None)
    res["task_source"] = task_text
    return res
