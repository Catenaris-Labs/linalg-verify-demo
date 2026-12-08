"""Reference MLIR Linalg evaluator with strict MemRef bounds checking & IEEE-754 probes."""
from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Any, Dict, List, Optional, Tuple

from frontend.package import CasePackage, KernelSide, bind_ascend_launch_args
from frontend.parser import KernelFunc, Stmt


class LinalgBoundsError(RuntimeError):
    """Raised when a MemRef or Tensor view access goes out of bounds."""

    def __init__(self, op: str, buf_id: str, addr: int, capacity: int) -> None:
        super().__init__(f"{op}: buffer '{buf_id}' address {addr} out of bounds [0, {capacity})")
        self.op = op
        self.buf_id = buf_id
        self.addr = addr
        self.capacity = capacity


@dataclass
class MemRefView:
    buf_id: str
    offset: int
    sizes: List[int]
    strides: List[int]

    def addr_at(self, k: int) -> int:
        return self.offset + k * self.strides[0]


@dataclass
class EvalResult:
    ok: bool
    outputs: Dict[str, List[Any]] = field(default_factory=dict)
    error: Optional[str] = None
    accesses: List[Tuple[str, str, int, int]] = field(default_factory=list)


def _isnan(v: Any) -> bool:
    return isinstance(v, float) and math.isnan(v)


def _f_maxnum(a: float, b: float) -> float:
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    return max(a, b)


def _f_minnum(a: float, b: float) -> float:
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    return min(a, b)


def _f_cmp(pred: str, a: float, b: float) -> bool:
    if pred == "ogt":
        return (not math.isnan(a)) and (not math.isnan(b)) and a > b
    if pred == "olt":
        return (not math.isnan(a)) and (not math.isnan(b)) and a < b
    if pred == "une":
        return math.isnan(a) or math.isnan(b) or (a != b)
    raise ValueError(f"Unsupported cmpf predicate: {pred}")


def _elem_equiv(a: Any, b: Any) -> bool:
    if isinstance(a, float) or isinstance(b, float):
        fa, fb = float(a), float(b)
        if math.isnan(fa) and math.isnan(fb):
            return True
        if math.isnan(fa) or math.isnan(fb):
            return False
        return fa == fb
    return a == b


def _check_view_bounds(
    op: str, view: MemRefView, store: Dict[str, List[Any]], accesses: List[Tuple[str, str, int, int]]
) -> List[Any]:
    buf = store[view.buf_id]
    cap = len(buf)
    size = view.sizes[0]
    for k in range(size):
        addr = view.addr_at(k)
        if addr < 0 or addr >= cap:
            raise LinalgBoundsError(op, view.buf_id, addr, cap)
        accesses.append((op, view.buf_id, addr, cap))
    return buf


def _exec_stmts(
    stmts: List[Stmt],
    env: Dict[str, Any],
    store: Dict[str, List[Any]],
    alloc_counter: List[int],
    accesses: List[Tuple[str, str, int, int]],
) -> bool:
    for s in stmts:
        op = s.op
        a = s.args
        if op == "return":
            return True
        if op == "arith.constant":
            env[s.dst] = a["value"]
        elif op in {"arith.addi", "arith.subi", "arith.muli", "arith.minsi", "arith.maxsi"}:
            x, y = int(env[a["lhs"]]), int(env[a["rhs"]])
            if op == "arith.addi":
                env[s.dst] = x + y
            elif op == "arith.subi":
                env[s.dst] = x - y
            elif op == "arith.muli":
                env[s.dst] = x * y
            elif op == "arith.minsi":
                env[s.dst] = min(x, y)
            else:
                env[s.dst] = max(x, y)
        elif op == "arith.cmpi":
            x, y = int(env[a["lhs"]]), int(env[a["rhs"]])
            if a["pred"] != "slt":
                raise ValueError(f"Unsupported cmpi predicate: {a['pred']}")
            env[s.dst] = x < y
        elif op in {"arith.extsi", "arith.trunci", "arith.index_cast"}:
            env[s.dst] = int(env[a["src"]])
        elif op == "arith.sitofp":
            env[s.dst] = float(int(env[a["src"]]))
        elif op == "memref.reinterpret_cast":
            base_v: MemRefView = env[a["src"]]
            off_expr = str(a["offset"])
            stride_expr = str(a["stride"])
            off = int(env[off_expr]) if off_expr.startswith("%") else int(off_expr)
            stride = int(env[stride_expr]) if stride_expr.startswith("%") else int(stride_expr)
            env[s.dst] = MemRefView(base_v.buf_id, off, [int(a["size"])], [stride])
        elif op == "memref.alloc":
            idx = alloc_counter[0]
            alloc_counter[0] += 1
            buf_id = f"__alloc_{idx}"
            size = int(a["size"])
            init = 0.0 if a["dtype"] == "f32" else 0
            store[buf_id] = [init] * size
            env[s.dst] = MemRefView(buf_id, 0, [size], [1])
        elif op == "memref.subview":
            src_v: MemRefView = env[a["src"]]
            off_expr = str(a["offset"])
            sz_expr = str(a["size"])
            off = int(env[off_expr]) if off_expr.startswith("%") else int(off_expr)
            sz = int(env[sz_expr]) if sz_expr.startswith("%") else int(sz_expr)
            if sz < 0:
                raise LinalgBoundsError("memref.subview", src_v.buf_id, sz, len(store[src_v.buf_id]))
            stride = int(a["stride"])
            env[s.dst] = MemRefView(
                src_v.buf_id,
                src_v.offset + off * src_v.strides[0],
                [sz],
                [stride * src_v.strides[0]],
            )
        elif op == "memref.copy":
            sv: MemRefView = env[a["src"]]
            dv: MemRefView = env[a["dst"]]
            sbuf = _check_view_bounds("memref.copy(src)", sv, store, accesses)
            vals = [sbuf[sv.addr_at(k)] for k in range(sv.sizes[0])]
            dbuf = _check_view_bounds("memref.copy(dst)", dv, store, accesses)
            if len(vals) != dv.sizes[0]:
                raise ValueError(f"memref.copy size mismatch: {len(vals)} != {dv.sizes[0]}")
            for k, val in enumerate(vals):
                dbuf[dv.addr_at(k)] = val
        elif op == "bufferization.to_tensor":
            sv: MemRefView = env[a["src"]]
            sbuf = _check_view_bounds("bufferization.to_tensor", sv, store, accesses)
            env[s.dst] = [sbuf[sv.addr_at(k)] for k in range(sv.sizes[0])]
        elif op == "tensor.empty":
            size = int(a["size"])
            init = 0.0 if a["dtype"] == "f32" else 0
            env[s.dst] = [init] * size
        elif op == "linalg.fill_memref":
            dv: MemRefView = env[a["out"]]
            val = env[a["val"]]
            dbuf = _check_view_bounds("linalg.fill(memref)", dv, store, accesses)
            for k in range(dv.sizes[0]):
                dbuf[dv.addr_at(k)] = val
        elif op == "linalg.fill_tensor":
            env[s.dst] = [env[a["val"]]] * int(a["size"])
        elif op in {"arith.addf", "arith.subf", "arith.mulf", "arith.maxnumf", "arith.minnumf"}:
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            if op == "arith.addf":
                env[s.dst] = [float(x) + float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.subf":
                env[s.dst] = [float(x) - float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.mulf":
                env[s.dst] = [float(x) * float(y) for x, y in zip(lhs, rhs)]
            elif op == "arith.maxnumf":
                env[s.dst] = [_f_maxnum(float(x), float(y)) for x, y in zip(lhs, rhs)]
            else:
                env[s.dst] = [_f_minnum(float(x), float(y)) for x, y in zip(lhs, rhs)]
        elif op == "math.absf":
            env[s.dst] = [abs(float(x)) for x in env[a["src"]]]
        elif op == "arith.cmpf":
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            pred = str(a["pred"])
            env[s.dst] = [_f_cmp(pred, float(x), float(y)) for x, y in zip(lhs, rhs)]
        elif op == "arith.ori":
            lhs, rhs = env[a["lhs"]], env[a["rhs"]]
            env[s.dst] = [bool(x) or bool(y) for x, y in zip(lhs, rhs)]
        elif op == "arith.select":
            cs, ts, fs = env[a["cond"]], env[a["t"]], env[a["f"]]
            env[s.dst] = [tv if c else fv for c, tv, fv in zip(cs, ts, fs)]
        elif op == "scf.if":
            if bool(env[a["cond"]]):
                halted = _exec_stmts(a["then"], env, store, alloc_counter, accesses)
                if halted:
                    return True
        elif op == "tensor.extract_slice":
            src_t: List[Any] = env[a["src"]]
            off_expr = str(a["offset"])
            sz_expr = str(a["size"])
            off = int(env[off_expr]) if off_expr.startswith("%") else int(off_expr)
            sz = int(env[sz_expr]) if sz_expr.startswith("%") else int(sz_expr)
            if off < 0 or off + sz > len(src_t):
                raise LinalgBoundsError("tensor.extract_slice", "<tensor>", off + sz, len(src_t))
            env[s.dst] = list(src_t[off : off + sz])
        elif op == "bufferization.materialize_in_destination":
            src_t: List[Any] = env[a["src"]]
            dv: MemRefView = env[a["dst"]]
            dbuf = _check_view_bounds("bufferization.materialize_in_destination", dv, store, accesses)
            if len(src_t) != dv.sizes[0]:
                raise ValueError(f"materialize size mismatch: {len(src_t)} != {dv.sizes[0]}")
            for k, val in enumerate(src_t):
                dbuf[dv.addr_at(k)] = val
        else:
            raise ValueError(f"Unhandled MLIR op in evaluator: {op}")
    return False


def eval_kernel_side(
    side: KernelSide, buffers_spec: Dict[str, Dict[str, Any]], input_overrides: Dict[str, List[Any]]
) -> EvalResult:
    """Execute one side across its grid with full bounds verification."""
    store: Dict[str, List[Any]] = {
        "__sync_block_lock": [0] * 64,
        "__workspace": [0] * 64,
    }
    for bname, binfo in buffers_spec.items():
        cap = int(binfo["storage_elements"])
        if bname in input_overrides:
            vals = list(input_overrides[bname])
            if len(vals) != cap:
                raise ValueError(f"Override length {len(vals)} != buffer '{bname}' capacity {cap}")
            store[bname] = vals
        else:
            init = 0.0 if "float" in binfo["dtype"] else 0
            store[bname] = [init] * cap

    accesses: List[Tuple[str, str, int, int]] = []
    alloc_counter = [0]
    gx, gy, gz = side.grid
    try:
        for px in range(gx):
            for py in range(gy):
                for pz in range(gz):
                    bound = bind_ascend_launch_args(side, side.grid, [px, py, pz])
                    env: Dict[str, Any] = {}
                    for k, desc in bound.items():
                        if desc[0] == "memref":
                            buf_id = desc[1]
                            cap = len(store[buf_id])
                            env[k] = MemRefView(buf_id, 0, [cap], [1])
                        else:
                            env[k] = desc[2]
                    _exec_stmts(side.kernel.body, env, store, alloc_counter, accesses)
    except LinalgBoundsError as exc:
        return EvalResult(ok=False, error=str(exc), accesses=accesses)

    outputs = {name: list(store[name]) for name in buffers_spec}
    return EvalResult(ok=True, outputs=outputs, accesses=accesses)


def _pair_probes(pkg: CasePackage) -> List[Tuple[str, Dict[str, List[Any]]]]:
    if set(pkg.inputs) == {"input0", "input1"}:
        return [
            ("finite_mixed", {"input0": [-2.5, 0.0, 3.25], "input1": [1.5, -4.0, 2.0]}),
            ("special_ieee", {"input0": [float("nan"), float("inf"), -0.0], "input1": [1.0, 0.0, 1.0]}),
        ]
    return [
        ("finite_mixed", {"input0": [-1.25, 0.25, 2.0]}),
        ("boundary_vals", {"input0": [-0.5, 0.0, 0.5]}),
        ("special_nan", {"input0": [float("nan"), 0.0, 0.0]}),
    ]


def screen_case(pkg: CasePackage) -> Dict[str, Any]:
    """Run fast Python screening across finite, boundary, and IEEE-754 special probes."""
    if pkg.mode == "pair":
        assert pkg.before is not None and pkg.after is not None
        probes_summary: List[Dict[str, Any]] = []
        counterexample: Optional[Dict[str, Any]] = None
        for pname, ov in _pair_probes(pkg):
            rb = eval_kernel_side(pkg.before, pkg.buffers, ov)
            ra = eval_kernel_side(pkg.after, pkg.buffers, ov)
            if not rb.ok or not ra.ok:
                return {
                    "verdict": "BOUNDS_VIOLATION",
                    "probe": pname,
                    "before_error": rb.error,
                    "after_error": ra.error,
                    "probes": probes_summary,
                }
            out_b = rb.outputs["output0"]
            out_a = ra.outputs["output0"]
            eq = len(out_b) == len(out_a) and all(_elem_equiv(x, y) for x, y in zip(out_b, out_a))
            probes_summary.append(
                {
                    "probe": pname,
                    "equal": eq,
                    "before_out": [str(x) for x in out_b],
                    "after_out": [str(x) for x in out_a],
                    "checked_accesses": len(rb.accesses) + len(ra.accesses),
                }
            )
            if not eq and counterexample is None:
                counterexample = {
                    "probe": pname,
                    "inputs": {k: [str(v) for v in vs] for k, vs in ov.items()},
                    "before_out": [str(x) for x in out_b],
                    "after_out": [str(x) for x in out_a],
                }
        verdict = "COUNTEREXAMPLE_OUTPUT_DIFF" if counterexample else "SAFE_AND_EQUIVALENT"
        return {"verdict": verdict, "counterexample": counterexample, "probes": probes_summary}

    assert pkg.kernel is not None
    mat = [100 + i for i in range(60)]
    rk = eval_kernel_side(pkg.kernel, pkg.buffers, {"input0": mat})
    expected = [mat[i * 11] for i in range(6)]
    matches_spec = rk.ok and rk.outputs["output0"] == expected
    oob_res = None
    if pkg.oob_control is not None:
        ro = eval_kernel_side(pkg.oob_control, pkg.buffers, {"input0": mat})
        oob_res = {"ok": ro.ok, "error": ro.error}
    verdict = "SAFE_AND_SPEC_EQUIVALENT" if matches_spec else "BOUNDS_VIOLATION"
    return {
        "verdict": verdict,
        "error": rk.error,
        "output0": rk.outputs.get("output0") if rk.ok else None,
        "spec_expected": expected,
        "checked_accesses": len(rk.accesses),
        "oob_control": oob_res,
    }
