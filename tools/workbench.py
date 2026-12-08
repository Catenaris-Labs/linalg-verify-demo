#!/usr/bin/env python3
"""Executive pitch web workbench for MLIR Linalg + Huawei Ascend formal verification."""
from __future__ import annotations

import argparse
from dataclasses import replace
from datetime import datetime, timezone
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import sys
import time
from typing import Any, Dict, List, Optional
from urllib.parse import parse_qs, unquote, urlsplit
import uuid

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")
UI_DIR = Path(__file__).resolve().parent / "ui"
DEFAULT_RUNS_DIR = RUNS_BASE / "workbench"

if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from frontend.package import CasePackage, KernelSide, bind_ascend_launch_args, load_case  # noqa: E402
from frontend.parser import UnsupportedMLIRError, parse_linalg_mlir  # noqa: E402
from python.evaluator import screen_case  # noqa: E402
from python.lean_emitter import emit_and_check_custom_lean  # noqa: E402
from verify_demo import verify_single_case  # noqa: E402

_SAFE_ID_RE = re.compile(r"^[A-Za-z0-9_-]+$")
_PROOF_SORRY_AXIOM_RE = re.compile(r"\b(sorry|axiom)\b")

CASE_STORY_META: Dict[str, Dict[str, str]] = {
    "flagos_flaggems_add": {
        "title": "FlagGems Elementwise Add",
        "subtitle": "Scalar-Promotion Identity Equivalence & Tile Bounds",
        "pitch_tag": "Optimization Equivalence",
        "story": "Proves before(x + y) matches Ascend-lowered after(x + y * sitofp(1)) across FVal & MemRef subviews.",
    },
    "flagos_flaggems_abs": {
        "title": "FlagGems Elementwise Abs",
        "subtitle": "math.absf Structural Equivalence & Tail Guard",
        "pitch_tag": "Optimization Equivalence",
        "story": "Proves structural math.absf equivalence with strict MemRef tail slicing across Ascend FlagTree IR.",
    },
    "flagos_flaggems_sub": {
        "title": "FlagGems Elementwise Sub",
        "subtitle": "Alpha=1 Broadcast Equivalence & View Bounds",
        "pitch_tag": "Optimization Equivalence",
        "story": "Verifies x - y equals x - y * sitofp(1) without buffer aliasing or subview overflow.",
    },
    "flagos_flaggems_clamp": {
        "title": "FlagGems Clamp [-0.5, 0.5]",
        "subtitle": "Real IEEE-754 NaN Divergence vs Finite Equivalence",
        "pitch_tag": "Semantic Bug Caught",
        "story": "Catches real semantic drift: before preserves NaN (cmpf une + select) while after (maxnumf/minnumf) returns -0.5, yet proves equivalence on all finite QVal inputs.",
    },
    "flagos_ascend_diag": {
        "title": "Ascend 2D-to-1D Diagonal",
        "subtitle": "Parametric Strided Bounds + Tail OOB Bug Control",
        "pitch_tag": "Memory Safety + Spec",
        "story": "Proves 2D strided diagonal extraction matches diagSpec and stays inside [0, rows*stride) for any shape, while catching unguarded %c128 OOB at address 66.",
    },
}


def _scan_trust_base() -> Dict[str, Any]:
    lean_root = LINALG_ROOT / "lean" / "semantics"
    lean_files = sorted(lean_root.rglob("*.lean")) if lean_root.is_dir() else []
    sorry_hits = 0
    axiom_hits = 0
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        for m in _PROOF_SORRY_AXIOM_RE.finditer(text):
            if m.group(1) == "sorry":
                sorry_hits += 1
            else:
                axiom_hits += 1
    toolchain_file = LINALG_ROOT / "lean-toolchain"
    toolchain = toolchain_file.read_text(encoding="utf-8").strip() if toolchain_file.is_file() else "unknown"
    return {
        "lean_toolchain": toolchain,
        "lean_modules": len(lean_files),
        "sorry_count": sorry_hits,
        "axiom_count": axiom_hits,
        "zero_axioms_verified": sorry_hits == 0 and axiom_hits == 0,
    }


def _resolve_curated_proof(proof_module: str) -> Optional[Path]:
    parts = proof_module.split(".")
    if not parts:
        return None
    candidate = LINALG_ROOT / "lean" / "semantics" / Path(*parts[:-1]) / f"{parts[-1]}.lean"
    return candidate if candidate.is_file() else None


def _side_payload(side: Optional[KernelSide], label: str) -> Optional[Dict[str, Any]]:
    if side is None:
        return None
    text = side.mlir_path.read_text(encoding="utf-8")
    bound = bind_ascend_launch_args(side, side.grid, [0, 0, 0])
    bindings = [
        {"ssa": k, "kind": desc[0], "detail": desc[1] if desc[0] == "memref" else f"{desc[1]}={desc[2]}"}
        for k, desc in bound.items()
    ]
    attrs = side.kernel.attrs
    return {
        "label": label,
        "func_name": side.kernel.name,
        "mlir_path": str(side.mlir_path.relative_to(LINALG_ROOT)),
        "mlir_sha256": side.mlir_sha256,
        "grid": side.grid,
        "dialects_used": side.kernel.dialects_used,
        "huawei_attrs": {
            "SyncBlockLockArgIdx": attrs.sync_block_lock_arg_idx,
            "WorkspaceArgIdx": attrs.workspace_arg_idx,
            "mix_mode": attrs.mix_mode,
            "parallel_mode": attrs.parallel_mode,
            "global_kernel": attrs.global_kernel,
        },
        "bindings": bindings,
        "mlir_text": text,
        "line_count": len(text.splitlines()),
        "op_count": len(side.kernel.body),
    }


def _load_case_payload(case_dir: Path) -> Dict[str, Any]:
    pkg = load_case(case_dir)
    story = CASE_STORY_META.get(pkg.case_id, {})
    proof_path = _resolve_curated_proof(pkg.proof_module)
    proof_text = proof_path.read_text(encoding="utf-8") if proof_path else ""
    theorems = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", proof_text, flags=re.MULTILINE)
    primary = pkg.before or pkg.kernel
    assert primary is not None
    return {
        "case_id": pkg.case_id,
        "mode": pkg.mode,
        "origin": pkg.origin,
        "description": pkg.description,
        "expected_verdict": pkg.expected_verdict,
        "proof_module": pkg.proof_module,
        "proof_path": str(proof_path.relative_to(LINALG_ROOT)) if proof_path else None,
        "curated_theorems": theorems,
        "proof_text": proof_text,
        "buffers": pkg.buffers,
        "inputs": pkg.inputs,
        "outputs": pkg.outputs,
        "spec_kind": pkg.spec_kind,
        "dialects_used": primary.kernel.dialects_used,
        "huawei_attrs": {
            "SyncBlockLockArgIdx": primary.kernel.attrs.sync_block_lock_arg_idx,
            "WorkspaceArgIdx": primary.kernel.attrs.workspace_arg_idx,
            "mix_mode": primary.kernel.attrs.mix_mode,
            "parallel_mode": primary.kernel.attrs.parallel_mode,
            "global_kernel": primary.kernel.attrs.global_kernel,
        },
        "story": story,
        "before": _side_payload(pkg.before, "Before (Original FlagGems)"),
        "after": _side_payload(pkg.after, "After (Ascend Lowering)"),
        "kernel": _side_payload(pkg.kernel, "Ascend Safe Kernel"),
        "oob_control": _side_payload(pkg.oob_control, "OOB Bug Control (%c128)"),
    }


def _attach_lean_source(result: Dict[str, Any], runs_dir: Path) -> Dict[str, Any]:
    lean_info = result.get("lean") or {}
    task_path_str = lean_info.get("lean_task_file")
    if task_path_str:
        task_path = Path(task_path_str)
        if task_path.is_file():
            lean_info["task_source"] = task_path.read_text(encoding="utf-8")
            try:
                lean_info["task_relpath"] = str(task_path.resolve().relative_to(runs_dir.resolve()))
            except ValueError:
                lean_info["task_relpath"] = task_path.name
    return result


def _new_run_dir(runs_dir: Path, prefix: str) -> tuple[str, Path]:
    runs_dir.mkdir(parents=True, exist_ok=True)
    ts = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
    run_id = f"{ts}_{prefix}_{uuid.uuid4().hex[:6]}"
    run_dir = runs_dir / run_id
    run_dir.mkdir(parents=True, exist_ok=True)
    return run_id, run_dir


def _persist_run_summary(
    run_id: str,
    run_dir: Path,
    run_kind: str,
    results: List[Dict[str, Any]],
    total_elapsed: float,
) -> Dict[str, Any]:
    all_ok = all(bool(r.get("matches_expected", False)) for r in results)
    payload = {
        "run_id": run_id,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "run_kind": run_kind,
        "elapsed_sec": round(total_elapsed, 3),
        "all_passed": all_ok,
        "case_count": len(results),
        "results": results,
    }
    (run_dir / "summary.json").write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return payload


def run_case_live(case_id: str, runs_dir: Path) -> Dict[str, Any]:
    if not _SAFE_ID_RE.match(case_id):
        raise ValueError(f"Invalid case_id: {case_id}")
    case_dir = LINALG_ROOT / "cases" / case_id
    if not (case_dir / "case.json").is_file():
        raise FileNotFoundError(f"Unknown case_id: {case_id}")
    run_id, run_dir = _new_run_dir(runs_dir, case_id)
    t0 = time.monotonic()
    res = verify_single_case(case_dir, run_dir)
    _attach_lean_source(res, runs_dir)
    return _persist_run_summary(run_id, run_dir, "single_case", [res], time.monotonic() - t0)


def run_all_cases_live(runs_dir: Path) -> Dict[str, Any]:
    case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
    run_id, run_dir = _new_run_dir(runs_dir, "full_suite")
    t0 = time.monotonic()
    results: List[Dict[str, Any]] = []
    for cdir in case_dirs:
        res = verify_single_case(cdir, run_dir)
        _attach_lean_source(res, runs_dir)
        results.append(res)
    return _persist_run_summary(run_id, run_dir, "full_suite", results, time.monotonic() - t0)


def run_custom_verification(payload: Dict[str, Any], runs_dir: Path) -> Dict[str, Any]:
    base_id = str(payload.get("base_case_id", "")).strip()
    if not _SAFE_ID_RE.match(base_id):
        raise ValueError("Invalid base_case_id")
    case_dir = LINALG_ROOT / "cases" / base_id
    if not (case_dir / "case.json").is_file():
        raise FileNotFoundError(f"Unknown base_case_id: {base_id}")

    pkg = load_case(case_dir)
    run_id, run_dir = _new_run_dir(runs_dir, f"custom_{base_id}")
    t0 = time.monotonic()

    try:
        if pkg.mode == "pair":
            assert pkg.before is not None and pkg.after is not None
            before_text = str(payload.get("before_mlir", pkg.before.mlir_path.read_text(encoding="utf-8")))
            after_text = str(payload.get("after_mlir", pkg.after.mlir_path.read_text(encoding="utf-8")))
            (run_dir / "before.custom.linalg.mlir").write_text(before_text, encoding="utf-8")
            (run_dir / "after.custom.linalg.mlir").write_text(after_text, encoding="utf-8")
            before_kf = parse_linalg_mlir(before_text)
            after_kf = parse_linalg_mlir(after_text)
            custom_pkg = replace(
                pkg,
                case_id=f"custom_{base_id}",
                before=replace(pkg.before, kernel=before_kf),
                after=replace(pkg.after, kernel=after_kf),
            )
            dialects = sorted(set(before_kf.dialects_used) | set(after_kf.dialects_used))
            attrs = before_kf.attrs
        else:
            assert pkg.kernel is not None
            kernel_text = str(payload.get("kernel_mlir", pkg.kernel.mlir_path.read_text(encoding="utf-8")))
            (run_dir / "kernel.custom.linalg.mlir").write_text(kernel_text, encoding="utf-8")
            kernel_kf = parse_linalg_mlir(kernel_text)
            custom_pkg = replace(
                pkg,
                case_id=f"custom_{base_id}",
                kernel=replace(pkg.kernel, kernel=kernel_kf),
                oob_control=None,
            )
            dialects = kernel_kf.dialects_used
            attrs = kernel_kf.attrs
    except (UnsupportedMLIRError, ValueError) as exc:
        err_result = {
            "case_id": f"custom_{base_id}",
            "mode": pkg.mode,
            "verdict": "PARSE_ERROR",
            "matches_expected": False,
            "parse_error": str(exc),
            "dialects_used": [],
            "screener": {"verdict": "PARSE_ERROR", "error": str(exc)},
            "lean": {"lean_checked": False, "elapsed_sec": 0.0, "stderr": str(exc), "stdout": ""},
        }
        return _persist_run_summary(run_id, run_dir, "custom_ir", [err_result], time.monotonic() - t0)

    screen = screen_case(custom_pkg)
    lean_res = emit_and_check_custom_lean(custom_pkg, screen, run_dir / custom_pkg.case_id, LINALG_ROOT)
    lean_res["task_relpath"] = str((run_dir / custom_pkg.case_id / "VerifyTask.lean").resolve().relative_to(runs_dir.resolve()))
    result = {
        "case_id": custom_pkg.case_id,
        "base_case_id": base_id,
        "mode": custom_pkg.mode,
        "verdict": screen["verdict"],
        "matches_expected": bool(lean_res["lean_checked"]),
        "dialects_used": dialects,
        "huawei_attrs": {
            "SyncBlockLockArgIdx": attrs.sync_block_lock_arg_idx,
            "WorkspaceArgIdx": attrs.workspace_arg_idx,
            "mix_mode": attrs.mix_mode,
            "parallel_mode": attrs.parallel_mode,
        },
        "screener": screen,
        "lean": lean_res,
    }
    return _persist_run_summary(run_id, run_dir, "custom_ir", [result], time.monotonic() - t0)


def _list_runs(runs_dir: Path) -> List[Dict[str, Any]]:
    if not runs_dir.is_dir():
        return []
    items: List[Dict[str, Any]] = []
    for summary_path in sorted(runs_dir.glob("*/summary.json"), reverse=True):
        run_dir = summary_path.parent
        try:
            data = json.loads(summary_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        files = sorted(
            str(p.relative_to(run_dir))
            for p in run_dir.rglob("*")
            if p.is_file() and p.suffix in {".json", ".lean", ".mlir"}
        )
        items.append({
            "run_id": run_dir.name,
            "timestamp_utc": data.get("timestamp_utc"),
            "run_kind": data.get("run_kind", "cli"),
            "elapsed_sec": data.get("elapsed_sec"),
            "all_passed": data.get("all_passed", False),
            "case_count": data.get("case_count", len(data.get("results", []))),
            "verdicts": [
                {"case_id": r.get("case_id"), "verdict": r.get("verdict"), "lean_checked": bool((r.get("lean") or {}).get("lean_checked"))}
                for r in data.get("results", [])
            ],
            "files": files,
        })
    return items[:40]


def create_server(host: str = "127.0.0.1", port: int = 8765, runs_dir: Path = DEFAULT_RUNS_DIR) -> ThreadingHTTPServer:
    resolved_runs = runs_dir.resolve()
    resolved_runs.mkdir(parents=True, exist_ok=True)

    class WorkbenchHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:
            return

        def _send_json(self, code: int, data: Any) -> None:
            body = json.dumps(data, ensure_ascii=False).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _send_asset(self, filename: str, ctype: str) -> None:
            path = UI_DIR / filename
            if not path.is_file():
                self._send_json(HTTPStatus.NOT_FOUND, {"error": f"Missing asset: {filename}"})
                return
            body = path.read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _read_json_body(self) -> Dict[str, Any]:
            length = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(length) if length > 0 else b"{}"
            return json.loads(raw.decode("utf-8"))

        def do_GET(self) -> None:
            parsed = urlsplit(self.path)
            path = parsed.path
            if path in {"/", "/index.html"}:
                self._send_asset("index.html", "text/html; charset=utf-8")
                return
            if path == "/style.css":
                self._send_asset("style.css", "text/css; charset=utf-8")
                return
            if path == "/app.js":
                self._send_asset("app.js", "application/javascript; charset=utf-8")
                return
            if path == "/favicon.svg":
                self._send_asset("favicon.svg", "image/svg+xml")
                return
            if path == "/api/overview":
                case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
                self._send_json(HTTPStatus.OK, {
                    "brand": "Catenaris Labs · MLIR Linalg Ascend Verifier",
                    "case_count": len(case_dirs),
                    "trust_base": _scan_trust_base(),
                    "runs_count": len(_list_runs(resolved_runs)),
                    "supported_dialects": ["func", "arith", "math", "memref", "tensor", "bufferization", "linalg", "scf", "hivm (attrs/markers)"],
                })
                return
            if path == "/api/cases":
                case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
                cases = [_load_case_payload(cdir) for cdir in case_dirs]
                self._send_json(HTTPStatus.OK, {"cases": cases})
                return
            if path == "/api/runs":
                self._send_json(HTTPStatus.OK, {"runs": _list_runs(resolved_runs), "runs_dir": str(resolved_runs)})
                return
            m = re.fullmatch(r"/api/runs/([A-Za-z0-9_-]+)/file", path)
            if m:
                run_id = m.group(1)
                run_dir = (resolved_runs / run_id).resolve()
                if not run_dir.is_relative_to(resolved_runs) or not run_dir.is_dir():
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "Run not found"})
                    return
                qs = parse_qs(parsed.query)
                rel = unquote((qs.get("path") or [""])[0])
                if not rel or ".." in Path(rel).parts or Path(rel).is_absolute():
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid file path"})
                    return
                target = (run_dir / rel).resolve()
                if not target.is_relative_to(run_dir) or not target.is_file():
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "File not found"})
                    return
                raw = target.read_bytes()
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "text/plain; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)
                return
            self._send_json(HTTPStatus.NOT_FOUND, {"error": f"Unknown endpoint: {path}"})

        def do_POST(self) -> None:
            parsed = urlsplit(self.path)
            path = parsed.path
            try:
                body = self._read_json_body()
                if path == "/api/verify/case":
                    cid = str(body.get("case_id", ""))
                    self._send_json(HTTPStatus.OK, run_case_live(cid, resolved_runs))
                    return
                if path == "/api/verify/all":
                    self._send_json(HTTPStatus.OK, run_all_cases_live(resolved_runs))
                    return
                if path == "/api/verify/custom":
                    self._send_json(HTTPStatus.OK, run_custom_verification(body, resolved_runs))
                    return
                self._send_json(HTTPStatus.NOT_FOUND, {"error": f"Unknown POST endpoint: {path}"})
            except FileNotFoundError as exc:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": str(exc)})
            except (ValueError, json.JSONDecodeError) as exc:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": str(exc)})

    return ThreadingHTTPServer((host, port), WorkbenchHandler)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Launch the Catenaris MLIR Linalg + Ascend Verification Workbench UI.")
    parser.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    parser.add_argument("--port", type=int, default=8765, help="Bind port (default: 8765)")
    parser.add_argument("--runs-dir", type=Path, default=DEFAULT_RUNS_DIR, help="Directory for persisted run receipts")
    args = parser.parse_args(argv)

    server = create_server(args.host, args.port, args.runs_dir)
    host, port = server.server_address[:2]
    print(f"Linalg Verification Pitch Workbench running at http://{host}:{port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down workbench server.", flush=True)
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
