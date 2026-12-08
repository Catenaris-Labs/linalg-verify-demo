#!/usr/bin/env python3
"""Export a self-contained static GitHub Pages snapshot with real Lean 4 verification results."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import sys
from typing import Any, Dict, List

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")

if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import workbench  # noqa: E402


def _sanitize_value(val: Any, runs_dir: Path) -> Any:
    if isinstance(val, dict):
        return {k: _sanitize_value(v, runs_dir) for k, v in val.items()}
    if isinstance(val, list):
        return [_sanitize_value(v, runs_dir) for v in val]
    if isinstance(val, str):
        runs_prefix = str(runs_dir.resolve())
        linalg_prefix = str(LINALG_ROOT.resolve())
        if runs_prefix in val:
            val = val.replace(runs_prefix, "receipts")
        if linalg_prefix in val:
            val = val.replace(linalg_prefix, ".")
        return val
    return val


def export_static_site(out_dir: Path, runs_dir: Path | None = None) -> Path:
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    if runs_dir is None:
        runs_dir = RUNS_BASE / "static-export"
    runs_dir = runs_dir.resolve()
    if runs_dir.exists():
        shutil.rmtree(runs_dir)
    runs_dir.mkdir(parents=True, exist_ok=True)

    case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
    cases = [workbench._load_case_payload(cdir) for cdir in case_dirs]

    suite_summary = workbench.run_all_cases_live(runs_dir)
    if not suite_summary["all_passed"]:
        raise RuntimeError("Static export aborted: not all suite cases passed verification")
    suite_results = {
        r["case_id"]: _sanitize_value(r, runs_dir)
        for r in suite_summary["results"]
    }

    add_case = next(c for c in cases if c["case_id"] == "flagos_flaggems_add")
    diag_case = next(c for c in cases if c["case_id"] == "flagos_ascend_diag")

    preset_specs = [
        {
            "id": "clean_add",
            "label": "Clean Add Equivalence",
            "base_case_id": "flagos_flaggems_add",
            "before_mlir": add_case["before"]["mlir_text"],
            "after_mlir": add_case["after"]["mlir_text"],
        },
        {
            "id": "break_add",
            "label": "Break addf -> subf",
            "base_case_id": "flagos_flaggems_add",
            "before_mlir": add_case["before"]["mlir_text"],
            "after_mlir": add_case["after"]["mlir_text"].replace("arith.addf", "arith.subf"),
        },
        {
            "id": "oob_diag",
            "label": "Inject diag %c128 OOB",
            "base_case_id": "flagos_ascend_diag",
            "kernel_mlir": diag_case["oob_control"]["mlir_text"],
        },
        {
            "id": "unknown_op",
            "label": "Inject unknown hivm.op",
            "base_case_id": "flagos_flaggems_add",
            "before_mlir": add_case["before"]["mlir_text"].replace(
                "return",
                "    hivm.unsupported_dma_barrier %arg0 : memref<?xi8>\n    return",
            ),
            "after_mlir": add_case["after"]["mlir_text"],
        },
    ]

    sandbox_presets: List[Dict[str, Any]] = []
    for spec in preset_specs:
        res_summary = workbench.run_custom_verification(spec, runs_dir)
        entry = {
            "id": spec["id"],
            "label": spec["label"],
            "base_case_id": spec["base_case_id"],
            "result": _sanitize_value(res_summary["results"][0], runs_dir),
        }
        if "before_mlir" in spec:
            entry["before_mlir"] = spec["before_mlir"]
            entry["after_mlir"] = spec["after_mlir"]
        if "kernel_mlir" in spec:
            entry["kernel_mlir"] = spec["kernel_mlir"]
        sandbox_presets.append(entry)

    runs = workbench._list_runs(runs_dir)
    run_files: Dict[str, str] = {}
    for run in runs:
        run_id = run["run_id"]
        run_dir = runs_dir / run_id
        for rel in run["files"]:
            fpath = run_dir / rel
            if fpath.is_file():
                raw_text = fpath.read_text(encoding="utf-8")
                if fpath.suffix == ".json":
                    parsed = json.loads(raw_text)
                    run_files[f"{run_id}/{rel}"] = json.dumps(
                        _sanitize_value(parsed, runs_dir), indent=2, ensure_ascii=False
                    ) + "\n"
                else:
                    run_files[f"{run_id}/{rel}"] = _sanitize_value(raw_text, runs_dir)

    overview = {
        "brand": "Catenaris Labs · MLIR Linalg Ascend Verifier",
        "case_count": len(cases),
        "trust_base": workbench._scan_trust_base(),
        "runs_count": len(runs),
        "supported_dialects": ["func", "arith", "math", "memref", "tensor", "bufferization", "linalg", "scf", "hivm (attrs/markers)"],
    }

    snapshot = {
        "schema": "linalg-verify-static-snapshot-v1",
        "overview": overview,
        "cases": cases,
        "suite_results": suite_results,
        "sandbox_presets": sandbox_presets,
        "runs": runs,
        "run_files": run_files,
        "runs_dir_label": "Pre-verified Lean 4.23.0 Snapshot",
    }

    for fname in ("index.html", "style.css", "app.js", "favicon.svg"):
        shutil.copy2(workbench.UI_DIR / fname, out_dir / fname)
    (out_dir / "snapshot.json").write_text(json.dumps(snapshot, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    (out_dir / ".nojekyll").write_text("", encoding="utf-8")
    return out_dir


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Export static GitHub Pages preview for Linalg Verification Workbench.")
    parser.add_argument("--out", type=Path, required=True, help="Output directory for static site files (e.g., docs/)")
    parser.add_argument("--runs-dir", type=Path, default=None, help="Temporary runs directory used during export")
    args = parser.parse_args(argv)
    dest = export_static_site(args.out, args.runs_dir)
    print(f"Exported static pitch preview to: {dest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
