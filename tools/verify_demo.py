#!/usr/bin/env python3
"""CLI entrypoint for the MLIR Linalg + Huawei Ascend verification demo."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")
if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))

from frontend.package import CasePackage, load_case  # noqa: E402
from python.evaluator import screen_case  # noqa: E402
from python.lean_emitter import emit_and_check_lean  # noqa: E402


def verify_single_case(case_dir: Path, out_root: Path) -> dict:
    pkg: CasePackage = load_case(case_dir)
    screen = screen_case(pkg)
    lean_res = emit_and_check_lean(pkg, out_root / pkg.case_id, LINALG_ROOT)
    primary_side = pkg.before or pkg.kernel
    attrs = primary_side.kernel.attrs if primary_side else None
    dialects = primary_side.kernel.dialects_used if primary_side else []
    passed = screen["verdict"] == pkg.expected_verdict and lean_res["lean_checked"]
    return {
        "case_id": pkg.case_id,
        "mode": pkg.mode,
        "origin": pkg.origin,
        "description": pkg.description,
        "expected_verdict": pkg.expected_verdict,
        "verdict": screen["verdict"],
        "matches_expected": passed,
        "dialects_used": dialects,
        "huawei_attrs": {
            "SyncBlockLockArgIdx": attrs.sync_block_lock_arg_idx if attrs else None,
            "WorkspaceArgIdx": attrs.workspace_arg_idx if attrs else None,
            "mix_mode": attrs.mix_mode if attrs else None,
            "parallel_mode": attrs.parallel_mode if attrs else None,
        },
        "screener": screen,
        "lean": lean_res,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Huawei Ascend MLIR Linalg demo cases.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", type=Path, help="Path to a single case directory containing case.json")
    group.add_argument("--all", action="store_true", help="Verify all cases under frameworks/linalg/cases/")
    parser.add_argument(
        "--out",
        type=Path,
        default=RUNS_BASE / "demo-latest",
        help="Output workspace directory (stays under .local/runs/)",
    )
    parser.add_argument("--json", action="store_true", help="Print JSON summary to stdout")
    args = parser.parse_args(argv)

    out_root = args.out.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    case_dirs = (
        sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
        if args.all
        else [args.case.resolve()]
    )
    results = [verify_single_case(cdir, out_root) for cdir in case_dirs]
    all_ok = all(r["matches_expected"] for r in results)
    summary = {"all_passed": all_ok, "case_count": len(results), "results": results}
    (out_root / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n")

    if args.json:
        print(json.dumps(summary, indent=2, ensure_ascii=False))
    else:
        for r in results:
            status = "PASS" if r["matches_expected"] else "FAIL"
            lean_ok = "Lean OK" if r["lean"]["lean_checked"] else "Lean FAIL"
            print(
                f"[{status}] {r['case_id']:<24} | {r['verdict']:<26} | {lean_ok} ({r['lean']['elapsed_sec']}s) "
                f"| proof={r['lean']['curated_proof_module']}"
            )
            if r["screener"].get("counterexample"):
                cx = r["screener"]["counterexample"]
                print(f"       counterexample ({cx['probe']}): in={cx['inputs']} -> before={cx['before_out']} vs after={cx['after_out']}")
            if r["screener"].get("oob_control"):
                oob = r["screener"]["oob_control"]
                print(f"       oob_control: ok={oob['ok']} err={oob['error']}")
        print(f"Summary written to: {out_root / 'summary.json'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
