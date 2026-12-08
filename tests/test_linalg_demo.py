"""Unit and end-to-end verification tests for frameworks/linalg/."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")
if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))

from frontend.package import bind_ascend_launch_args, load_case  # noqa: E402
from frontend.parser import UnsupportedMLIRError, parse_linalg_mlir  # noqa: E402
from python.evaluator import screen_case  # noqa: E402
from tools.verify_demo import main as verify_demo_main  # noqa: E402


class TestLinalgFrontendAndScreener(unittest.TestCase):
    def test_parse_all_flagos_ascend_cases_and_attrs(self) -> None:
        case_dirs = sorted(p.parent for p in (LINALG_ROOT / "cases").glob("*/case.json"))
        self.assertEqual(len(case_dirs), 5)
        for cdir in case_dirs:
            pkg = load_case(cdir)
            sides = [s for s in (pkg.before, pkg.after, pkg.kernel, pkg.oob_control) if s is not None]
            self.assertGreaterEqual(len(sides), 1)
            for side in sides:
                self.assertEqual(side.kernel.attrs.sync_block_lock_arg_idx, 0)
                self.assertEqual(side.kernel.attrs.workspace_arg_idx, 1)
                self.assertEqual(side.kernel.attrs.mix_mode, "aiv")
                self.assertEqual(side.kernel.attrs.parallel_mode, "simd")
                self.assertIn("func", side.kernel.dialects_used)
                self.assertIn("memref", side.kernel.dialects_used)
                bound = bind_ascend_launch_args(side, side.grid, [0, 0, 0])
                self.assertIn("%arg0", bound)
                self.assertIn("%arg1", bound)

    def test_reject_unknown_dialect_op(self) -> None:
        bad_mlir = """module {
  func.func @bad(%arg0: memref<?xi8>) {
    hivm.unknown_custom_op %arg0 : memref<?xi8>
    return
  }
}
"""
        with self.assertRaises(UnsupportedMLIRError):
            parse_linalg_mlir(bad_mlir)

    def test_screener_equiv_add_abs_sub(self) -> None:
        for cid in ("flagos_flaggems_add", "flagos_flaggems_abs", "flagos_flaggems_sub"):
            pkg = load_case(LINALG_ROOT / "cases" / cid)
            res = screen_case(pkg)
            self.assertEqual(res["verdict"], "SAFE_AND_EQUIVALENT")
            self.assertIsNone(res["counterexample"])

    def test_screener_clamp_nan_counterexample_vs_finite_equiv(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_flaggems_clamp")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "COUNTEREXAMPLE_OUTPUT_DIFF")
        cx = res["counterexample"]
        self.assertIsNotNone(cx)
        self.assertEqual(cx["probe"], "special_nan")
        self.assertEqual(cx["before_out"][0], "nan")
        self.assertEqual(cx["after_out"][0], "-0.5")
        finite_probes = [p for p in res["probes"] if p["probe"] != "special_nan"]
        self.assertTrue(all(p["equal"] for p in finite_probes))

    def test_screener_diag_spec_and_oob_control(self) -> None:
        pkg = load_case(LINALG_ROOT / "cases" / "flagos_ascend_diag")
        res = screen_case(pkg)
        self.assertEqual(res["verdict"], "SAFE_AND_SPEC_EQUIVALENT")
        self.assertEqual(res["output0"], res["spec_expected"])
        oob = res["oob_control"]
        self.assertIsNotNone(oob)
        self.assertFalse(oob["ok"])
        self.assertIn("out of bounds", oob["error"])


class TestLinalgEndToEndLean(unittest.TestCase):
    def test_verify_demo_all_cases_end_to_end(self) -> None:
        out_dir = RUNS_BASE / "unittest-run"
        rc = verify_demo_main(["--all", "--out", str(out_dir)])
        self.assertEqual(rc, 0)
        summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
        self.assertTrue(summary["all_passed"])
        self.assertEqual(summary["case_count"], 5)
        for item in summary["results"]:
            self.assertTrue(item["matches_expected"], msg=f"Case failed: {item['case_id']}")
            self.assertTrue(item["lean"]["lean_checked"], msg=f"Lean failed: {item['lean']}")


if __name__ == "__main__":
    unittest.main()
