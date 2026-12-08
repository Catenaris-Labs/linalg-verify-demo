"""HTTP & end-to-end tests for the Linalg pitch web workbench UI."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import threading
import unittest
import urllib.error
import urllib.request

LINALG_ROOT = Path(__file__).resolve().parents[1]
_IS_MONOREPO = (
    len(LINALG_ROOT.parents) > 1
    and LINALG_ROOT.parent.name == "frameworks"
    and (LINALG_ROOT.parents[1] / "scripts" / "project.py").is_file()
)
RUNS_BASE = (LINALG_ROOT.parents[1] / ".local/runs/linalg") if _IS_MONOREPO else (LINALG_ROOT / ".local/runs/linalg")
TOOLS_DIR = LINALG_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))
if str(LINALG_ROOT) not in sys.path:
    sys.path.insert(0, str(LINALG_ROOT))

import workbench  # noqa: E402
import export_static_demo  # noqa: E402


class TestWorkbenchUI(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.runs_dir = RUNS_BASE / "unittest-workbench"
        cls.server = workbench.create_server("127.0.0.1", 0, cls.runs_dir)
        cls.port = cls.server.server_address[1]
        cls.base_url = f"http://127.0.0.1:{cls.port}"
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.server.shutdown()
        cls.server.server_close()
        cls.thread.join(timeout=3)

    def _get(self, path: str) -> tuple[int, str, bytes]:
        with urllib.request.urlopen(f"{self.base_url}{path}") as resp:
            return resp.status, resp.headers.get("Content-Type", ""), resp.read()

    def _post_json(self, path: str, payload: dict) -> tuple[int, dict]:
        req = urllib.request.Request(
            f"{self.base_url}{path}",
            data=json.dumps(payload).encode("utf-8"),
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        with urllib.request.urlopen(req) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))

    def test_static_assets_served(self) -> None:
        for path, expected_ct in [("/", "text/html"), ("/style.css", "text/css"), ("/app.js", "application/javascript")]:
            status, ct, body = self._get(path)
            self.assertEqual(status, 200)
            self.assertIn(expected_ct, ct)
            self.assertGreater(len(body), 100)

    def test_overview_and_cases_endpoints(self) -> None:
        status, _, body = self._get("/api/overview")
        self.assertEqual(status, 200)
        ov = json.loads(body.decode("utf-8"))
        self.assertEqual(ov["case_count"], 5)
        self.assertEqual(ov["trust_base"]["sorry_count"], 0)
        self.assertEqual(ov["trust_base"]["axiom_count"], 0)

        status, _, body = self._get("/api/cases")
        self.assertEqual(status, 200)
        cases = json.loads(body.decode("utf-8"))["cases"]
        self.assertEqual(len(cases), 5)
        clamp = next(c for c in cases if c["case_id"] == "flagos_flaggems_clamp")
        self.assertIn("arith.cmpf", clamp["before"]["mlir_text"])
        self.assertIn("arith.maxnumf", clamp["after"]["mlir_text"])
        self.assertIn("finite_inputs_equivalent", clamp["proof_text"])

    def test_live_verify_clamp_and_diag(self) -> None:
        st1, d1 = self._post_json("/api/verify/case", {"case_id": "flagos_flaggems_clamp"})
        self.assertEqual(st1, 200)
        r1 = d1["results"][0]
        self.assertEqual(r1["verdict"], "COUNTEREXAMPLE_OUTPUT_DIFF")
        self.assertTrue(r1["lean"]["lean_checked"])
        self.assertIn("emitted_nan_probe_diff", r1["lean"]["task_source"])

        st2, d2 = self._post_json("/api/verify/case", {"case_id": "flagos_ascend_diag"})
        self.assertEqual(st2, 200)
        r2 = d2["results"][0]
        self.assertEqual(r2["verdict"], "SAFE_AND_SPEC_EQUIVALENT")
        self.assertFalse(r2["screener"]["oob_control"]["ok"])
        self.assertTrue(r2["lean"]["lean_checked"])

    def test_custom_sandbox_mutation_and_parse_rejection(self) -> None:
        _, _, body = self._get("/api/cases")
        cases = json.loads(body.decode("utf-8"))["cases"]
        add_case = next(c for c in cases if c["case_id"] == "flagos_flaggems_add")
        broken_after = add_case["after"]["mlir_text"].replace("arith.addf", "arith.subf")

        st, res_data = self._post_json(
            "/api/verify/custom",
            {
                "base_case_id": "flagos_flaggems_add",
                "before_mlir": add_case["before"]["mlir_text"],
                "after_mlir": broken_after,
            },
        )
        self.assertEqual(st, 200)
        r = res_data["results"][0]
        self.assertEqual(r["verdict"], "COUNTEREXAMPLE_OUTPUT_DIFF")
        self.assertTrue(r["lean"]["lean_checked"])
        self.assertIn("custom_finite_probe_diff", r["lean"]["task_source"])

        bad_before = add_case["before"]["mlir_text"].replace("return", "    hivm.unknown_op %arg0 : memref<?xi8>\n    return")
        st_bad, res_bad = self._post_json(
            "/api/verify/custom",
            {
                "base_case_id": "flagos_flaggems_add",
                "before_mlir": bad_before,
                "after_mlir": add_case["after"]["mlir_text"],
            },
        )
        self.assertEqual(st_bad, 200)
        self.assertEqual(res_bad["results"][0]["verdict"], "PARSE_ERROR")

    def test_runs_and_path_traversal_guard(self) -> None:
        self._post_json("/api/verify/case", {"case_id": "flagos_flaggems_add"})
        status, _, body = self._get("/api/runs")
        self.assertEqual(status, 200)
        runs = json.loads(body.decode("utf-8"))["runs"]
        self.assertGreaterEqual(len(runs), 1)
        run_id = runs[0]["run_id"]

        with self.assertRaises(urllib.error.HTTPError) as ctx:
            self._get(f"/api/runs/{run_id}/file?path=../secret.txt")
        self.assertEqual(ctx.exception.code, 400)

    def test_static_export_bundle(self) -> None:
        out_dir = RUNS_BASE / "unittest-static-site"
        tmp_runs = RUNS_BASE / "unittest-static-runs"
        export_static_demo.export_static_site(out_dir, tmp_runs)
        for fname in ("index.html", "style.css", "app.js", "snapshot.json", ".nojekyll"):
            self.assertTrue((out_dir / fname).is_file(), msg=f"Missing {fname}")
        html = (out_dir / "index.html").read_text(encoding="utf-8")
        self.assertIn("./style.css", html)
        self.assertIn("./app.js", html)
        snap_raw = (out_dir / "snapshot.json").read_text(encoding="utf-8")
        self.assertNotIn("/data4/hzc", snap_raw)
        self.assertNotIn("/home/hzc", snap_raw)
        snap = json.loads(snap_raw)
        self.assertEqual(len(snap["suite_results"]), 5)
        self.assertTrue(all(v["lean"]["lean_checked"] for v in snap["suite_results"].values()))
        self.assertEqual(len(snap["sandbox_presets"]), 4)
        self.assertGreaterEqual(len(snap["runs"]), 5)


if __name__ == "__main__":
    unittest.main()
