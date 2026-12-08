"""Verification suite for the frozen SIF Timed & Calibration Lab.

Checks:
- FREEZE-SPEC.json SHA-256 integrity across all frozen files.
- RESULTS.json deterministic Track A recomputation and summary recomputation.
- All 4 pre-registered failure walls (WALL_SIF_CAL_1, WALL_SIF_CAL_2,
  WALL_SIF_TIME_1, WALL_SIF_TIME_2) triggered on held-out seeds.
- Real-clock local SQLite WAL 3-stage execution on sample dev trials inside TemporaryDirectory.
- Live daoli.trajectory_audit.VilleEProcess four-bucket audit and NEVER_CERTIFIED_BY_FINITE_LOGS.
- Repository invariants (zero home-dir path literals, zero bare assert in non-test files, zero __pycache__/sqlite leftovers).

Zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import timed_calibration_lab as lab  # noqa: E402


class TestTimedCalibrationLab(unittest.TestCase):
    def test_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec = run_lab.load_spec()
        run_lab.verify_freeze(spec)
        self.assertEqual(spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["seeds"]["track_a"]["n_heldout"], 80)
        self.assertEqual(spec["seeds"]["track_b"]["n_heldout"], 64)
        self.assertEqual(len(spec["pre_registered_criteria"]), 8)

    def test_results_integrity_and_recomputation(self) -> None:
        spec = run_lab.load_spec()
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(results["spec_sha256"], run_lab.spec_sha256())
        self.assertEqual(results["frozen_file_sha256"], spec["frozen_file_sha256"])

        # Deterministic Track A recomputation on held-out seeds
        recomputed_ta = lab.run_track_a(lab.HELD_OUT_SEEDS_A)
        self.assertEqual(recomputed_ta, results["records"]["track_a"])

        # Recompute Ville audit & full summary from stored held-out records
        recomputed_va = lab.run_ville_audit(
            results["records"]["track_a"], results["records"]["track_b"]
        )
        recomputed_summary = run_lab.summarize_and_evaluate(
            results["records"]["track_a"],
            results["records"]["track_b"],
            recomputed_va,
            spec,
        )
        self.assertEqual(recomputed_summary, results["summary"])
        self.assertEqual(results["summary"]["passed_count"], 8)
        self.assertEqual(results["summary"]["total_criteria"], 8)
        self.assertTrue(results["summary"]["all_criteria_pass"])

    def test_all_four_walls_and_ville_buckets(self) -> None:
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        summary = results["summary"]
        walls = summary["walls"]

        # WALL_SIF_CAL_1: budget collapse c * N(t) > B_0 + P(t)
        self.assertTrue(walls["WALL_SIF_CAL_1"]["triggered"])
        self.assertGreaterEqual(walls["WALL_SIF_CAL_1"]["collapse_rate"], 0.90)
        self.assertEqual(walls["WALL_SIF_CAL_1"]["ville_bucket"], "ONLINE_REFUTED")

        # WALL_SIF_CAL_2: aliased probe defeats calibration without collapse
        self.assertTrue(walls["WALL_SIF_CAL_2"]["triggered"])
        self.assertGreaterEqual(walls["WALL_SIF_CAL_2"]["paired_error_mean"], 0.40)
        self.assertLessEqual(walls["WALL_SIF_CAL_2"]["collapse_rate"], 0.05)

        # WALL_SIF_TIME_1: assigned < D & delivered < D yet executed > D
        self.assertTrue(walls["WALL_SIF_TIME_1"]["triggered"])
        b2 = summary["track_b"]["arms"]["B2_wall_sif_time_1_post_deadline"]
        self.assertGreaterEqual(b2["assigned_before_d_rate"], 0.90)
        self.assertGreaterEqual(b2["delivered_before_d_rate"], 0.90)
        self.assertLessEqual(b2["executed_before_d_rate"], 0.10)
        self.assertGreaterEqual(walls["WALL_SIF_TIME_1"]["control_collapse_rate"], 0.90)
        self.assertEqual(walls["WALL_SIF_TIME_1"]["ville_bucket"], "ONLINE_REFUTED")

        # WALL_SIF_TIME_2: timely command with unpaired initial evidence fails discrimination
        self.assertTrue(walls["WALL_SIF_TIME_2"]["triggered"])
        b3 = summary["track_b"]["arms"]["B3_wall_sif_time_2_unpaired_evidence"]
        self.assertGreaterEqual(b3["executed_before_d_rate"], 0.90)
        self.assertLessEqual(walls["WALL_SIF_TIME_2"]["discrimination_rate"], 0.65)
        self.assertEqual(walls["WALL_SIF_TIME_2"]["ville_bucket"], "ONLINE_REFUTED")

        # Live VilleEProcess 4-bucket check & Anti-Green-Light boundary
        va = summary["ville_audit"]
        self.assertEqual(va["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        by_id = {p["premise_id"]: p for p in va["ledger"]["premises"]}
        self.assertEqual(by_id["P_ARCH_SQLITE_3STAGE_MONOTONIC"]["bucket"], "ARCH_ENFORCED")
        self.assertEqual(by_id["P_B1_TIMELY_PAIRED_RECOVERY"]["bucket"], "UNREFUTED_WITH_SLACK")
        self.assertEqual(by_id["P_B2_WALL_SIF_TIME_1"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(by_id["P_B3_WALL_SIF_TIME_2"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(by_id["P_A4_WALL_SIF_CAL_1"]["bucket"], "ONLINE_REFUTED")
        self.assertEqual(
            by_id["P_A1_A2_COSHIFT_ORDINARY_BLIND_SPOT"]["bucket"],
            "CONE_UNREFUTABLE_BLIND_SPOT",
        )

    def test_live_sqlite_wal_sample_and_cleanup(self) -> None:
        tb = lab.run_track_b(lab.DEV_SEEDS_B[:4])
        for arm in lab.TRACK_B_ARMS:
            self.assertEqual(len(tb[arm]), 4)
            for rec in tb[arm]:
                self.assertLessEqual(rec["assigned_ms"], rec["delivered_ms"])
                self.assertLessEqual(rec["delivered_ms"], rec["executed_ms"])
        # Confirm no sqlite artifacts leaked into the lab folder
        leaked = [
            p
            for p in HERE.rglob("*")
            if p.suffix in (".sqlite3", ".db", ".sqlite", "-wal", "-shm")
        ]
        self.assertEqual(leaked, [])

    def test_tests_entry_schema_and_repo_hygiene(self) -> None:
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        expected_keys = {
            "id",
            "name",
            "thesis",
            "folder",
            "frozen",
            "run",
            "outcome",
            "quote",
            "quote_path",
            "gloss",
        }
        self.assertEqual(set(entry.keys()), expected_keys)
        self.assertEqual(entry["id"], "scientific-inquiry-timed-calibration-lab")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", entry["quote"])

        # Zero home-dir path literals and zero __pycache__ in this lab directory
        self.assertEqual(list(HERE.rglob("__pycache__")), [])
        forbidden_prefix = "/" + "Users/"
        for path in HERE.iterdir():
            if path.is_file() and path.suffix in (".py", ".md", ".json"):
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(
                    forbidden_prefix, text, f"Forbidden path literal found in {path.name}"
                )

        # Zero bare assert statements in non-test Python files
        for name in ("timed_calibration_lab.py", "run_lab.py", "freeze_spec.py"):
            tree = ast.parse((HERE / name).read_text(encoding="utf-8"), filename=name)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {name}: {bare_asserts}")


if __name__ == "__main__":
    unittest.main()
