#!/usr/bin/env python3
"""Pre-registered unit & integrity suite for `multigen-corpus-renewal-lab` (`-B -O -W error` safe)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


class TestMultiGenCorpusRenewalLab(unittest.TestCase):
    def test_01_freeze_spec_sha256_and_disjoint_seeds(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.exists())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, expected_sha in spec["file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected_sha, f"SHA-256 mismatch on frozen {rel}")
        self.assertEqual(run_lab.HELD_OUT_SEEDS[0], 79201)
        self.assertEqual(run_lab.HELD_OUT_SEEDS[-1], 79220)
        self.assertEqual(len(run_lab.HELD_OUT_SEEDS), 20)
        self.assertTrue(set(run_lab.DEV_SEEDS).isdisjoint(set(run_lab.HELD_OUT_SEEDS)))

    def test_02_hygiene_no_bare_assert_no_home_paths(self) -> None:
        home_needle = "/" + "Users" + "/"
        for rel in ("run_lab.py", "test_lab.py", "PROTOCOL.md", "README.md", "RESULTS.md", "TESTS_ENTRY.json"):
            path = HERE / rel
            self.assertTrue(path.exists(), f"Missing {rel}")
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(home_needle, txt, f"Home path leak in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(asserts, [], f"Bare assert found in {rel}")

    def test_03_pure_synthetic_collapse_and_idiom_drift_hollowing(self) -> None:
        r0 = run_lab.run_trajectory(79201, 1.00, 0.00, 0.00, "Arm0_PureSynthetic")
        self.assertTrue(r0["collapsed_attractor"])
        self.assertLessEqual(r0["final_support"], 2)
        self.assertGreaterEqual(r0["late_surface_consistency"], 0.90)
        self.assertLessEqual(r0["final_viability_recall"], 0.15)
        self.assertEqual(r0["shift_recall_at_18"], 0.0)

    def test_04_subthreshold_wall_vs_sufficient_grounding_and_shift_recovery(self) -> None:
        r1 = run_lab.run_trajectory(79201, 0.92, 0.08, 0.00, "Arm1_SubthresholdGrounding")
        r2 = run_lab.run_trajectory(79201, 0.58, 0.42, 0.00, "Arm2_SufficientGrounding")
        self.assertTrue(r1["degraded_support"])
        self.assertTrue(r2["sustained_diversity"])
        self.assertGreaterEqual(r2["final_support"], 12)
        self.assertGreaterEqual(r2["shift_recall_at_18"], 0.75)

    def test_05_anchored_archive_advantage_and_eval_indep(self) -> None:
        r1 = run_lab.run_trajectory(79201, 0.92, 0.08, 0.00, "Arm1_SubthresholdGrounding")
        r3 = run_lab.run_trajectory(79201, 0.42, 0.08, 0.50, "Arm3_AnchoredOverlappingArchive")
        self.assertTrue(r1["collapsed_attractor"])
        self.assertTrue(r3["archive_sustained"])
        self.assertGreater(r3["final_support"], r1["final_support"])
        self.assertTrue(r3["identical_orbit_opposite_eval"])
        # Archive inertia boundary: low gamma cannot absorb brand-new post-shift concepts quickly
        self.assertLess(r3["shift_recall_at_15"], 0.75)

    def test_06_held_out_results_and_tests_entry_consistent(self) -> None:
        entry_path = HERE / "TESTS_ENTRY.json"
        results_path = HERE / "RESULTS.md"
        self.assertTrue(entry_path.exists())
        self.assertTrue(results_path.exists())
        entry = json.loads(entry_path.read_text(encoding="utf-8"))
        self.assertEqual(entry["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        recomputed = run_lab.run_all_and_analyze(run_lab.HELD_OUT_SEEDS, split_name="held_out")
        self.assertLess(recomputed["elapsed_seconds"], 15.0)
        self.assertTrue(recomputed["core_criteria_pass"])
        self.assertEqual(entry["criteria"], recomputed["criteria"])
        self.assertEqual(entry["freeze_spec_sha256"], run_lab.check_freeze_integrity())


if __name__ == "__main__":
    unittest.main()
