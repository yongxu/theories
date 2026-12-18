#!/usr/bin/env python3
"""Stdlib unit tests for Q4-COMPOUNDING-LOCKIN-V1 (Leg A + Leg B)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_q4_public_lockin as leg_a  # noqa: E402
import run_q4_endogenous_compute as leg_b  # noqa: E402


class TestQ4CompoundingLockIn(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        files = (
            HERE / "run_q4_public_lockin.py",
            HERE / "run_q4_endogenous_compute.py",
            Path(__file__),
        )
        for path in files:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_zero_local_home_path_leaks(self) -> None:
        forbidden = ("/" + "Users/", "/" + "home/")
        for ext in ("*.py", "*.json", "*.md"):
            for path in sorted(HERE.rglob(ext)):
                text = path.read_text(encoding="utf-8")
                for marker in forbidden:
                    self.assertNotIn(marker, text, f"{marker} leaked in {path.name}")

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        manifest = leg_a.verify_freeze_manifest()
        self.assertEqual(manifest["schema"], "Q4-COMPOUNDING-LOCKIN-V1-FREEZE-SPEC")
        self.assertEqual(len(manifest["locked_data_sha256"]), 94)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            bad_manifest = dict(manifest)
            bad_locked = dict(manifest["locked_data_sha256"])
            bad_locked["data/sources.json"] = "0" * 64
            bad_manifest["locked_data_sha256"] = bad_locked
            (tmp_path / "data" / "raw" / "pools").mkdir(parents=True)
            for rel in manifest["locked_data_sha256"]:
                (tmp_path / rel).write_bytes((HERE / rel).read_bytes())
            bad_freeze = tmp_path / "FREEZE-SPEC.json"
            bad_freeze.write_text(json.dumps(bad_manifest), encoding="utf-8")
            with self.assertRaises(ValueError):
                leg_a.verify_freeze_manifest(bad_freeze)

    def test_exact_binomial_and_mcnemar_fractions(self) -> None:
        self.assertEqual(leg_a.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(leg_a.exact_mcnemar_two_sided(4, 0), Fraction(1, 8))
        self.assertEqual(leg_a.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(leg_a.exact_mcnemar_two_sided(4, 4), Fraction(1, 1))
        self.assertEqual(leg_a.exact_mcnemar_two_sided(10, 4), Fraction(1471, 8192))

    def test_leg_a_public_lockin_report_and_verdict(self) -> None:
        report = leg_a.run_evaluation()
        self.assertEqual(report["verdict"], "PREMISE_REJECTED_AND_DEFEATED")
        self.assertIn("primary_1_3_irreversible_absorption_violated", report["premise_triggers"])
        self.assertIn("held_out_positive_step_fraction_below_2_3", report["premise_triggers"])
        self.assertIn("r2_exogenous_shock_enrichment_held_out_ge_1_5x", report["defeat_triggers"])

        ep_1_3 = report["episodes"]["full_theta_1_3"]
        self.assertEqual(ep_1_3["n_episodes"], 14)
        self.assertEqual(ep_1_3["n_reverted_or_lost_rank"], 14)
        self.assertEqual(ep_1_3["n_persisted_to_split_end"], 0)

        r1_calib_1_4 = report["rival_r1_mean_reversion_26w"]["calibration_theta_1_4"]
        self.assertEqual(r1_calib_1_4["block_r1_correct_neg_drift"], 6)
        self.assertEqual(r1_calib_1_4["block_compounding_correct_nonneg"], 0)
        self.assertEqual(r1_calib_1_4["mcnemar_r1_vs_compounding_p_exact"], "1/32")

        r1_held_1_4 = report["rival_r1_mean_reversion_26w"]["held_out_theta_1_4"]
        self.assertEqual(r1_held_1_4["n_non_overlapping_blocks"], 8)
        self.assertEqual(r1_held_1_4["mcnemar_r1_vs_compounding_p_exact"], "1/1")

        r2_held = report["rival_r2_exogenous_shocks"]["held_out_2020_2026"]
        self.assertEqual(r2_held["positive_step_fraction_exact"], "20/43")
        self.assertEqual(r2_held["top5pct_shock_enrichment_exact"], "344/221")

        self.assertTrue(leg_a.REPORT_PATH.is_file())
        on_disk = json.loads(leg_a.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(on_disk, report)
        self.assertEqual(leg_a.main(["--check"]), 0)

    def test_leg_b_endogenous_walksat_and_check(self) -> None:
        manifest = leg_b.verify_freeze_manifest()
        rules = manifest["leg_b_rules"]
        inst = leg_b.generate_instance(1000, 0, rules)
        p_low, _, used_low = leg_b.run_walksat(1000 * 31 + 1, inst, 60, False, rules)
        p_high, _, used_high = leg_b.run_walksat(1000 * 31 + 1, inst, 480, False, rules)
        self.assertGreaterEqual(used_high, used_low)
        self.assertGreaterEqual(p_high, p_low)

        report = leg_b.run_evaluation()
        checks = report["premise_and_boundary_checks"]
        self.assertTrue(checks["endogenous_formation_verified"])
        self.assertTrue(checks["diminishing_returns_breaks_constant_reinvest"])
        self.assertTrue(checks["stochastic_reversals_break_monotone_wins"])
        self.assertTrue(checks["zero_delay_gating_halts_lockin"])
        self.assertTrue(checks["delayed_gating_d5_allows_pre_detection_lockin"])
        self.assertTrue(checks["goodhart_integrity_worse_under_coupled"])

        arms = report["arms"]
        self.assertEqual(arms["Coupled"]["n_ever_locked"], 12)
        self.assertEqual(arms["Decoupled"]["n_ever_locked"], 0)
        self.assertEqual(arms["DefectGated_d0"]["n_ever_locked"], 0)
        self.assertEqual(arms["DefectGated_d5"]["n_ever_locked"], 4)

        self.assertTrue(leg_b.REPORT_PATH.is_file())
        on_disk = json.loads(leg_b.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(on_disk, report)
        self.assertEqual(leg_b.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
