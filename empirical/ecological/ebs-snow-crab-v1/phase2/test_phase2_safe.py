#!/usr/bin/env python3
"""Stdlib unit tests for EBS-SNOW-CRAB-V1 Phase 2 out-of-time ecological scorer."""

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

import run_phase2_safe as p2  # noqa: E402


class TestPhase2Safe(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        for path in (HERE / "run_phase2_safe.py", Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_freeze_manifest_integrity_and_tamper_rejection(self) -> None:
        manifest = p2.verify_freeze_manifest()
        self.assertEqual(manifest["schema"], "EBS-SNOW-CRAB-V1-PHASE2-FREEZE-SPEC")
        self.assertEqual(len(manifest["locked_data_sha256"]), 3)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = Path(tmpdir)
            bad_manifest = dict(manifest)
            bad_manifest["locked_data_sha256"] = dict(manifest["locked_data_sha256"])
            bad_manifest["locked_data_sha256"]["data/ebs_crab_safe_2010_2026.csv"] = "0" * 64
            (tmp_path / "data").mkdir()
            for rel in manifest["locked_data_sha256"]:
                (tmp_path / rel).write_bytes((HERE / rel).read_bytes())
            bad_freeze = tmp_path / "FREEZE-SPEC-PHASE2.json"
            bad_freeze.write_text(json.dumps(bad_manifest), encoding="utf-8")
            with self.assertRaises(ValueError):
                p2.verify_freeze_manifest(bad_freeze)

    def test_exact_mcnemar_two_sided_fractions(self) -> None:
        self.assertEqual(p2.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(p2.exact_mcnemar_two_sided(2, 0), Fraction(1, 2))
        self.assertEqual(p2.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(p2.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(p2.exact_mcnemar_two_sided(3, 3), Fraction(1, 1))

    def test_phase2_out_of_time_defeated_and_k1_enforced(self) -> None:
        report = p2.run_evaluation()
        self.assertEqual(report["verdict"], "DEFEATED")
        self.assertIn("mcnemar_event_p_ge_0_05", report["k1_triggers"])
        self.assertIn("a1_false_clearance_not_strictly_lower", report["k1_triggers"])
        self.assertIn("held_out_severe_declines_lt_6_min_power", report["k1_triggers"])

        held_1sd = report["primary_mature_male"]["held_out_2022_2026_1sd"]
        self.assertEqual(held_1sd["n_total_pairs"], 24)
        self.assertEqual(held_1sd["n_evaluable"], 22)
        self.assertEqual(held_1sd["n_severe_declines"], 2)
        self.assertEqual(held_1sd["A0"]["false_clearance_rate_exact"], "1/1")
        self.assertEqual(held_1sd["A1"]["false_clearance_rate_exact"], "1/1")
        self.assertEqual(held_1sd["mcnemar_event_recall"]["p_value_exact"], "1/1")

        held_youden = report["primary_mature_male"]["held_out_2022_2026_youden"]
        self.assertEqual(held_youden["A1"]["tp"], 1)
        self.assertEqual(held_youden["A1"]["fp"], 11)
        self.assertEqual(held_youden["A1"]["false_alarm_rate_exact"], "11/20")
        self.assertEqual(held_youden["mcnemar_event_recall"]["p_value_exact"], "1/1")
        self.assertEqual(held_youden["mcnemar_overall_accuracy"]["p_value_exact"], "13/2048")

        sens_total = report["sensitivity_mature_total"]["held_out_2022_2026_1sd"]
        self.assertEqual(sens_total["n_evaluable"], 23)
        self.assertEqual(sens_total["n_severe_declines"], 3)
        self.assertEqual(sens_total["A1"]["tp"], 0)
        self.assertEqual(sens_total["mcnemar_event_recall"]["p_value_exact"], "1/1")

        if p2.REPORT_PATH.is_file():
            on_disk = json.loads(p2.REPORT_PATH.read_text(encoding="utf-8"))
            self.assertEqual(on_disk, report)


if __name__ == "__main__":
    unittest.main()
