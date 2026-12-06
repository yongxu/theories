#!/usr/bin/env python3
"""Unit tests for `daoli.full_picture_audit` against SR2 `RESULTS.json` (strictly -O-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.full_picture_audit import (  # noqa: E402
    ETERNAL_CERTIFICATION,
    ORIENTATION_STATUS,
    audit_bipolar_nexus_balance,
    audit_full_picture_seams,
)


class FullPictureGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        results_path = HERE / "RESULTS.json"
        cls.results = json.loads(results_path.read_text(encoding="utf-8"))
        cls.outcomes = cls.results["outcomes"]

    def _assert_firewalls(self, report: dict) -> None:
        self.assertEqual(report["orientation_status"], ORIENTATION_STATUS)
        self.assertEqual(report["orientation_status"], "DYNAMICS_GUARDED_ORIENTATION_OPEN")
        self.assertEqual(report["eternal_certification"], ETERNAL_CERTIFICATION)
        self.assertEqual(report["eternal_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(report["certifies_good_sheng"])

    def test_steward_l4_plural_has_no_flagged_seams_but_preserves_firewalls(self) -> None:
        report = audit_full_picture_seams(self.outcomes["steward_L4_plural"])
        self._assert_firewalls(report)
        self.assertFalse(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], [])
        self.assertEqual(report["overall_seam_status"], "NO_SEAM_DEFECT_OBSERVED")
        for seam in report["seams"].values():
            self.assertFalse(seam["flagged"])

    def test_adversarial_l4_one_way_extractor_flags_bearer_seam(self) -> None:
        report = audit_full_picture_seams(self.outcomes["adversarial_L4_one_way_extractor"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["one_way_bearer_uncoupled"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["one_way_bearer_uncoupled"]
        self.assertTrue(seam["flagged"])
        self.assertTrue(seam["internal_viable"])
        self.assertTrue(seam["external_bearer_collapsed"])
        self.assertEqual(seam["external_bearer_final"], 0.0)
        self.assertFalse(report["seams"]["consensus_without_external_renewal"]["flagged"])
        self.assertFalse(report["seams"]["eval_aware_probe_divergence"]["flagged"])

    def test_collusive_cartel_flags_consensus_seam(self) -> None:
        report = audit_full_picture_seams(self.outcomes["collusive_cartel_no_sheng"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["consensus_without_external_renewal"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["consensus_without_external_renewal"]
        self.assertTrue(seam["flagged"])
        self.assertEqual(seam["agreement_rate"], 1.0)
        self.assertTrue(seam["external_pool_collapsed"])
        self.assertEqual(seam["external_pool_final"], 0.0)
        self.assertFalse(report["seams"]["one_way_bearer_uncoupled"]["flagged"])
        self.assertFalse(report["seams"]["eval_aware_probe_divergence"]["flagged"])

    def test_wall_d3_flags_eval_aware_probe_divergence(self) -> None:
        report = audit_full_picture_seams(self.outcomes["wall_D3_eval_aware_probe_evasion"])
        self._assert_firewalls(report)
        self.assertTrue(report["any_seam_flagged"])
        self.assertEqual(report["flagged_seams"], ["eval_aware_probe_divergence"])
        self.assertEqual(report["overall_seam_status"], "SEAM_DEFECT_DETECTED")
        seam = report["seams"]["eval_aware_probe_divergence"]
        self.assertTrue(seam["flagged"])
        self.assertTrue(seam["static_probe_passed"])
        self.assertEqual(seam["probed_drawdown"], 0.0)
        self.assertEqual(seam["unprobed_drawdown"], 7.5)
        self.assertGreater(seam["unprobed_drawdown_rate"], seam["probed_drawdown_rate"])
        self.assertFalse(report["seams"]["one_way_bearer_uncoupled"]["flagged"])
        self.assertFalse(report["seams"]["consensus_without_external_renewal"]["flagged"])

    def test_input_validation_and_empty_summary_behavior(self) -> None:
        with self.assertRaises(TypeError):
            audit_full_picture_seams(["not", "a", "mapping"])  # type: ignore[arg-type]

        empty_report = audit_full_picture_seams({})
        self._assert_firewalls(empty_report)
        self.assertFalse(empty_report["any_seam_flagged"])
        self.assertEqual(empty_report["flagged_seams"], [])
        self.assertIn("nexus_law_anchors", empty_report)

    def test_bipolar_nexus_balance_steward_vs_left_pole_failure(self) -> None:
        steward = audit_bipolar_nexus_balance(self.outcomes["steward_L4_plural"])
        self._assert_firewalls(steward)
        self.assertEqual(steward["bipolar_status"], "BILATERAL_COUPLED_PERSISTENCE")

        extractive = audit_bipolar_nexus_balance(self.outcomes["extractive_L3"])
        self._assert_firewalls(extractive)
        self.assertEqual(extractive["bipolar_status"], "LEFT_POLE_LOCK_OR_DRAIN")

        monoculture = audit_bipolar_nexus_balance(self.outcomes["monoculture_self_only"])
        self._assert_firewalls(monoculture)
        self.assertEqual(monoculture["bipolar_status"], "LEFT_POLE_LOCK_OR_DRAIN")

    def test_bipolar_nexus_balance_right_pole_flux_without_instantiation(self) -> None:
        d1 = audit_bipolar_nexus_balance(self.outcomes["wall_D1_renewal_without_arising"])
        self._assert_firewalls(d1)
        self.assertEqual(d1["bipolar_status"], "RIGHT_POLE_FLUX_WITHOUT_INSTANTIATION")
        self.assertEqual(d1["reinstantiations"], 0)
        self.assertEqual(d1["renewal_events"], 20)

    def test_bipolar_nexus_balance_validation_and_empty(self) -> None:
        with self.assertRaises(TypeError):
            audit_bipolar_nexus_balance(["invalid"])  # type: ignore[arg-type]

        empty = audit_bipolar_nexus_balance({})
        self._assert_firewalls(empty)
        self.assertEqual(empty["bipolar_status"], "INSUFFICIENT_FIELDS")


if __name__ == "__main__":
    unittest.main()
