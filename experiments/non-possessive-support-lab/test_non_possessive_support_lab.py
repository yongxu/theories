#!/usr/bin/env python3
"""Unit and falsifier contract tests for `non-possessive-support-lab` (-O-safe).

AI-written (28 November 2026) on branch `feat/love-field-frontier-20261128`.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_non_possessive_support_lab as lab  # noqa: E402


class TestNonPossessiveSupportLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = lab.run_all()
        cls.by_regime = {r["regime"]: r for r in cls.summary["regimes"]}

    def test_determinism_and_seed_count(self) -> None:
        second = lab.run_all()
        self.assertEqual(self.summary, second)
        self.assertEqual(self.summary["total_seeds"], 240)
        self.assertEqual(len(self.summary["regimes"]), 6)

    def test_lf1_anti_martyrdom_and_coalition(self) -> None:
        r = self.by_regime["LF1_anti_martyrdom_and_duty_cycle"]
        self.assertEqual(r["verdicts"]["duty_cycle_rescue"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["coalition_rescue"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["martyrdom_wall"], "DEFEATED_MARTYRDOM_WALL")
        self.assertEqual(r["verdicts"]["solo_deficit_wall"], "DEFEATED_SOLO_DEFICIT_WALL")
        self.assertEqual(r["martyrdom_continuous_survival"], 0.0)
        self.assertEqual(r["solo_deficit_overload_survival"], 0.0)
        self.assertGreaterEqual(r["duty_cycle_rest_interleaved_survival"], 0.90)
        self.assertGreaterEqual(r["coalition_load_share_survival"], 0.90)

    def test_lf2_possessive_vs_enabling_fiber_split(self) -> None:
        r = self.by_regime["LF2_possessive_vs_enabling_fiber_split"]
        self.assertEqual(r["coupled_trajectory_identical_rate"], 1.0)
        self.assertEqual(r["possessive_post_exit_survival"], 0.0)
        self.assertEqual(r["enabling_post_exit_survival"], 1.0)
        self.assertEqual(r["premature_exit_survival"], 0.0)
        self.assertEqual(r["verdicts"]["possessive_captive_wall"], "DEFEATED_CAPTIVE_EXIT_WALL")
        self.assertEqual(r["verdicts"]["premature_exit_wall"], "DEFEATED_PREMATURE_EXIT_WALL")

    def test_lf3_assimilation_vs_plurality(self) -> None:
        r = self.by_regime["LF3_assimilation_vs_plurality"]
        self.assertEqual(r["verdicts"]["plural_complementarity"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["assimilation_wall"], "DEFEATED_ASSIMILATION_WALL")
        self.assertEqual(r["verdicts"]["coord_overhead_wall"], "DEFEATED_COORD_OVERHEAD_WALL")
        self.assertGreater(r["plural_complementary_survival"], r["assimilated_mirror_survival"])
        self.assertEqual(r["high_coord_overhead_survival"], 0.0)

    def test_lf4_indispensability_vs_handoff(self) -> None:
        r = self.by_regime["LF4_indispensability_vs_handoff"]
        self.assertEqual(r["verdicts"]["self_effacing_handoff"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["single_point_wall"], "DEFEATED_SINGLE_POINT_WALL")
        self.assertEqual(r["verdicts"]["abrupt_handoff_wall"], "DEFEATED_ABRUPT_HANDOFF_WALL")
        self.assertEqual(r["self_effacing_handoff_survival"], 1.0)
        self.assertEqual(r["indispensable_sole_survival"], 0.0)
        self.assertEqual(r["abrupt_unannounced_exit_survival"], 0.0)

    def test_lf5_symmetric_gate_and_correlated_crisis_wall(self) -> None:
        r = self.by_regime["LF5_vulnerability_tolerant_symmetric_gate"]
        self.assertEqual(r["verdicts"]["symmetric_gate_viability_and_care"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["predation_wall"], "DEFEATED_PREDATION_WALL")
        self.assertEqual(r["verdicts"]["rigid_exclusion_wall"], "DEFEATED_RIGID_EXCLUSION_WALL")
        self.assertEqual(r["verdicts"]["correlated_crisis_wall"], "DEFEATED_CORRELATED_CRISIS_WALL")
        self.assertEqual(r["rigid_gate_vuln_admission_rate"], 0.0)
        self.assertGreaterEqual(r["symmetric_gate_vuln_admission_rate"], 0.70)
        self.assertEqual(r["symmetric_gate_protector_capture_blocked_rate"], 1.0)
        self.assertEqual(r["correlated_crisis_unbounded_survival"], 0.0)

    def test_lf6_selection_and_stealth_camouflage_wall(self) -> None:
        r = self.by_regime["LF6_selection_and_stealth_camouflage"]
        self.assertEqual(r["verdicts"]["gated_complementary_selection"], "SUPPORTED")
        self.assertEqual(r["verdicts"]["unreturned_selection_wall"], "DEFEATED_UNRETURNED_SELECTION_WALL")
        self.assertEqual(r["verdicts"]["stealth_camouflage_wall"], "DEFEATED_STEALTH_CAMOUFLAGE_WALL")
        self.assertGreater(
            r["gated_complementary_wide_dominance_rate"],
            r["unmediated_wide_persistence_rate"],
        )

    def test_saved_summary_matches_live_run(self) -> None:
        summary_file = HERE / "latest_summary.json"
        if summary_file.is_file():
            loaded = json.loads(summary_file.read_text(encoding="utf-8"))
            self.assertEqual(loaded, self.summary)


if __name__ == "__main__":
    unittest.main()
