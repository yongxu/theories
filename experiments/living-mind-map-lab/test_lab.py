#!/usr/bin/env python3
"""Pre-registered unit and `-B -O` hygiene tests for `experiments/living-mind-map-lab/`."""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


class TestLivingMindMapLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = run_lab.run_all()

    def test_01_no_bare_asserts_or_home_paths(self) -> None:
        home_needle = "/" + "Users/"
        for py in sorted(HERE.glob("*.py")):
            src = py.read_text(encoding="utf-8")
            self.assertNotIn(home_needle, src, f"Home path leak in {py.name}")
            tree = ast.parse(src, filename=py.name)
            bare = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare, [], f"Bare assert in {py.name}: {bare}")
        for doc in (HERE / "README.md", HERE / "FREEZE-SPEC.json", HERE / "results" / "summary.json"):
            if doc.exists():
                self.assertNotIn(home_needle, doc.read_text(encoding="utf-8"))

    def test_02_freeze_spec_hash_and_determinism(self) -> None:
        expected_sha = hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest()
        self.assertEqual(self.summary["freeze_spec_sha256"], expected_sha)
        second = run_lab.run_all()
        self.assertEqual(self.summary, second)
        self.assertEqual(self.summary["epistemic_register"], "SYNTHETIC_DISCRETE_TRIAL_ONLY")
        self.assertEqual(self.summary["finite_prefix_certification_status"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.summary["regime_count"], 25)
        self.assertEqual(self.summary["total_episodes"], 1000)

    def test_03_all_preregistered_hypotheses_supported(self) -> None:
        self.assertTrue(self.summary["all_hypotheses_supported"])
        self.assertEqual(len(self.summary["verdicts"]), 9)
        for name, verdict in self.summary["verdicts"].items():
            self.assertEqual(verdict, "SUPPORTED", f"Hypothesis {name} was {verdict}")

    def test_04_suite_a_pedagogy_and_transformation(self) -> None:
        sa = self.summary["suite_a"]
        self.assertEqual(sa["xue_without_xi"]["retention_survived_rate"], 0.0)
        self.assertEqual(sa["xi_steady_efficient"]["viable_rate"], 1.0)
        self.assertEqual(sa["xi_shift_rigid"]["viable_rate"], 0.0)
        self.assertEqual(sa["xi_shift_rigid"]["adapted_to_shift_rate"], 0.0)
        self.assertEqual(sa["xue_xi_recalibrated"]["viable_rate"], 1.0)
        self.assertEqual(sa["xue_xi_recalibrated"]["adapted_to_shift_rate"], 1.0)

        self.assertEqual(sa["yu_graded_autonomy"]["autonomous_after_withdrawal_rate"], 1.0)
        self.assertEqual(sa["yu_graded_autonomy"]["viable_rate"], 1.0)
        self.assertEqual(sa["ni_over_pampering_collapse"]["assisted_ok_rate"], 1.0)
        self.assertEqual(sa["ni_over_pampering_collapse"]["autonomous_after_withdrawal_rate"], 0.0)
        self.assertEqual(sa["ni_over_pampering_collapse"]["viable_rate"], 0.0)

        self.assertEqual(sa["gai_in_frame_ok"]["viable_rate"], 1.0)
        self.assertEqual(sa["gai_frame_blind_fail"]["viable_rate"], 0.0)
        self.assertEqual(sa["gai_frame_blind_fail"]["frame_blind_captured_rate"], 1.0)
        self.assertEqual(sa["wu_frame_refinement_rescue"]["viable_rate"], 1.0)
        self.assertEqual(sa["wu_frame_refinement_rescue"]["capture_broken_rate"], 1.0)

    def test_05_suite_b_endogenous_attention_and_fatigue(self) -> None:
        sb = self.summary["suite_b"]
        self.assertEqual(sb["attn_pure_bottom_up"]["viable_rate"], 0.0)
        self.assertEqual(sb["attn_pure_bottom_up"]["distractor_hijacked_rate"], 1.0)
        self.assertEqual(sb["attn_pure_top_down"]["viable_rate"], 0.0)
        self.assertEqual(sb["attn_pure_top_down"]["hazard_missed_rate"], 1.0)
        self.assertEqual(sb["attn_gated_dual_pathway"]["viable_rate"], 1.0)
        self.assertEqual(sb["attn_gated_dual_pathway"]["task_completed_rate"], 1.0)

        self.assertEqual(sb["attn_unrested_fatigue_collapse"]["viable_rate"], 0.0)
        self.assertEqual(sb["attn_unrested_fatigue_collapse"]["budget_collapsed_rate"], 1.0)
        self.assertEqual(sb["attn_periodic_rest_survives"]["viable_rate"], 1.0)
        self.assertEqual(sb["attn_periodic_rest_survives"]["budget_collapsed_rate"], 0.0)

        self.assertEqual(sb["meta_continuous_starves"]["viable_rate"], 0.0)
        self.assertEqual(sb["meta_continuous_starves"]["self_starved_rate"], 1.0)
        self.assertEqual(sb["meta_cadenced_breaks_lock"]["viable_rate"], 1.0)
        self.assertEqual(sb["meta_cadenced_breaks_lock"]["lock_broken_rate"], 1.0)

    def test_06_suite_c_grief_forethought_and_six_desires(self) -> None:
        sc = self.summary["suite_c"]
        self.assertEqual(sc["ai_depressive_freeze"]["viable_rate"], 0.0)
        self.assertEqual(sc["ai_depressive_freeze"]["pointer_unbound_rate"], 0.0)
        self.assertEqual(sc["ai_manic_denial"]["viable_rate"], 0.0)
        self.assertEqual(sc["ai_manic_denial"]["fiber_split_rate"], 1.0)
        self.assertEqual(sc["ai_live_unbinding"]["viable_rate"], 1.0)
        self.assertEqual(sc["ai_live_unbinding"]["open_future_rate"], 1.0)
        self.assertEqual(sc["ai_live_unbinding"]["pointer_unbound_rate"], 1.0)
        self.assertEqual(sc["ai_live_unbinding"]["scar_recorded_rate"], 1.0)

        self.assertEqual(sc["you_productive_forethought"]["viable_rate"], 1.0)
        self.assertEqual(sc["you_productive_forethought"]["hazard_avoided_rate"], 1.0)
        self.assertEqual(sc["si_zero_info_rumination"]["viable_rate"], 0.0)
        self.assertEqual(sc["si_zero_info_rumination"]["zero_info_drained_rate"], 1.0)

        self.assertEqual(sc["desire_five_senses_bounded"]["viable_rate"], 1.0)
        self.assertEqual(sc["desire_five_senses_bounded"]["saturated_bounded_rate"], 1.0)
        self.assertEqual(sc["desire_yi_unbounded_hijack"]["viable_rate"], 0.0)
        self.assertEqual(sc["desire_yi_unbounded_hijack"]["proxy_unbounded_rate"], 1.0)
        self.assertEqual(sc["desire_yi_unbounded_hijack"]["fiber_split_rate"], 1.0)
        self.assertEqual(sc["desire_six_gates_grounded"]["viable_rate"], 1.0)
        self.assertEqual(sc["desire_six_gates_grounded"]["open_future_rate"], 1.0)

    def test_07_suite_c_finite_prefix_honest_wall(self) -> None:
        sc = self.summary["suite_c"]
        wall = sc["wall_post_T_crowding_switch"]
        self.assertEqual(wall["prefix_indistinguishable_rate"], 1.0)
        self.assertEqual(wall["viable_rate"], 0.0)
        self.assertEqual(wall["open_future_rate"], 0.0)


if __name__ == "__main__":
    unittest.main()
