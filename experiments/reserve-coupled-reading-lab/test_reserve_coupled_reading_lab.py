#!/usr/bin/env python3
"""Unit & falsifier tests for `experiments/reserve-coupled-reading-lab/` (-O-safe)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_reserve_coupled_reading_lab as lab  # noqa: E402


class TestCognitiveFlowLab(unittest.TestCase):
    def test_no_hardcoded_user_paths(self) -> None:
        user_prefix = "/" + "Users/"
        self.assertNotIn(user_prefix, Path(__file__).read_text(encoding="utf-8"))
        self.assertNotIn(user_prefix, (HERE / "run_reserve_coupled_reading_lab.py").read_text(encoding="utf-8"))
        self.assertNotIn(user_prefix, (HERE / "prospective_runtime_controller.py").read_text(encoding="utf-8"))

    def test_cf1_orthogonality_and_sensitization(self) -> None:
        cf1 = lab.run_cf1_inner_ecology()
        self.assertEqual(cf1["pinwheel_2_3_7_metabolic_survival"], 1.0)
        self.assertEqual(cf1["pinwheel_2_3_7_attentional_viability"], 0.0)
        self.assertEqual(cf1["dyadic_2_4_4_joint_viability"], 1.0)
        self.assertEqual(cf1["sensitized_habit_rival_starvation_rate"], 1.0)
        self.assertEqual(cf1["posterior_two_step_unlock_rate"], 1.0)

    def test_cf2_rescue_and_false_alarm_boundary_wall(self) -> None:
        cf2 = lab.run_cf2_flow_steering()
        self.assertEqual(cf2["clean_rescue_epiphenomenal_survival"], 0.0)
        self.assertEqual(cf2["clean_rescue_direct_steer_survival"], 0.0)
        self.assertEqual(cf2["clean_rescue_inhibitory_hold_survival"], 1.0)
        self.assertLess(cf2["chronic_false_alarm_hold_survival"], 0.700)
        self.assertEqual(cf2["chronic_false_alarm_verdict"], "DEFEATED_BOUNDARY_WALL")
        self.assertEqual(cf2["allowance_capped_hold_survival"], 1.0)
        self.assertGreaterEqual(cf2["two_tick_confirm_hold_survival"], cf2["chronic_false_alarm_target"])
        self.assertEqual(cf2["rapid_burst_lag2_confirm_survival"], 0.0)
        self.assertEqual(cf2["rapid_burst_lag2_verdict"], "DEFEATED_RAPID_BURST_WALL")

    def test_cf3_metacognition_and_xor_stall_wall(self) -> None:
        cf3 = lab.run_cf3_metacognition()
        self.assertLessEqual(cf3["self_sealing_metacog_survival"], cf3["coarse_fixed_survival"])
        self.assertEqual(cf3["unbounded_diagonal_tower_survival"], 0.0)
        self.assertEqual(cf3["tension_split_metacog_survival"], 1.0)
        self.assertEqual(cf3["xor_greedy_1probe_escape_rate"], 0.0)
        self.assertEqual(cf3["xor_2probe_dp_escape_rate"], 1.0)

    def test_cf4_interoceptive_salience_vs_panic_cascade(self) -> None:
        cf4 = lab.run_cf4_interoceptive_salience()
        self.assertEqual(cf4["exogenous_routine_silent_stock_survival"], 0.0)
        self.assertEqual(cf4["graded_interoceptive_triage_survival"], 1.0)
        self.assertEqual(cf4["ungraded_panic_cascade_window_viability"], 0.0)

    def test_cf5_feature_synthesis_and_online_neural_mlp(self) -> None:
        cf5 = lab.run_cf5_feature_synthesis_and_neural_mlp()
        self.assertTrue(cf5["endogenous_residual_synthesis_separates"])
        self.assertTrue(cf5["composite_interaction_xor_escapes"])
        self.assertLess(cf5["linear_readout_xor_survival"], 0.50)
        self.assertLessEqual(cf5["linear_readout_mean_xor_accuracy"], 0.75)
        self.assertGreaterEqual(cf5["gated_mlp_xor_survival"], 0.85)
        self.assertGreaterEqual(cf5["gated_mlp_mean_xor_accuracy"], 0.90)
        self.assertLess(cf5["thrashing_high_lr_mlp_survival"], 0.70)
        self.assertEqual(cf5["thrashing_high_lr_verdict"], "DEFEATED_NEURAL_THRASHING_WALL")

    def test_cf6_dyadic_coregulation_and_strict_non_drain_gate(self) -> None:
        cf6 = lab.run_cf6_dyadic_coregulation()
        self.assertEqual(cf6["solo_k0_post_withdrawal_freedom"], 0.0)
        self.assertEqual(cf6["premature_k1_post_withdrawal_freedom"], 0.0)
        self.assertEqual(cf6["calibrated_k2_post_withdrawal_freedom"], 1.0)
        self.assertEqual(cf6["unguarded_parasitic_coreg_survival"], 0.0)
        self.assertEqual(cf6["strict_non_drain_gated_coreg_survival"], 1.0)

    def test_cf7_skill_compilation_and_ossification(self) -> None:
        cf7 = lab.run_cf7_skill_compilation_and_ossification()
        self.assertEqual(cf7["uncompiled_deliberation_survival"], 0.0)
        self.assertEqual(cf7["ossified_compiled_survival"], 0.0)
        self.assertEqual(cf7["tripwire_compiled_survival"], 1.0)
        self.assertEqual(cf7["over_outlay_compile_verdict"], "DEFEATED_COMPILE_OUTLAY_WALL")

    def test_cf8_guardian_free_mutual_coregulation(self) -> None:
        cf8 = lab.run_cf8_guardian_free_mutual_coregulation()
        self.assertEqual(cf8["echo_chamber_aligned_blindness_freedom"], 0.0)
        self.assertEqual(cf8["unscaffolded_complementary_joint_freedom"], 0.0)
        self.assertEqual(cf8["bootstrapped_complementary_joint_freedom"], 1.0)

    def test_cf9_delayed_trajectory_and_lr_sandwich(self) -> None:
        cf9 = lab.run_cf9_delayed_trajectory_and_lr_sandwich()
        self.assertEqual(cf9["one_step_residual_delayed_trap_survival"], 0.0)
        self.assertEqual(cf9["two_step_trajectory_delayed_trap_survival"], 1.0)
        self.assertEqual(cf9["tight_reserve_two_step_probe_survival"], 0.0)
        self.assertLess(cf9["tiny_lr_0_01_mlp_survival"], 0.50)
        self.assertGreaterEqual(cf9["interior_lr_1_60_mlp_survival"], 0.85)
        self.assertLess(cf9["oversized_lr_14_0_mlp_survival"], 0.50)

    def test_cf10_prospective_sqlite_wal_and_ast_controller(self) -> None:
        cf10 = lab.run_cf10_prospective_sqlite_ast_controller()
        self.assertEqual(cf10["unpaused_groove_survival"], 0.0)
        self.assertEqual(cf10["flat_majority_3verifier_survival"], 0.0)
        self.assertEqual(cf10["monoculture_twin_verifier_survival"], 0.0)
        self.assertGreaterEqual(cf10["complementary_cognitive_controller_survival"], 0.90)
        self.assertEqual(cf10["complementary_controller_corrupt_commits"], 0)
        self.assertGreaterEqual(cf10["complementary_controller_mean_fast_hits"], 3.0)
        self.assertLess(cf10["excess_diameter_5hop_survival"], 0.30)
        self.assertEqual(cf10["excess_diameter_5hop_verdict"], "DEFEATED_DIAMETER_LAG_WALL")

    def test_cf11_imagination_delusion_and_option_synthesis(self) -> None:
        cf11 = lab.run_cf11_imagination_delusion_and_option_synthesis()
        self.assertEqual(cf11["myopic_no_imagination_survival"], 0.0)
        self.assertEqual(cf11["delusional_unanchored_dreamer_survival"], 0.0)
        self.assertEqual(cf11["over_horizon_h6_dreamer_survival"], 0.0)
        self.assertEqual(cf11["over_horizon_h6_verdict"], "DEFEATED_HALLUCINATION_HORIZON_WALL")
        self.assertEqual(cf11["anchored_bounded_imagination_survival"], 1.0)
        self.assertEqual(cf11["fixed_primitive_menu_perfect_obs_survival"], 0.0)
        self.assertEqual(cf11["synthesized_macro_option_survival"], 1.0)
        self.assertEqual(cf11["depleted_valley_option_survival"], 0.0)
        self.assertEqual(cf11["depleted_valley_option_verdict"], "DEFEATED_VALLEY_HEADROOM_WALL")

    def test_full_suite_deterministic_reproducibility(self) -> None:
        r1 = lab.run_all()
        r2 = lab.run_all()
        self.assertEqual(r1, r2)


if __name__ == "__main__":
    unittest.main()
