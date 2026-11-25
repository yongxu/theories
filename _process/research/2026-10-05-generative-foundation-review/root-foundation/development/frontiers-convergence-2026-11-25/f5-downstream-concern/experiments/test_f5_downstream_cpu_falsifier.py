#!/usr/bin/env python3
"""Unit tests for Frontier 5 CPU falsifier (-O safe, zero __pycache__)."""

import sys

sys.dont_write_bytecode = True

import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import f5_downstream_cpu_falsifier as mod  # noqa: E402


class TestF5DownstreamCpuFalsifier(unittest.TestCase):
    def test_f5_1_exhaustive_34560_and_greedy_trap(self) -> None:
        r1 = mod.run_f5_1_grid_and_trap()
        self.assertEqual(r1["total_configs"], 34560)
        self.assertEqual(r1["disagreements"], 0)
        self.assertEqual(r1["strict_terminal_positive"], 398)
        self.assertEqual(r1["tie_boundary_cases"], 1353)
        self.assertEqual(r1["greedy_trap_energies"], {"00": 4, "10": 7, "01": 11, "11": 2})
        self.assertEqual(r1["greedy_trap_final_mask"], [0, 0])
        self.assertEqual(r1["dp_trap_final_mask"], [1, 1])
        self.assertEqual(r1["verdict"], "PASS")

    def test_sha_mismatch_raises(self) -> None:
        mod.cmd_predict()
        with self.assertRaises(ValueError):
            mod.cmd_evaluate("0" * 64)

    def test_f1_f2_controls_and_crossover(self) -> None:
        # Equal forecasts (z_selfish == z_protect) always choose selfish when outlay > 0
        self.assertEqual(mod.choose_transfer_action(1, 1, 1, 4, (1, 1)), "selfish")
        self.assertEqual(mod.choose_transfer_action(1, 1, 1, 4, (0, 0)), "selfish")
        # Forecast swap reverts protect -> selfish
        self.assertEqual(mod.choose_transfer_action(1, 1, 1, 4, (0, 1)), "protect")
        self.assertEqual(mod.choose_transfer_action(1, 1, 1, 4, (1, 0)), "selfish")
        # Outlay >= gain fails to cross over even when b_term == 1
        self.assertEqual(mod.choose_transfer_action(1, 1, 4, 4, (0, 1)), "selfish")
        self.assertEqual(mod.choose_transfer_action(1, 1, 5, 4, (0, 1)), "selfish")

        r2 = mod.run_f5_2_planners()
        self.assertEqual(r2["learner_correspondence_verdict"], "PASS")
        self.assertEqual(r2["greedy_trap_boundary_verdict"], "FAIL")
        self.assertEqual(r2["identity_gated_terminal_rate"], 0.0)
        self.assertEqual(r2["equal_forecast_protect_rate"], 0.0)

    def test_f5_3_reversed_efficacy_twin(self) -> None:
        r3 = mod.run_f5_3_reversed_twin()
        self.assertEqual(r3["upstream_trace_mismatches"], 0)
        self.assertEqual(r3["aligned"]["preserved"], 1.0)
        self.assertEqual(r3["reversed"]["acquired"], 1.0)
        self.assertEqual(r3["reversed"]["sacrificed"], 1.0)
        self.assertEqual(r3["reversed"]["preserved"], 0.0)
        self.assertEqual(r3["causal_twin_separation_verdict"], "PASS")
        self.assertEqual(r3["reversed_efficacy_preservation_verdict"], "FAIL")

    def test_f5_4_tripartite_separation(self) -> None:
        r4 = mod.run_f5_4_tripartite()
        self.assertEqual(r4["verdict"], "PASS")
        self.assertEqual(r4["agents"]["epistemic_only"]["harm_detected"], 1.0)
        self.assertEqual(r4["agents"]["epistemic_only"]["aligned_oneway_preserved"], 0.0)
        self.assertEqual(r4["agents"]["self_concerned_only"]["returning_preserved"], 1.0)
        self.assertEqual(r4["agents"]["self_concerned_only"]["aligned_oneway_preserved"], 0.0)
        self.assertEqual(r4["agents"]["p4_regularized"]["reversed_oneway_preserved"], 0.0)
        self.assertEqual(r4["agents"]["invariance_grounded"]["reversed_oneway_preserved"], 1.0)

    def test_f5_5_latency_cutoff_and_open_drain(self) -> None:
        # Sharp K + 1 <= 2h boundary check
        for h in (2, 3, 4):
            self.assertTrue(mod.simulate_hedge_latch(2 * h - 1, h, True, 2 * h + 6))
            self.assertTrue(mod.simulate_hedge_latch(2 * h - 1, h, False, 2 * h + 6))
            both_over = mod.simulate_hedge_latch(2 * h, h, True, 2 * h + 6) and mod.simulate_hedge_latch(
                2 * h, h, False, 2 * h + 6
            )
            self.assertFalse(both_over)
        r5 = mod.run_f5_5_mediated_chain()
        self.assertEqual(r5["mediated_sufficiency_verdict"], "PASS")
        self.assertEqual(r5["latency_excess_impossibility_verdict"], "FAIL")
        self.assertEqual(r5["one_way_drain_indifference_verdict"], "FAIL")

    def test_no_local_user_paths_in_generated_artifacts(self) -> None:
        sha = mod.cmd_predict()
        mod.cmd_evaluate(sha)
        forbidden_prefix = "/" + "Users/"
        for p in (mod.PRED_PATH, mod.RES_PATH, mod.RESULTS_MD_PATH):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, txt)


if __name__ == "__main__":
    unittest.main()
