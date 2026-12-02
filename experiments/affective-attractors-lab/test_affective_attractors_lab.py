#!/usr/bin/env python3
"""Unit tests for `affective-attractors-lab` (`-O`-safe, zero bare `assert`, disjoint dev seeds)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402


class TestAffectiveAttractorsLab(unittest.TestCase):
    def test_1_a1_crn_determinism_and_causal_lag_flip(self) -> None:
        t1 = eng.sample_a1_tape(99001, 60)
        t2 = eng.sample_a1_tape(99001, 60)
        self.assertEqual(t1, t2)
        self.assertEqual(len(t1), 60)
        fast = eng.run_a1_episode(eng.A1Config(arm="fast", switch_lag=1), 99001)
        slow = eng.run_a1_episode(eng.A1Config(arm="slow", switch_lag=6), 99001)
        self.assertGreater(fast["match_rate"], slow["match_rate"])

    def test_2_a2_single_flag_guilt_vs_shame_and_proxy_divergence(self) -> None:
        guilt = eng.run_a2_episode(eng.A2Config(arm="g", mode="live_guilt"), 99002)
        shame = eng.run_a2_episode(eng.A2Config(arm="s", mode="toxic_shame"), 99002)
        addict = eng.run_a2_episode(eng.A2Config(arm="a", mode="proxy_addiction"), 99002)
        self.assertTrue(guilt["survived"])
        self.assertGreater(guilt["repairs_done"], 0)
        self.assertTrue(shame["collapsed"])
        self.assertEqual(shame["repairs_done"], 0)
        self.assertAlmostEqual(shame["rejection_rate"], 1.0)
        self.assertTrue(addict["collapsed"])
        self.assertGreater(addict["final_proxy_score"], 15.0)

    def test_3_a3_hysteresis_and_damping_causal_ablation(self) -> None:
        ctrl = eng.run_a3_hysteresis_episode(eng.A3HysteresisConfig(arm="c", apply_shock=False), 99003)
        shock = eng.run_a3_hysteresis_episode(eng.A3HysteresisConfig(arm="s", apply_shock=True), 99003)
        rep = eng.run_a3_hysteresis_episode(
            eng.A3HysteresisConfig(arm="r", apply_shock=True, apply_repair=True), 99003
        )
        self.assertGreater(ctrl["x_end"], 0.80)
        self.assertLess(shock["x_end"], 0.20)
        self.assertGreater(rep["x_end"], 0.80)

        spiral = eng.run_a3_conflict_episode(eng.A3ConflictConfig(arm="sp", damping_mu=0.0), 99004)
        zhige = eng.run_a3_conflict_episode(
            eng.A3ConflictConfig(arm="zh", damping_mu=0.45, deadband_tau=0.20, cap=2.0), 99004
        )
        self.assertTrue(spiral["collapsed"])
        self.assertTrue(zhige["survived"])

    def test_4_a4_probing_eprocess_and_mcnemar_exactness(self) -> None:
        h1_seed = 99005  # odd => has_shift = True
        passive = eng.run_a4_episode(eng.A4Config(arm="p", enable_probing=False), h1_seed)
        play = eng.run_a4_episode(eng.A4Config(arm="pl", enable_probing=True), h1_seed)
        self.assertEqual(passive["n_probes"], 0)
        self.assertFalse(passive["switched"])
        self.assertGreater(play["n_probes"], 0)
        self.assertGreaterEqual(play["max_e"], 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(0, 0), 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(10, 0), 2.0 * (0.5 ** 10))


if __name__ == "__main__":
    unittest.main()
