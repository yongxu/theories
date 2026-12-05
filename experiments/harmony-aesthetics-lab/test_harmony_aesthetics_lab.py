#!/usr/bin/env python3
"""Unit tests for `harmony-aesthetics-lab` (`-O`-safe, zero bare `assert`, disjoint dev seeds)."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402


class TestHarmonyAestheticsLab(unittest.TestCase):
    def test_1_temperament_comma_and_minimax(self) -> None:
        r_tet = eng.evaluate_temperament("12-TET", 97001)
        r_pyth = eng.evaluate_temperament("Pythagorean", 97001)
        self.assertTrue(r_tet["minimax_optimal"])
        self.assertLess(r_tet["max_fifth_err_cents"], 2.0)
        self.assertGreater(r_pyth["max_fifth_err_cents"], 23.0)
        self.assertAlmostEqual(r_tet["comma_sum_cents"], r_pyth["comma_sum_cents"], places=4)

    def test_2_negative_space_slack_and_cocreation(self) -> None:
        live = eng.run_a2_episode(eng.SlackConfig(arm="live", fill=0.75), 97002)
        slop = eng.run_a2_episode(eng.SlackConfig(arm="slop", fill=1.00), 97002)
        self.assertTrue(live["survived"])
        self.assertGreater(live["co_created_steps"], 0)
        self.assertTrue(slop["collapsed"])
        self.assertEqual(slop["co_created_steps"], 0)

    def test_3_b1_scalar_proxy_vs_multidim_and_b2_diagonal_relift(self) -> None:
        sc = eng.run_b1_episode(eng.B1Config(arm="sc", mode="scalar_proxy"), 97003)
        md = eng.run_b1_episode(eng.B1Config(arm="md", mode="multidim_headroom"), 97003)
        self.assertFalse(sc["open_future_viable"])
        self.assertTrue(md["open_future_viable"])

        froz = eng.run_b2_episode(eng.B2Config(arm="f", apply_diagonal_break=False), 97004)
        diag = eng.run_b2_episode(eng.B2Config(arm="d", apply_diagonal_break=True), 97004)
        self.assertTrue(froz["aged_to_tong"])
        self.assertFalse(froz["open_restored"])
        self.assertTrue(diag["open_restored"])

    def test_4_c_rhythmic_entrainment_escape(self) -> None:
        pas = eng.run_c_episode(eng.CConfig(arm="p", mode="passive"), 97005)
        shot = eng.run_c_episode(eng.CConfig(arm="s", mode="single_shot"), 97005)
        ent = eng.run_c_episode(eng.CConfig(arm="e", mode="rhythmic_entrainment"), 97005)
        self.assertFalse(pas["recovered"])
        self.assertTrue(shot["cap_breached"])
        self.assertTrue(ent["recovered"])
        self.assertLessEqual(ent["max_pulse"], 0.10 + 1e-9)

    def test_5_d1_wall1_and_d2_embodied_probe(self) -> None:
        w = eng.run_d1_paired_wall(97006)
        self.assertIn(w["pair_accuracy"], (0.0, 0.5, 1.0))
        emb = eng.run_d2_episode(eng.D2Config(arm="e", embodied=True), 97006)
        grid = eng.run_d2_episode(eng.D2Config(arm="g", embodied=False), 97006)
        self.assertTrue(emb["passed_probe"])
        self.assertFalse(grid["passed_probe"])


if __name__ == "__main__":
    unittest.main()
