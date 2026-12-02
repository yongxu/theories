#!/usr/bin/env python3
"""-O-safe test suite for Row MC3 (`experiments/multi-level-codes-lab/`)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_core  # noqa: E402


class TestMultiLevelCodesLab(unittest.TestCase):
    """Verify freeze-spec integrity, determinism, and mathematical sanity."""

    def test_results_and_freeze_sha_match(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        results_path = HERE / "results.json"
        md_path = HERE / "RESULTS.md"
        self.assertTrue(freeze_path.is_file())
        self.assertTrue(results_path.is_file())
        self.assertTrue(md_path.is_file())

        freeze_sha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
        data = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(data["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(len(data["prediction_verdicts"]), 9)
        self.assertIn("exp_a_decoupling", data)
        self.assertIn("exp_b_bottleneck", data)
        self.assertIn("exp_c_strategic_collapse", data)

    def test_determinism_across_all_three_simulators(self) -> None:
        a1 = sim_core.simulate_decoupling_trajectory(
            seed=42, communities=4, agents_per_community=50, generations=30,
            surf_init=5.0, sem_init=20.0, drift_loss=10.0, decoupled_step=1.0,
            cross_freq=5.0, coord_bonus=20.0, fermi_beta=0.5, mutation_rate=0.01,
            init_decoupled_frac=0.5,
        )
        a2 = sim_core.simulate_decoupling_trajectory(
            seed=42, communities=4, agents_per_community=50, generations=30,
            surf_init=5.0, sem_init=20.0, drift_loss=10.0, decoupled_step=1.0,
            cross_freq=5.0, coord_bonus=20.0, fermi_beta=0.5, mutation_rate=0.01,
            init_decoupled_frac=0.5,
        )
        self.assertEqual(a1, a2)

        b1 = sim_core.simulate_iterated_learning(
            seed=42, depth_k=3, alph_size=3, generations=20, sample_cap=9, noise_rate=0.05
        )
        b2 = sim_core.simulate_iterated_learning(
            seed=42, depth_k=3, alph_size=3, generations=20, sample_cap=9, noise_rate=0.05
        )
        self.assertEqual(b1, b2)

        c1 = sim_core.simulate_cheap_talk_game(
            seed=42, grid_size=100, num_symbols=8, max_iters=60,
            bias=0.10, probe_prob=0.0, probe_penalty=0.0,
        )
        c2 = sim_core.simulate_cheap_talk_game(
            seed=42, grid_size=100, num_symbols=8, max_iters=60,
            bias=0.10, probe_prob=0.0, probe_penalty=0.0,
        )
        self.assertEqual(c1, c2)

    def test_babbling_mse_matches_uniform_variance_bound(self) -> None:
        # At bias = 0.50 (far above 1/4), MSE should match 1/12 = 0.08333... within discretization
        res = sim_core.simulate_cheap_talk_game(
            seed=7, grid_size=100, num_symbols=8, max_iters=120,
            bias=0.50, probe_prob=0.0, probe_penalty=0.0,
        )
        self.assertGreater(res["mse"], 0.08)
        self.assertLess(res["mse"], 0.085)
        self.assertEqual(res["active_symbols"], 1.0)


if __name__ == "__main__":
    unittest.main()
