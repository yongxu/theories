#!/usr/bin/env python3
"""Unit tests for CFP9b Dynamic Causal Gravity Lab (`-B -O` safe, zero bare `assert`)."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import dynamic_causal_gravity_lab as lab


class TestDynamicCausalGravityLab(unittest.TestCase):
    def test_validate_causal_set_rejects_cycle_and_intransitivity(self) -> None:
        cyclic = [
            [False, True, False],
            [False, False, True],
            [True, False, False],
        ]
        with self.assertRaises(ValueError):
            lab.validate_causal_set(cyclic)

        intransitive = [
            [False, True, False],
            [False, False, True],
            [False, False, False],
        ]
        with self.assertRaises(ValueError):
            lab.validate_causal_set(intransitive)

    def test_alexandrov_interval_and_hasse_links_on_diamond_and_chain(self) -> None:
        chain4 = [[i < j for j in range(4)] for i in range(4)]
        c_obs = lab.validate_causal_set(chain4)
        self.assertEqual(c_obs["comparable_pairs"], 6)
        self.assertEqual(c_obs["causal_links"], 3)
        self.assertEqual(c_obs["max_alexandrov_interval"], 2)
        self.assertAlmostEqual(float(c_obs["ordering_fraction"]), 1.0, places=12)

        diamond4 = [[False for _ in range(4)] for _ in range(4)]
        for a, b in ((0, 1), (0, 2), (0, 3), (1, 3), (2, 3)):
            diamond4[a][b] = True
        d_obs = lab.validate_causal_set(diamond4)
        self.assertEqual(d_obs["comparable_pairs"], 5)
        self.assertEqual(d_obs["causal_links"], 4)
        self.assertEqual(d_obs["max_alexandrov_interval"], 2)

    def test_myrheim_meyer_analytic_values_and_inverse(self) -> None:
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(2.0), 0.25, places=12)
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(3.0), 4.0 / 35.0, places=12)
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(4.0), 0.05, places=12)
        for d in (2.0, 3.0, 4.0, 5.0):
            f_d = 2.0 * lab.myrheim_meyer_relation_ratio(d)
            d_rec = lab.estimate_myrheim_meyer_dimension(f_d)
            self.assertAlmostEqual(d_rec, d, places=6)

    def test_minkowski_diamond_sprinkling_separates_dimensions_2_3_4(self) -> None:
        summary = lab.verify_minkowski_alexandrov_estimators(n_points=200, trials_per_dim=8, base_seed=1900)
        for d in (2, 3, 4):
            self.assertLess(summary[d]["abs_mean_dim_error"], 0.25)
        self.assertGreater(summary[3]["mean_d_estimated"], summary[2]["mean_d_estimated"] + 0.6)
        self.assertGreater(summary[4]["mean_d_estimated"], summary[3]["mean_d_estimated"] + 0.6)

    def test_rideout_sorkin_stem_normalization_and_bell_causality(self) -> None:
        res = lab.verify_rideout_sorkin_sum_and_bell_causality()
        self.assertEqual(res["n_elements"], 5)
        self.assertAlmostEqual(float(res["percolation_prob_sum"]), 1.0, places=12)
        self.assertAlmostEqual(float(res["general_rs_prob_sum"]), 1.0, places=12)
        self.assertLess(float(res["percolation_formula_max_err"]), 1e-12)
        self.assertLess(float(res["bell_causality_ratio_err"]), 1e-13)

    def test_rideout_sorkin_transitive_percolation_monotonicity_in_p(self) -> None:
        low_p = lab.grow_transitive_percolation_causet(40, [0.10] * 40, seed=314)
        high_p = lab.grow_transitive_percolation_causet(40, [0.55] * 40, seed=314)
        obs_low = lab.validate_causal_set(low_p)
        obs_high = lab.validate_causal_set(high_p)
        self.assertGreater(float(obs_high["ordering_fraction"]), float(obs_low["ordering_fraction"]) + 0.25)

    def test_coupled_backreaction_vs_fixed_background_countermodel(self) -> None:
        res = lab.simulate_coupled_state_geometry_backreaction(n_steps=36, seed=42)
        self.assertLess(float(res["coupled_late_max_residual"]), 0.08)
        self.assertGreater(float(res["fixed_late_max_residual"]), float(res["breakdown_threshold"]))
        self.assertGreater(abs(float(res["coupled_estimated_dim"]) - float(res["fixed_estimated_dim"])), 0.15)
        self.assertGreater(float(res["coupled_final_p"]), float(res["fixed_final_p"]))

    def test_finite_horizon_prefix_agreement_wall(self) -> None:
        res = lab.verify_finite_horizon_prefix_wall(horizon_h=12, total_steps=24, seed=777)
        self.assertTrue(bool(res["prefix_identical"]))
        self.assertGreater(
            float(res["full_spike_ordering_fraction"]),
            float(res["full_benign_ordering_fraction"]) + 0.15,
        )
        self.assertLess(float(res["full_spike_estimated_dim"]), float(res["full_benign_estimated_dim"]))

    def test_epistemic_constant_and_run_all_trials(self) -> None:
        self.assertIsInstance(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, str)
        self.assertIn("Rule 2", lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        full = lab.run_all_trials()
        self.assertEqual(full["epistemic_note"], lab.NEVER_CERTIFIED_BY_FINITE_LOGS)


if __name__ == "__main__":
    unittest.main(verbosity=2)
