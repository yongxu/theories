#!/usr/bin/env python3
"""Unit tests for CFP8 Path 2C AQFT Crossed-Product & Causal Set Lab (`-B -O` safe)."""
from __future__ import annotations

import math
import sys
import unittest

sys.dont_write_bytecode = True

import aqft_modular_gravity_lab as lab


class TestAqftModularGravityLab(unittest.TestCase):
    def test_powers_r_lambda_kms_and_modular_group(self) -> None:
        res = lab.verify_powers_r_lambda_experiment(lam=0.35, max_sites=6)
        self.assertLess(float(res["kms_error"]), 1e-12)
        self.assertLess(float(res["modular_flow_invariance_error"]), 1e-13)
        self.assertLess(float(res["modular_group_error"]), 1e-13)

    def test_powers_r_lambda_tracial_divergence_vs_finite_araki_dpi(self) -> None:
        res = lab.verify_powers_r_lambda_experiment(lam=0.4, max_sites=8)
        rows = res["slice_scaling"]
        self.assertEqual(len(rows), 8)
        self.assertGreater(float(rows[-1]["vn_entropy"]), 7.0 * float(rows[0]["vn_entropy"]))
        d0 = float(rows[0]["araki_rel_ent"])
        for row in rows:
            self.assertAlmostEqual(float(row["araki_rel_ent"]), d0, places=12)
        self.assertGreater(float(res["dpi_contraction"]), 0.0)
        self.assertLessEqual(
            float(res["araki_rel_ent_after_channel"]),
            float(res["araki_rel_ent_before_channel"]) + 1e-13,
        )

    def test_bisognano_wichmann_unruh_thermometer(self) -> None:
        accs = (0.5, 1.0, 2.5, 4.0, 7.0)
        res = lab.verify_bisognano_wichmann_unruh(accelerations=accs)
        self.assertLess(float(res["max_temp_error"]), 1e-12)
        self.assertLess(float(res["max_kms_error"]), 1e-12)
        rows = res["accelerations"]
        self.assertEqual(len(rows), len(accs))
        for acc, row in zip(accs, rows):
            self.assertAlmostEqual(float(row["t_unruh_extracted"]), acc / (2.0 * math.pi), places=12)

    def test_clpw_crossed_product_trace_convergence_and_shift_invariance(self) -> None:
        res = lab.verify_clpw_crossed_product_and_gsl(c_shifts=(0.0, 1.75, -3.1))
        unreg = res["unregularized_integrals"]
        self.assertGreater(float(unreg[-1]), 1e6)
        self.assertAlmostEqual(float(res["clpw_exp_trace"]), 1.0, places=8)
        self.assertAlmostEqual(float(res["clpw_gauss_trace"]), 1.0, places=8)
        self.assertLess(float(res["shift_invariance_error"]), 1e-12)
        trials = res["shift_trials"]
        self.assertEqual(len(trials), 3)
        for row in trials:
            self.assertAlmostEqual(float(row["tau_ren"]), 1.0, places=8)
            self.assertGreater(float(row["delta_s_gen"]), 0.0)

    def test_gsl_reeb_wolf_identity_and_bell_countermodel_wall(self) -> None:
        res = lab.verify_clpw_crossed_product_and_gsl()
        sigma = float(res["gsl_sigma_production"])
        mi = float(res["gsl_mutual_info"])
        rel = float(res["gsl_bath_rel_ent"])
        self.assertGreater(sigma, 0.0)
        self.assertAlmostEqual(sigma, mi + rel, places=12)
        self.assertAlmostEqual(
            float(res["bell_past_hypothesis_countermodel_sigma"]),
            -math.log(2.0),
            places=12,
        )

    def test_finite_four_element_causal_sets_match_lean(self) -> None:
        res = lab.verify_finite_four_element_causal_sets()
        self.assertEqual(res["chain4"]["comparable_pairs"], 6)
        self.assertEqual(res["chain4"]["causal_links"], 3)
        self.assertEqual(res["antichain4"]["comparable_pairs"], 0)
        self.assertEqual(res["antichain4"]["causal_links"], 0)
        self.assertEqual(res["diamond4"]["comparable_pairs"], 5)
        self.assertEqual(res["diamond4"]["causal_links"], 4)
        self.assertEqual(res["diamond4"]["max_alexandrov_interval"], 2)

    def test_minkowski_sprinkling_myrheim_meyer_dimension_separation(self) -> None:
        summary = lab.verify_minkowski_sprinkling_dimensions(n_points=240, trials_per_dim=12, base_seed=700)
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(2), 0.25, places=12)
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(3), 4.0 / 35.0, places=12)
        self.assertAlmostEqual(lab.myrheim_meyer_relation_ratio(4), 0.05, places=12)
        for d in (2, 3, 4):
            self.assertLess(float(summary[d]["relative_error"]), 0.08)
        self.assertGreater(
            float(summary[2]["mean_ordering_fraction"]),
            float(summary[3]["mean_ordering_fraction"]) + 0.15,
        )
        self.assertGreater(
            float(summary[3]["mean_ordering_fraction"]),
            float(summary[4]["mean_ordering_fraction"]) + 0.08,
        )

    def test_validate_finite_causal_set_rejects_cycle(self) -> None:
        cyclic = [
            [False, True, False],
            [False, False, True],
            [True, False, False],
        ]
        with self.assertRaises(ValueError):
            lab.validate_finite_causal_set(cyclic)


if __name__ == "__main__":
    unittest.main(verbosity=2)
