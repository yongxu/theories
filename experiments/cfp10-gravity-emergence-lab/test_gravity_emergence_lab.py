#!/usr/bin/env python3
"""Unit tests for CFP10 Gravity Emergence Labs (`-B -O -W error` safe, zero bare `assert`)."""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import causal_metric_equivalence_lab as causal_lab
import dpi_qnec_focusing_lab as focusing_lab

NEVER_CERTIFIED_BY_FINITE_LOGS = True


class TestDpiQnecFocusingLab(unittest.TestCase):
    def test_hermitian_jacobi_trace_and_frobenius_invariants(self) -> None:
        rng = random.Random(901)
        rho = focusing_lab.random_density_matrix(8, 4, rng)
        evals = focusing_lab.hermitian_eigenvalues(rho)
        self.assertEqual(len(evals), 8)
        self.assertAlmostEqual(sum(evals), 1.0, places=10)
        frob2 = sum((rho[i][j].real ** 2 + rho[i][j].imag ** 2) for i in range(8) for j in range(8))
        self.assertAlmostEqual(sum(e * e for e in evals), frob2, places=10)
        self.assertGreater(min(evals), -1e-12)

    def test_three_qubit_ssa_and_umegaki_dpi(self) -> None:
        res = focusing_lab.run_three_qubit_ssa_and_dpi_trials(n_random=24, seed=1042)
        named = res["named_states"]
        self.assertAlmostEqual(float(named["bell_ab_tensor_0"]["ssa_gap"]), 0.0, places=11)
        self.assertAlmostEqual(float(named["markov_abc"]["ssa_gap"]), 0.0, places=11)
        self.assertAlmostEqual(float(named["ghz"]["ssa_gap"]), math.log(2.0), places=11)
        self.assertGreater(float(named["w_state"]["ssa_gap"]), 0.6)
        self.assertGreaterEqual(float(res["min_random_ssa_gap"]), -1e-11)
        self.assertGreaterEqual(float(res["dpi_2x2_min_drop"]), -1e-12)

    def test_discrete_mincut_ssa_and_noncut_violation(self) -> None:
        res = focusing_lab.run_discrete_mincut_ssa_trials(n_random=20, seed=2042)
        self.assertGreaterEqual(float(res["min_random_ssa_gap"]), -1e-11)
        self.assertAlmostEqual(float(res["markov_graph_ssa_gap"]), 0.0, places=11)
        self.assertGreater(float(res["holographic_tree_ssa_gap"]), 0.5)
        self.assertLess(float(res["non_cut_proxy_ssa_violation"]), 0.0)
        with self.assertRaises(ValueError):
            focusing_lab.dinic_min_cut(3, [(0, 1, 1.0)], [0, 1], [1, 2])

    def test_raychaudhuri_focusing_repulsive_and_decoupling(self) -> None:
        res = focusing_lab.run_raychaudhuri_trials()
        foc = res["focusing_nec_qnec"]
        rep = res["repulsive_eta_neg"]
        dec = res["decoupling_eta_large"]
        self.assertIsNotNone(foc["caustic_lambda"])
        self.assertLess(float(foc["caustic_lambda"]), float(foc["free_caustic_bound"]))
        self.assertIsNone(rep["caustic_lambda"])
        self.assertGreater(float(rep["min_sqrt_A"]), 0.5)
        self.assertIsNotNone(dec["caustic_lambda"])
        self.assertAlmostEqual(float(dec["caustic_lambda"]), float(dec["free_caustic_bound"]), places=5)

    def test_3d_gauss_flux_orbit_stability_and_yukawa_wall(self) -> None:
        res = focusing_lab.run_gauss_orbit_and_yukawa_trials()
        self.assertLess(float(res["max_flux_err"]), 1e-10)
        self.assertLess(float(res["laplacian_3d_abs_err"]), 1e-6)
        orbits = res["orbits"]
        self.assertTrue(bool(orbits["d2_stable_log"]["bounded_stable"]))
        self.assertGreater(float(orbits["d2_stable_log"]["analytic_veff_curvature"]), 0.0)
        self.assertTrue(bool(orbits["d3_stable_kepler"]["bounded_stable"]))
        self.assertGreater(float(orbits["d3_stable_kepler"]["analytic_veff_curvature"]), 0.0)
        self.assertEqual(float(orbits["d4_collapse_under_neg_l"]["analytic_veff_curvature"]), 0.0)
        self.assertTrue(bool(orbits["d4_collapse_under_neg_l"]["collapsed"]))
        self.assertTrue(bool(orbits["d4_escape_under_pos_l"]["escaped"]))
        yuk = res["yukawa_counterexample"]
        self.assertLess(float(yuk["max_window_rel_err"]), 1e-5)
        self.assertLess(float(yuk["far_yukawa_over_newton_ratio"]), 0.05)


class TestCausalMetricEquivalenceLab(unittest.TestCase):
    def test_reverse_triangle_inequality_in_2d_3d_4d(self) -> None:
        res = causal_lab.verify_reverse_triangle_inequality(dims=(2, 3, 4), n_points=70, base_seed=3100)
        for d in (2, 3, 4):
            entry = res[d]
            self.assertGreater(int(entry["triples_checked"]), 100)
            self.assertGreaterEqual(int(entry["min_discrete_chain_slack"]), 0)
            self.assertGreaterEqual(float(entry["min_continuum_tau_slack"]), -1e-12)
            self.assertGreater(float(entry["chain_tau_correlation"]), 0.75)

    def test_malament_conformal_vs_volume_fiber_split(self) -> None:
        res = causal_lab.verify_malament_conformal_fiber_split(d=3, n_points=80, seed=4100)
        self.assertTrue(bool(res["causal_orders_identical"]))
        self.assertGreater(float(res["weyl_axis_tau"]), float(res["flat_axis_tau"]) + 0.5)
        self.assertGreater(float(res["volume_split_gap"]), 3.0)

    def test_wep_universality_vs_species_charged_splitting(self) -> None:
        res = causal_lab.verify_wep_vs_species_splitting()
        self.assertEqual(int(res["wep_species_count"]), 3)
        self.assertLess(float(res["wep_max_trajectory_diff"]), 1e-12)
        self.assertGreater(float(res["charged_max_trajectory_diff"]), 0.5)

    def test_flat_vs_curved_benincasa_dowker_and_tidal_deviation(self) -> None:
        res = causal_lab.verify_flat_vs_curved_bd_and_tidal(n_trials=8, base_seed=5200)
        self.assertGreater(float(res["flat_mean_mid_wing_ratio"]), float(res["curved_mean_mid_wing_ratio"]) + 0.05)
        self.assertGreater(
            abs(float(res["flat_mean_smeared_bd"]) - float(res["curved_mean_smeared_bd"])),
            0.01,
        )
        t_flat = res["tidal_flat"]
        t_curv = res["tidal_curved"]
        self.assertEqual(float(t_flat["max_tidal_accel"]), 0.0)
        self.assertAlmostEqual(float(t_flat["final_xi"]), float(t_flat["linear_flat_prediction"]), places=11)
        self.assertGreater(float(t_curv["max_tidal_accel"]), 0.05)
        self.assertLess(float(t_curv["final_xi"]), float(t_flat["final_xi"]) - 0.1)

    def test_myrheim_meyer_dimension_estimator_d1_to_d4(self) -> None:
        res = causal_lab.verify_myrheim_meyer_dims_1_to_4(n_points=160, trials_per_dim=6, base_seed=6100)
        for d in (1, 2, 3, 4):
            self.assertLess(float(res[d]["abs_dim_error"]), 0.18)
        self.assertLess(float(res[1]["mean_estimated_d"]), float(res[2]["mean_estimated_d"]) - 0.7)
        self.assertLess(float(res[2]["mean_estimated_d"]), float(res[3]["mean_estimated_d"]) - 0.7)
        self.assertLess(float(res[3]["mean_estimated_d"]), float(res[4]["mean_estimated_d"]) - 0.7)

    def test_explicit_boundary_markers_and_run_all_trials(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(focusing_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(causal_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        out1 = focusing_lab.run_all_trials()
        out2 = causal_lab.run_all_trials()
        self.assertEqual(out1["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(out2["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main(verbosity=2)
