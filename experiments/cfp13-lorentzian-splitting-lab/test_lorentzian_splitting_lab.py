#!/usr/bin/env python3
"""Unit tests for CFP13 Lorentzian Splitting Lab (`-B -O -W error` safe, zero bare `assert`)."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import busemann_and_elliptic_p_lab as lab

NEVER_CERTIFIED_BY_FINITE_LOGS = True


class TestLorentzianSplittingLab(unittest.TestCase):
    def test_busemann_minkowski_antitone_monotone_and_zero_gap(self) -> None:
        res = lab.run_busemann_minkowski_trials(t0=0.35, x0=0.6)
        self.assertTrue(bool(res["b_plus_antitone"]))
        self.assertTrue(bool(res["b_minus_monotone"]))
        self.assertTrue(bool(res["sandwich_holds"]))
        self.assertAlmostEqual(float(res["final_b_plus"]), 0.35, places=2)
        self.assertAlmostEqual(float(res["final_b_minus"]), 0.35, places=2)
        self.assertLess(float(res["final_gap"]), 0.005)
        self.assertEqual(float(res["exact_limit_gap"]), 0.0)

    def test_busemann_desitter2d_negative_ricci_and_exact_gap(self) -> None:
        res = lab.run_busemann_desitter_trials()
        self.assertLess(float(res["ricci_tt_numerical"]), 0.0)
        self.assertLess(float(res["ricci_tt_abs_err"]), 1e-7)
        self.assertLess(float(res["max_gap_abs_err"]), 1e-8)
        cases = res["cases"]
        for x0 in (0.2, 0.4, 0.6, 0.8):
            entry = cases[f"x0_{x0:.2f}"]
            expected = -math.log(1.0 - x0 * x0)
            self.assertGreater(float(entry["numerical_gap_final"]), 0.0)
            self.assertAlmostEqual(float(entry["numerical_gap_final"]), expected, places=8)
            self.assertAlmostEqual(float(entry["b_minus_final"]), 0.0, places=8)

    def test_hessian_ellipticity_0_to_1_vs_p2_hyperbolic_indefinite(self) -> None:
        res = lab.run_hessian_ellipticity_trials()
        self.assertLess(float(res["max_finite_diff_err"]), 1e-6)
        self.assertLess(float(res["max_quadratic_form_err"]), 1e-12)
        self.assertGreater(float(res["min_elliptic_eigenvalue"]), 0.0)
        ell = res["elliptic"]
        for p in (0.2, 0.5, 0.8):
            entry = ell[f"p_{p:.1f}"]
            self.assertTrue(bool(entry["strictly_positive_definite"]))
            for row in entry["points"]:
                self.assertGreater(float(row["lambda_min"]), 0.0)
                self.assertGreater(float(row["det"]), 0.0)
        hyp = res["hyperbolic_p2"]
        self.assertTrue(bool(hyp["indefinite"]))
        self.assertAlmostEqual(float(hyp["lambda_min"]), -1.0, places=12)
        self.assertAlmostEqual(float(hyp["lambda_max"]), 1.0, places=12)

    def test_discrete_elliptic_p_relaxation_vs_hyperbolic_wave(self) -> None:
        res = lab.run_elliptic_p_relaxation_trials()
        smp = res["strong_minimum_principle"]
        self.assertTrue(bool(smp["collapsed_to_zero"]))
        self.assertTrue(bool(smp["all_nodes_forced_zero_by_connectivity"]))
        self.assertLess(float(smp["final_max_gap"]), 1e-10)
        rel = res["elliptic_relaxation"]
        for p in (0.2, 0.5, 0.8):
            entry = rel[f"p_{p:.1f}"]
            self.assertGreater(float(entry["initial_max_gap"]), 0.7)
            self.assertLess(float(entry["decay_ratio"]), 0.05)
        self.assertGreater(float(res["hyperbolic_p2_wave_final_amp"]), 0.5)

    def test_radar_spatial_triangle_inequality_and_splitting_isometry(self) -> None:
        res = lab.run_radar_spatial_metric_trials()
        s1 = res["slice_1d"]
        s2 = res["slice_2d"]
        self.assertEqual(int(s1["triples_checked"]), 343)
        self.assertEqual(int(s1["triangle_violations"]), 0)
        self.assertEqual(float(s1["max_self_err"]), 0.0)
        self.assertEqual(float(s1["max_sym_err"]), 0.0)
        self.assertEqual(float(s1["max_isometry_err"]), 0.0)
        self.assertEqual(int(s2["triples_checked"]), 15625)
        self.assertEqual(int(s2["triangle_violations"]), 0)
        self.assertEqual(float(s2["max_sym_err"]), 0.0)

    def test_blowup_curvature_and_gap_tendsto_zero(self) -> None:
        res = lab.run_blowup_scaling_trials()
        self.assertTrue(bool(res["k_eps_monotone_to_zero"]))
        self.assertTrue(bool(res["gap_eps_monotone_to_zero"]))
        self.assertAlmostEqual(float(res["final_k_eps"]), 1e-6, places=12)
        self.assertLess(float(res["final_gap_eps"]), 4e-4)

    def test_boundary_markers_and_run_all_trials(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        out = lab.run_all_trials()
        self.assertEqual(out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(bool(out["never_certified_by_finite_logs"]))

    def test_invalid_inputs_raise_value_error(self) -> None:
        with self.assertRaises(ValueError):
            lab.desitter2d_tau_to_line(1.2, 5.0)
        with self.assertRaises(ValueError):
            lab.lorentz_p_hamiltonian(0.5, 1.0, 2.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
