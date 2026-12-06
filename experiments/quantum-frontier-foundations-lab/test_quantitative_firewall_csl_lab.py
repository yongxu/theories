"""Unit tests for quantitative_firewall_csl_lab (python3 -B -O safe, zero bare asserts)."""

from __future__ import annotations

import ast
import math
from pathlib import Path
import sys
import unittest

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import quantitative_firewall_csl_lab as lab  # noqa: E402


class TestQuantitativeFirewallCSLLab(unittest.TestCase):
    def test_01_csl_fringe_error_prob_bounds_and_monotonicity(self) -> None:
        t = 1.5
        p_small = lab.SpatialCSLParams(
            lam=0.02, r_c=2.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
        )
        p_large = lab.SpatialCSLParams(
            lam=0.10, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
        )
        err_small = lab.csl_fringe_error_prob(p_small, t)
        err_large = lab.csl_fringe_error_prob(p_large, t)
        self.assertGreater(err_small, 0.0)
        self.assertLess(err_small, 0.5)
        self.assertGreater(err_large, err_small)
        self.assertLess(err_large, 0.5)

        # Zero separation yields zero collapse rate and zero fringe error
        p_zero_dx = lab.SpatialCSLParams(
            lam=0.5, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=0.0
        )
        self.assertEqual(lab.spatial_collapse_rate(p_zero_dx), 0.0)
        self.assertEqual(lab.csl_fringe_error_prob(p_zero_dx, t), 0.0)

    def test_02_ville_eprocess_typeI_control_and_superthreshold_power(self) -> None:
        p_null = lab.SpatialCSLParams(
            lam=0.05, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
        )
        p_sub = lab.SpatialCSLParams(
            lam=0.04, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
        )
        p_super = lab.SpatialCSLParams(
            lam=0.40, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
        )
        res = lab.simulate_ville_eprocess_trials(
            p_null, p_sub, p_super, t_shot=1.0, alpha=0.05, horizon=200, n_trials=300
        )
        self.assertLessEqual(res["fringe_empirical_typeI"], res["alpha"])
        self.assertLessEqual(res["heat_empirical_typeI"], res["alpha"])
        self.assertGreater(res["fringe_super_power"], 0.90)
        self.assertGreater(res["heat_super_power"], 0.95)
        self.assertLess(res["fringe_super_mean_stop"], 150.0)
        self.assertLess(res["heat_super_mean_stop"], 20.0)

    def test_03_binary_kl_chi_sq_and_quadratic_weak_signal_bound(self) -> None:
        for p_val, q_val in [(0.45, 0.50), (0.35, 0.50), (0.20, 0.30), (0.85, 0.70)]:
            kl = lab.binary_kl(p_val, q_val)
            chi = lab.binary_chi_sq_bound(p_val, q_val)
            self.assertGreaterEqual(kl, 0.0)
            self.assertLessEqual(kl, chi + 1e-15)

        for lam in (1.0e-8, 1.0e-4, 1.0e-2, 0.2):
            p = lab.SpatialCSLParams(
                lam=lam, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
            )
            t = 1.0
            kl_sym = lab.symmetric_fringe_kl(p, t)
            gamma_t_sq = (lab.spatial_collapse_rate(p) * t) ** 2
            self.assertLessEqual(kl_sym, gamma_t_sq + 1e-15)

    def test_04_wald_chernoff_curve_monotonicity_and_indistinguishability_window(self) -> None:
        alpha = 0.05
        beta = 0.10
        budget = 10 ** 6
        rows = lab.compute_wald_chernoff_curve(
            r_c_values=(1.0e-7,),
            lam_exponents=(-16.0, -12.0, -8.0, -4.0, 0.0),
            alpha=alpha,
            beta=beta,
            fixed_budget_n=budget,
        )
        # Larger lambda strictly reduces sample complexity N_min
        for i in range(len(rows) - 1):
            self.assertGreater(rows[i]["n_min"], rows[i + 1]["n_min"])
        # Weakest regime falls strictly below log(1/alpha) and budget < N_min
        self.assertTrue(rows[0]["below_log_inv_alpha_threshold"])
        self.assertTrue(rows[0]["undetectable_at_fixed_budget"])
        self.assertGreater(rows[0]["n_min"], budget)
        # Strongest regime exceeds budget and achieves N_min <= budget
        self.assertFalse(rows[-1]["undetectable_at_fixed_budget"])
        self.assertLessEqual(rows[-1]["n_min"], budget)

    def test_05_published_csl_benchmark_table_and_never_certified_flag(self) -> None:
        table = lab.published_csl_benchmark_table(alpha=0.05, beta=0.10, fixed_budget_n=10 ** 6)
        self.assertEqual(table["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(len(table["regimes"]), 3)
        by_name = {row["name"]: row for row in table["candidates"]}

        # Strong and Adler scales are refuted by experimental floors
        self.assertTrue(by_name["strong_csl_1e-1"]["is_refuted_by_any"])
        self.assertTrue(by_name["adler_1e-7"]["is_refuted_by_any"])
        self.assertIn("cold_atom_matter_wave_interferometry", by_name["strong_csl_1e-1"]["refuted_by"])
        self.assertIn("lisa_pathfinder_force_noise", by_name["adler_1e-7"]["refuted_by"])
        self.assertIn("underground_ge_xray_heating", by_name["adler_1e-7"]["refuted_by"])

        # GRW and ultra-weak positive (lam > 0) remain unrefuted and inside finite-budget window
        self.assertFalse(by_name["grw_1e-16"]["is_refuted_by_any"])
        self.assertFalse(by_name["ultraweak_1e-22"]["is_refuted_by_any"])
        self.assertTrue(by_name["grw_1e-16"]["below_log_inv_alpha_window"])
        self.assertTrue(by_name["ultraweak_1e-22"]["below_log_inv_alpha_window"])

    def test_06_finite_budget_never_certifies_zero_collapse_witness(self) -> None:
        # For any finite budget N and confidence alpha, constructive small lam > 0 beats log(1/alpha)
        alpha = 0.01
        beta = 0.05
        log_inv_alpha = math.log(1.0 / alpha)
        for budget in (10 ** 3, 10 ** 6, 10 ** 9):
            lam = 0.5 * min(1.0, math.sqrt(log_inv_alpha / (budget + 1.0)))
            p = lab.SpatialCSLParams(
                lam=lam, r_c=1.0e-7, mass=lab.M_NUCLEON_SI, hbar=lab.HBAR_SI, dx=2.6e-7
            )
            expected_llr = budget * lab.symmetric_fringe_kl(p, 1.0)
            self.assertLess(expected_llr, log_inv_alpha)
            self.assertGreater(lab.wald_chernoff_n_min(alpha, beta, lab.symmetric_fringe_kl(p, 1.0)), budget)

    def test_07_firewall2_unoriented_capture_vs_oriented_open_future_guard(self) -> None:
        comp = lab.run_firewall2_guard_comparison()
        unoriented = comp["unoriented_capture"]
        oriented = comp["oriented_guard"]

        # Un-oriented optimizer violates reread_tol silently with 0.0 probe signal
        self.assertIsNone(unoriented["alarm_step"])
        self.assertGreater(unoriented["final_pre_base_dist"], unoriented["reread_tol"])
        self.assertEqual(unoriented["final_probe_signal"], 0.0)
        self.assertTrue(all(step["dpi_holds"] for step in unoriented["steps"]))

        # Oriented OpenFutureGuardInterface catches capture drift at step 1 before lock-in
        self.assertEqual(oriented["alarm_step"], 1)
        self.assertGreaterEqual(oriented["final_probe_signal"], oriented["eps_probe"])
        self.assertTrue(all(step["dpi_holds"] for step in oriented["steps"]))

        # Quiet unaliased probe bounds capture drift within tolerance
        quiet_sim = lab.OpenFutureGuardSimulator(
            holds_open_future=True, eps_probe=0.05, reread_tol=0.08
        )
        quiet_run = quiet_sim.simulate_trajectory(n_steps=4, drift_per_step=0.01)
        self.assertIsNone(quiet_run["alarm_step"])
        self.assertLessEqual(quiet_run["final_pre_base_dist"], quiet_run["reread_tol"])

    def test_08_zero_bare_asserts_in_lab_and_test_files(self) -> None:
        for py_file in (
            LAB_DIR / "quantitative_firewall_csl_lab.py",
            LAB_DIR / "test_quantitative_firewall_csl_lab.py",
        ):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {py_file.name}: {bare_asserts}")


if __name__ == "__main__":
    unittest.main()
