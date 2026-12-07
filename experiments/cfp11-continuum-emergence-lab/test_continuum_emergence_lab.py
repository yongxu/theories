#!/usr/bin/env python3
"""Unit tests for CFP11 Continuum Emergence Labs (`-B -O -W error` safe, zero bare `assert`)."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import kr_phase_and_gh_lab as kr_lab  # noqa: E402
import tcd_curvature_and_4d_lab as tcd_lab  # noqa: E402

NEVER_CERTIFIED_BY_FINITE_LOGS = True


class TestKRPhaseAndGHLab(unittest.TestCase):
    def test_kr_quadratic_links_and_height_three_vs_diamond_grids(self) -> None:
        for m in (2, 4, 6, 8):
            kr = kr_lab.build_kr_poset(m)
            self.assertEqual(kr["n"], 4 * m)
            self.assertEqual(kr["height"], 3)
            self.assertEqual(kr["link_count"], 4 * m * m)

        # 2D, 3D, 4D diamond grids satisfy linear link bound <= dim * N and growing height
        for dim, side in ((2, 5), (3, 4), (4, 3)):
            g = kr_lab.build_diamond_grid(dim, side)
            n = int(g["n"])
            self.assertEqual(n, side ** dim)
            self.assertEqual(g["link_count"], g["expected_link_count"])
            self.assertLessEqual(int(g["link_count"]), dim * n)
            self.assertEqual(g["height"], dim * (side - 1) + 1)

        # At matched element count N = 16 (m=4 KR vs 4x4 2D diamond): KR links=64, 2D=24
        kr16 = kr_lab.build_kr_poset(4)
        d16 = kr_lab.build_diamond_grid(2, 4)
        self.assertEqual(kr16["n"], d16["n"])
        self.assertGreater(int(kr16["link_count"]), 2 * int(d16["link_count"]))
        self.assertGreater(int(d16["height"]), int(kr16["height"]))

    def test_loomis_carlip_phase_transition_across_beta_c(self) -> None:
        c_act = 0.25
        beta_c = kr_lab.loomis_carlip_critical_beta(c_act)
        self.assertAlmostEqual(beta_c, math.log(2.0), places=12)

        sweep = kr_lab.loomis_carlip_phase_sweep(c_act=c_act, n_values=(20, 40, 80, 140))
        for beta, pts in sweep["below_curves"].items():
            self.assertLess(beta, beta_c)
            # Below beta_c, log(Z_KR / Z_man) diverges positively as n grows
            self.assertGreater(pts[-1]["log_ratio"], pts[0]["log_ratio"] + 50.0)
            self.assertGreater(pts[-1]["log_ratio"], 0.0)

        for beta, pts in sweep["above_curves"].items():
            self.assertGreater(beta, beta_c)
            # Above beta_c, log(Z_KR / Z_man) decays below -gamma*n^2 bound and ratio -> 0
            self.assertLess(pts[-1]["log_ratio"], pts[-1]["gamma_n2_bound"])
            self.assertLess(pts[-1]["ratio"], 1e-12)

    def test_discrete_sormani_vega_null_distance_metric_axioms(self) -> None:
        side = 4
        n = side * side
        coords = [(i % side, i // side) for i in range(n)]
        masks = [0] * n
        for i in range(n):
            ui, vi = coords[i]
            m = 0
            for j in range(i + 1, n):
                uj, vj = coords[j]
                if ui <= uj and vi <= vj:
                    m |= 1 << j
            masks[i] = m
        tau = [float(u + v) + 0.05 * float(u) for u, v in coords]
        ax = kr_lab.verify_null_distance_axioms(masks, tau)
        self.assertTrue(bool(ax["axioms_hold"]))
        self.assertLessEqual(float(ax["max_self_dist"]), 1e-11)
        self.assertGreater(float(ax["min_distinct_dist"]), 0.0)
        self.assertLessEqual(float(ax["max_symmetry_err"]), 1e-11)
        self.assertLessEqual(float(ax["max_triangle_violation"]), 1e-11)
        self.assertLessEqual(float(ax["max_causal_time_diff_err"]), 1e-11)

    def test_gromov_hausdorff_convergence_error_decays_with_n(self) -> None:
        rows = kr_lab.measure_sprinkling_gh_convergence(
            n_values=(25, 60, 140, 260),
            trials_per_n=4,
        )
        for r in rows:
            self.assertEqual(r["axioms_ok"], 1.0)
        # Covering radius, distortion, and GH upper bound all shrink cleanly as N grows
        self.assertLess(rows[-1]["mean_covering_radius"], rows[0]["mean_covering_radius"] * 0.5)
        self.assertLess(rows[-1]["mean_metric_distortion"], rows[0]["mean_metric_distortion"] * 0.5)
        self.assertLess(rows[-1]["mean_gh_upper_bound"], rows[0]["mean_gh_upper_bound"] * 0.5)
        self.assertLess(rows[-1]["mean_gh_upper_bound"], 0.35)


class TestTCDCurvatureAnd4DLab(unittest.TestCase):
    def test_tcd_ode_u_concavity_and_bonnet_myers_bound(self) -> None:
        res_zero = tcd_lab.integrate_tcd_entropy_ode(k_curv=0.0, n_dim=4.0, tau=1.5, excess=0.1)
        self.assertLess(float(res_zero["max_identity_err"]), 1e-4)
        self.assertTrue(bool(res_zero["concavity_holds"]))

        res_pos = tcd_lab.integrate_tcd_entropy_ode(k_curv=1.0, n_dim=4.0, tau=2.0, excess=0.0)
        self.assertLess(float(res_pos["max_identity_err"]), 1e-4)
        self.assertTrue(bool(res_pos["concavity_holds"]))

        # Sub-critical tau < pi * sqrt(N/K) keeps u > 0 on (0, 1); super-critical crosses 0
        bm_sub = tcd_lab.integrate_sturm_u_ode(k_curv=1.0, n_dim=4.0, tau=5.5)
        bm_super = tcd_lab.integrate_sturm_u_ode(k_curv=1.0, n_dim=4.0, tau=7.0)
        self.assertAlmostEqual(float(bm_sub["tau_bonnet_myers_bound"]), 2.0 * math.pi, places=10)
        self.assertTrue(bool(bm_sub["positive_on_open_interval"]))
        self.assertIsNone(bm_sub["first_interior_zero_s"])
        self.assertFalse(bool(bm_super["positive_on_open_interval"]))
        self.assertIsNotNone(bm_super["first_interior_zero_s"])

    def test_bishop_gromov_volume_ratio_monotonicity_and_countermodel(self) -> None:
        ok = tcd_lab.bishop_gromov_volume_ratios(k_curv=1.0, n_dim=4.0, delta_curv=0.6)
        self.assertTrue(bool(ok["monotone_nonincreasing"]))
        self.assertLess(float(ok["final_vol_ratio"]), float(ok["initial_vol_ratio"]))

        bad = tcd_lab.bishop_gromov_volume_ratios(k_curv=1.0, n_dim=4.0, delta_curv=-0.6)
        self.assertFalse(bool(bad["monotone_nonincreasing"]))
        self.assertGreater(float(bad["final_vol_ratio"]), float(bad["initial_vol_ratio"]))

    def test_alexandrov_scalar_curvature_ds2_vs_m2_and_countermodels(self) -> None:
        alex = tcd_lab.alexandrov_ds2_vs_m2_sweep(h_hubble=0.8)
        r_exact = float(alex["r_exact"])
        rows = alex["rows"]
        for row in rows:
            self.assertLess(row["quad_rel_err"], 1e-4)
            self.assertAlmostEqual(row["r_hat_m2"], 0.0, places=12)
        # Error in extracted scalar curvature shrinks monotonically as tau -> 0
        self.assertLess(rows[-1]["r_hat_err"], rows[0]["r_hat_err"] * 0.01)
        self.assertAlmostEqual(rows[-1]["r_hat_ds2"], r_exact, places=3)

        # Conical deficit countermodel: constant volume gap & diverging curvature estimator
        cone = tcd_lab.conical_deficit_countermodel(deficit_delta=0.15)
        self.assertAlmostEqual(cone[0]["vol_ratio"], 0.85, places=12)
        self.assertAlmostEqual(cone[-1]["vol_ratio"], 0.85, places=12)
        self.assertGreater(cone[-1]["r_hat_divergent"], 100.0 * cone[0]["r_hat_divergent"])

        # H < 1 fractal / fBm countermodel diverges while H = 1 stays constant 1
        frac = tcd_lab.fractal_fbm_roughness_countermodel()
        for hurst in (0.3, 0.5, 0.75):
            pts = frac[hurst]
            self.assertGreater(pts[-1]["roughness_ratio"], 10.0 * pts[0]["roughness_ratio"])
        for pt in frac[1.0]:
            self.assertAlmostEqual(pt["roughness_ratio"], 1.0, places=12)

    def test_weyl_counts_and_4d_verlet_orbit_selection(self) -> None:
        weyl = tcd_lab.weyl_dimension_table((3, 4, 5, 6, 7, 8))
        self.assertEqual(weyl, {3: 0, 4: 10, 5: 35, 6: 84, 7: 168, 8: 300})

        # Analytic effective-potential second derivative sign
        self.assertGreater(tcd_lab.effective_potential_second_deriv_at_orbit(3, 1.0, 1.0), 0.0)
        self.assertEqual(tcd_lab.effective_potential_second_deriv_at_orbit(4, 1.0, 1.0), 0.0)
        self.assertLess(tcd_lab.effective_potential_second_deriv_at_orbit(5, 1.0, 1.0), 0.0)

        # Verify numerical finite-difference vs closed-form derivatives of V_eff
        eps = 1e-6
        for d in (3, 4, 5):
            l_val, k_val, r0 = 1.2, 1.0, 1.0
            vp_num = (
                tcd_lab.effective_potential(d, l_val, k_val, r0 + eps)
                - tcd_lab.effective_potential(d, l_val, k_val, r0 - eps)
            ) / (2.0 * eps)
            vp_exact = tcd_lab.effective_potential_first_deriv(d, l_val, k_val, r0)
            self.assertAlmostEqual(vp_num, vp_exact, places=5)

            vpp_num = (
                tcd_lab.effective_potential_first_deriv(d, l_val, k_val, r0 + eps)
                - tcd_lab.effective_potential_first_deriv(d, l_val, k_val, r0 - eps)
            ) / (2.0 * eps)
            vpp_exact = tcd_lab.effective_potential_second_deriv(d, l_val, k_val, r0)
            self.assertAlmostEqual(vpp_num, vpp_exact, places=5)

        # Velocity-Verlet orbit stability: d=3 bounded vs d=4/d=5 unstable under identical 2% kicks
        orb3 = tcd_lab.simulate_verlet_orbit(3, dr_init=-0.03, v_scale=0.98)
        orb4_in = tcd_lab.simulate_verlet_orbit(4, dr_init=-0.03, v_scale=0.98)
        orb4_out = tcd_lab.simulate_verlet_orbit(4, dr_init=0.03, v_scale=1.02)
        orb5_in = tcd_lab.simulate_verlet_orbit(5, dr_init=-0.03)
        orb5_out = tcd_lab.simulate_verlet_orbit(5, dr_init=0.03)

        self.assertEqual(orb3["outcome"], "bounded")
        self.assertLess(float(orb3["max_energy_drift"]), 1e-4)
        self.assertGreater(float(orb3["r_min"]), 0.85)
        self.assertLess(float(orb3["r_max"]), 1.1)
        self.assertEqual(orb4_in["outcome"], "collapsed")
        self.assertEqual(orb4_out["outcome"], "escaped")
        self.assertEqual(orb5_in["outcome"], "collapsed")
        self.assertEqual(orb5_out["outcome"], "escaped")

    def test_epistemic_exports_and_run_all_trials(self) -> None:
        self.assertIs(NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertIs(kr_lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertIs(tcd_lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)

        s1 = kr_lab.run_all_trials()
        s2 = tcd_lab.run_all_trials()
        self.assertIs(s1["never_certified_by_finite_logs"], True)
        self.assertIs(s2["never_certified_by_finite_logs"], True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
