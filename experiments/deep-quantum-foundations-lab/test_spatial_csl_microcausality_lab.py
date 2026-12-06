"""Unit tests for spatial_csl_microcausality_lab (python3 -B -O safe, zero bare asserts)."""

from __future__ import annotations

import cmath
import math
from pathlib import Path
import sys
import unittest

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import spatial_csl_microcausality_lab as lab  # noqa: E402


class TestSpatialCSLCouplingAndExclusion(unittest.TestCase):
    def test_coupled_ratio_eliminates_lambda_and_joint_bounds(self) -> None:
        hbar = 1.054571817e-34
        mass = 1.67262192369e-27
        r_c = 1.0e-7
        dx = 2.0e-7
        t_int = 0.05

        p1 = lab.SpatialCSLParams(lam=0.05, r_c=r_c, mass=mass, hbar=hbar, dx=dx)
        p2 = lab.SpatialCSLParams(lam=0.75, r_c=r_c, mass=mass, hbar=hbar, dx=dx)

        # Ratio Gamma / P is strictly independent of lambda
        ratio1 = lab.spatial_collapse_rate(p1) / lab.spatial_heating_power(p1)
        ratio2 = lab.spatial_collapse_rate(p2) / lab.spatial_heating_power(p2)
        expected_ratio = (
            4.0 * mass * (r_c ** 2) * (-math.expm1(-(dx ** 2) / (4.0 * r_c ** 2))) / (hbar ** 2)
        )
        self.assertLess(abs(ratio1 - expected_ratio) / expected_ratio, 1e-13)
        self.assertLess(abs(ratio2 - expected_ratio) / expected_ratio, 1e-13)

        # Observable (v_obs, P_obs) ratio identity
        v_obs = math.exp(-lab.spatial_collapse_rate(p2) * t_int)
        p_obs = lab.spatial_heating_power(p2)
        obs_ratio = (-math.log(v_obs) / t_int) / p_obs
        self.assertLess(abs(obs_ratio - expected_ratio) / expected_ratio, 1e-13)

        # Joint falsification ceiling recovers p2.lam exactly at tight (v_obs, p_obs)
        c_vis = lab.visibility_lam_ceiling(r_c, dx, t_int, v_obs)
        c_heat = lab.heating_lam_ceiling(r_c, mass, hbar, p_obs)
        self.assertAlmostEqual(min(c_vis, c_heat), p2.lam, places=12)

    def test_2d_exclusion_parameter_space_and_monotonicity(self) -> None:
        scan = lab.scan_csl_exclusion_space()
        counts = scan["counts"]
        self.assertEqual(sum(counts.values()), scan["total_points"])
        self.assertGreater(counts["excluded_interferometry"] + counts["excluded_both_ceilings"], 0)
        self.assertGreater(counts["excluded_heating"] + counts["excluded_both_ceilings"], 0)
        self.assertGreater(counts["excluded_macro_floor"], 0)
        self.assertGreater(counts["unexcluded_window"], 0)

        # Heating ceiling tightens strictly as r_C decreases; visibility ceiling is non-decreasing and grows for r_C > dx
        rows = scan["ceilings_by_rc"]
        for i in range(len(rows) - 1):
            self.assertLess(rows[i]["lam_max_heat"], rows[i + 1]["lam_max_heat"])
            self.assertLessEqual(rows[i]["lam_max_interf"], rows[i + 1]["lam_max_interf"])
        self.assertLess(rows[0]["lam_max_interf"], rows[-1]["lam_max_interf"])

        # Zero separation kills coherence damping while heating remains strictly positive
        p_zero_dx = lab.SpatialCSLParams(lam=1e-10, r_c=1e-7, mass=1e-26, hbar=1.05e-34, dx=0.0)
        self.assertEqual(lab.spatial_collapse_rate(p_zero_dx), 0.0)
        self.assertGreater(lab.spatial_heating_power(p_zero_dx), 0.0)

    def test_firewall1_undetectability_window_arbitrary_thresholds(self) -> None:
        hbar = 1.054571817e-34
        mass = 1.67e-25
        t_int = 1.0
        dx = 1.0e-6
        for eps_v, eps_p in [(1e-3, 1e-30), (1e-9, 1e-38), (1e-12, 1e-42)]:
            w = lab.undetectable_csl_witness(mass, hbar, t_int, dx, eps_v, eps_p)
            vis_drop = -math.expm1(-lab.spatial_collapse_rate(w) * t_int)
            heat_p = lab.spatial_heating_power(w)
            self.assertGreater(w.lam, 0.0)
            self.assertGreater(w.r_c, 0.0)
            self.assertLess(vis_drop, eps_v)
            self.assertLess(heat_p, eps_p)


class TestCoupledLindbladMomentsAndTruncatedL2(unittest.TestCase):
    def test_rk4_moments_match_exact_and_conserve_robertson(self) -> None:
        # Dimensionless units where hbar = 1, m = 2, lam = 0.3, r_c = 0.5
        p = lab.SpatialCSLParams(lam=0.3, r_c=0.5, mass=2.0, hbar=1.0, dx=0.4)
        var_x0 = 1.0
        cov_xp0 = 0.4
        var_p0 = 0.5  # robertson_0 = 0.5 - 0.04 = 0.46 >= hbar^2/4 = 0.25
        t_final = 3.0

        exact = lab.csl_analytical_moments(p, var_x0, cov_xp0, var_p0, t_final)
        rk4 = lab.integrate_csl_moments_rk4(p, var_x0, cov_xp0, var_p0, t_final, steps=1500)

        self.assertAlmostEqual(rk4["var_x"], exact["var_x"], places=10)
        self.assertAlmostEqual(rk4["cov_xp"], exact["cov_xp"], places=10)
        self.assertAlmostEqual(rk4["var_p"], exact["var_p"], places=10)
        self.assertAlmostEqual(rk4["e_kin"], exact["e_kin"], places=10)
        self.assertAlmostEqual(exact["heating_delta_e"], exact["expected_heating"], places=12)

        # Robertson uncertainty strictly increases under positive heating
        robertson_0 = var_x0 * var_p0 - 0.25 * (cov_xp0 ** 2)
        self.assertGreaterEqual(robertson_0, 0.25 * (p.hbar ** 2))
        self.assertGreater(rk4["robertson_invariant"], robertson_0)

    def test_truncated_l2_pointer_dephasing_matches_lean_wh1_bridge(self) -> None:
        p = lab.SpatialCSLParams(lam=0.8, r_c=1.0, mass=1.0, hbar=1.0, dx=1.5)
        t = 1.25
        n_dim = 8
        gamma = lab.spatial_collapse_rate(p)

        # Every basis state |e_n><e_n| is strictly invariant under spatialModeFlip0 dephasing
        for k in range(n_dim):
            ket = [0j] * n_dim
            ket[k] = 1.0 + 0j
            rho_k = lab.pure_ket_density(ket)
            rho_out = lab.truncated_l2_dephasing_apply(p, t, rho_k)
            self.assertLess(lab.mat_max_abs(lab.mat_sub(rho_out, rho_k)), 1e-14)

        # Superposition |+> = (e_0 + e_1)/sqrt(2) decays by exact exp(-Gamma t)
        ket_plus = [0j] * n_dim
        ket_plus[0] = (1.0 / math.sqrt(2.0)) + 0j
        ket_plus[1] = (1.0 / math.sqrt(2.0)) + 0j
        rho_plus = lab.pure_ket_density(ket_plus)
        rho_out = lab.truncated_l2_dephasing_apply(p, t, rho_plus)

        self.assertAlmostEqual(lab.mat_trace(rho_out).real, 1.0, places=14)
        self.assertAlmostEqual(abs(lab.mat_trace(rho_out).imag), 0.0, places=14)
        self.assertAlmostEqual(2.0 * abs(rho_out[0][1]), math.exp(-gamma * t), places=14)
        # Expectation of |+><+| equals (1 + exp(-Gamma t)) / 2
        exp_plus = lab.mat_trace(lab.mat_mul(rho_out, rho_plus)).real
        self.assertAlmostEqual(exp_plus, 0.5 * (1.0 + math.exp(-gamma * t)), places=14)


class TestMultiQubitDiamondMicrocausality(unittest.TestCase):
    def test_2_and_3_and_4_qubit_diamond_net_no_signaling_and_chsh(self) -> None:
        p = lab.pauli_matrices()
        # Amplitude-damping local Kraus operators with gamma_ad = 0.37
        g = 0.37
        k0_ad = [[1.0 + 0j, 0j], [0j, math.sqrt(1.0 - g) + 0j]]
        k1_ad = [[0j, math.sqrt(g) + 0j], [0j, 0j]]

        # 2-qubit diamond net: left={0}, right={1}
        rho2 = lab.ghz_density_state(2)
        kraus2 = [lab.embed_site_operator(k, 0, 2) for k in (k0_ad, k1_ad)]
        obs2_r = lab.embed_site_operator(
            lab.mat_add(lab.mat_scale(0.6, p["X"]), lab.mat_scale(0.8, p["Z"])), 1, 2
        )
        res2 = lab.check_diamond_net_no_signaling(
            2, frozenset({0}), frozenset({1}), kraus2, obs2_r, rho2
        )
        self.assertTrue(res2["spacelike_disjoint"])
        self.assertLess(res2["tp_error"], 1e-13)
        self.assertLess(res2["max_commutator"], 1e-13)
        self.assertLess(res2["heisenberg_no_signaling_error"], 1e-13)
        self.assertLess(res2["expectation_signaling_error"], 1e-13)
        self.assertAlmostEqual(lab.chsh_value_on_sites(rho2, 0, 1, 2), 2.0 * math.sqrt(2.0), places=12)

        # 3-qubit diamond net: left={0, 1} (local CNOT), right={2}
        cnot_01 = [
            [1 + 0j, 0j, 0j, 0j],
            [0j, 1 + 0j, 0j, 0j],
            [0j, 0j, 0j, 1 + 0j],
            [0j, 0j, 1 + 0j, 0j],
        ]
        k_cnot_3 = [lab.mat_kronecker(cnot_01, p["I"])]
        rho3 = lab.ghz_density_state(3)
        obs3_r = lab.embed_site_operator(p["Y"], 2, 3)
        res3 = lab.check_diamond_net_no_signaling(
            3, frozenset({0, 1}), frozenset({2}), k_cnot_3, obs3_r, rho3
        )
        self.assertTrue(res3["spacelike_disjoint"])
        self.assertLess(res3["tp_error"], 1e-13)
        self.assertLess(res3["max_commutator"], 1e-13)
        self.assertLess(res3["heisenberg_no_signaling_error"], 1e-13)
        self.assertLess(res3["expectation_signaling_error"], 1e-13)

        # 4-qubit diamond net: left={0, 1}, right={2, 3} with Bell pair on (0, 2) x |+><+| on (1, 3)
        bell_02 = lab.mat_kronecker(
            lab.mat_kronecker(lab.ghz_density_state(2), p["I"]), p["I"]
        )
        # Swap qubit 1 and 2 on 4-qubit system? Instead test on GHZ_4 with multi-site right observable Z_2 X_3
        rho4 = lab.ghz_density_state(4)
        # Local two-branch channel on left={0, 1}: (I_0 X_1) with prob 0.4, (Z_0 H_1) with prob 0.6
        inv_s2 = 1.0 / math.sqrt(2.0)
        hadamard = [[inv_s2 + 0j, inv_s2 + 0j], [inv_s2 + 0j, -inv_s2 + 0j]]
        k4_0 = lab.mat_scale(math.sqrt(0.4), lab.embed_region_operators({0: p["I"], 1: p["X"]}, 4))
        k4_1 = lab.mat_scale(math.sqrt(0.6), lab.embed_region_operators({0: p["Z"], 1: hadamard}, 4))
        obs4_r = lab.embed_region_operators({2: p["Z"], 3: p["X"]}, 4)
        res4 = lab.check_diamond_net_no_signaling(
            4, frozenset({0, 1}), frozenset({2, 3}), [k4_0, k4_1], obs4_r, rho4
        )
        self.assertTrue(res4["spacelike_disjoint"])
        self.assertLess(res4["tp_error"], 1e-13)
        self.assertLess(res4["max_commutator"], 1e-13)
        self.assertLess(res4["heisenberg_no_signaling_error"], 1e-13)
        self.assertLess(res4["expectation_signaling_error"], 1e-13)

    def test_instantaneous_spacelike_collapse_wall_refuted(self) -> None:
        wall = lab.instantaneous_spacelike_collapse_wall(n_qubits=2, site_left=0, site_right=1)
        self.assertAlmostEqual(wall["exp_before"], 0.0, places=12)
        self.assertAlmostEqual(wall["exp_after"], 1.0, places=12)
        self.assertAlmostEqual(wall["spacelike_signal_delta"], 1.0, places=12)
        self.assertTrue(wall["violates_no_signaling"])


if __name__ == "__main__":
    unittest.main()
