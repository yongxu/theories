"""Focused unit tests verifying mathematical invariants of the sheaf dynamics."""

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

import unittest
import numpy as np

from sheaf_cancer_sim import (
    NORMAL,
    TYPE_I,
    TYPE_II,
    SimConfig,
    assemble_coboundary_matrix,
    assemble_sheaf_laplacian,
    build_outgoing_projections,
    build_so2_gauge_sheaf,
    build_topology,
    compute_edge_conductances,
    compute_matrix_probe_residuals,
    hodge_harmonic_residual,
    run_covariant_gradient_flow,
    run_simulation,
    sheaf_gluing_energy,
    sheaf_spectral_metrics,
)


class TestSheafInvariants(unittest.TestCase):
    """Mathematical and numerical invariants of the cellular sheaf model."""

    def test_sheaf_laplacian_psd_symmetry_and_kernel_global_sections(self) -> None:
        """L_F is symmetric PSD and ker(L_F) == H^0 (global sections) for identity & general maps."""
        edges, _, _ = build_topology(6, 6, "torus")
        n_nodes = 36
        rng = np.random.default_rng(42)

        # Case 1: Faithful identity projections on connected lattice -> dim(ker) = 2 (constant vectors in R^2)
        g_pos = rng.uniform(0.3, 1.5, size=n_nodes)
        g_edge = compute_edge_conductances(g_pos, edges)
        clone_norm = np.zeros(n_nodes, dtype=np.int32)
        x_rand = rng.normal(size=(n_nodes, 2))
        p_u, p_v = build_outgoing_projections(x_rand, clone_norm, edges)
        l_f = assemble_sheaf_laplacian(n_nodes, edges, g_edge, p_u, p_v)

        self.assertTrue(np.allclose(l_f, l_f.T, atol=1e-12), "L_F must be symmetric")
        evals = np.linalg.eigvalsh(l_f)
        self.assertGreaterEqual(np.min(evals), -1e-11, "L_F must be positive semi-definite")

        lam2, dim_h0 = sheaf_spectral_metrics(l_f, stalk_dim=2, tol=1e-8)
        self.assertEqual(dim_h0, 2, "Connected R^2 identity sheaf must have dim H^0 == 2")
        self.assertGreater(lam2, 0.0, "Connected sheaf must have positive algebraic connectivity")

        # Verify global sections lie in ker(L_F) and x^T L_F x == E_F(x)
        global_sec = np.tile(np.array([2.3, -1.7]), (n_nodes, 1)).reshape(-1)
        self.assertLess(np.linalg.norm(l_f @ global_sec), 1e-11)

        x_flat = x_rand.reshape(-1)
        quad_form = float(x_flat @ (l_f @ x_flat))
        dirichlet = sheaf_gluing_energy(x_rand, edges, g_edge, p_u, p_v)
        self.assertAlmostEqual(quad_form, dirichlet, places=10)

        # Case 2: Decouple one node (Type I: g_0 = 0) -> dim(ker) jumps from 2 to 4, lambda2 -> 0
        g_dec = g_pos.copy()
        g_dec[0] = 0.0
        g_edge_dec = compute_edge_conductances(g_dec, edges)
        l_f_dec = assemble_sheaf_laplacian(n_nodes, edges, g_edge_dec, p_u, p_v)
        lam2_dec, dim_h0_dec = sheaf_spectral_metrics(l_f_dec, stalk_dim=2, tol=1e-8)
        self.assertEqual(dim_h0_dec, 4, "Decoupling 1 node adds 2 kernel dimensions (4 total)")
        self.assertAlmostEqual(lam2_dec, 0.0, places=10)

    def test_type_ii_spoofer_static_gluing_stealth(self) -> None:
        """Type II spoofer achieves near-zero static gluing energy while diverging internally."""
        edges, _, _ = build_topology(6, 6, "torus")
        n_nodes = 36
        x = np.tile(np.array([1.5, -0.8]), (n_nodes, 1))
        # Node 7 becomes a Type II spoofer with radically diverged internal state
        x[7] = np.array([-3.2, 4.1])
        clone_type = np.zeros(n_nodes, dtype=np.int32)
        clone_type[7] = TYPE_II
        g_edge = np.ones(edges.shape[0], dtype=np.float64)

        p_u, p_v = build_outgoing_projections(x, clone_type, edges)
        l_f = assemble_sheaf_laplacian(n_nodes, edges, g_edge, p_u, p_v)
        self.assertTrue(np.allclose(l_f, l_f.T, atol=1e-11))
        self.assertGreaterEqual(np.min(np.linalg.eigvalsh(l_f)), -1e-11)

        e_static = sheaf_gluing_energy(x, edges, g_edge, p_u, p_v)
        self.assertLess(e_static, 1e-10, "Static gluing energy must be blind to single-node Type II spoof")

    def test_zero_drift_pure_cooperator_equilibrium(self) -> None:
        """At drift_speed=0, obs_noise=0, and zero mutations, pure cooperators stay at equilibrium."""
        cfg = SimConfig(
            n_steps=120,
            drift_speed=0.0,
            obs_noise=0.0,
            mut_rate_type1=0.0,
            mut_rate_type2=0.0,
            mut_rate_resistant=0.0,
            p_inspect=1.2,
            g_base=1.5,
            seed=7,
        )
        res = run_simulation(cfg, record_history=True)
        hist = res["history"]
        self.assertEqual(res["survived"], 1.0)
        self.assertEqual(res["final_rogue_frac"], 0.0)
        self.assertEqual(res["false_kill_rate"], 0.0, "Zero drift must produce zero false pioneer kills")
        self.assertGreater(res["final_tracking_acc"], 0.999)
        self.assertLess(np.max(hist["gluing_energy"]), 1e-12)
        self.assertGreater(res["final_R"], cfg.r_init)

    def test_deterministic_seed_reproducibility_and_no_nan(self) -> None:
        """Identical seeds yield bitwise identical trajectories; no NaNs or overflow at extreme g."""
        cfg_a = SimConfig(n_steps=150, g_base=0.8, p_inspect=0.55, proofreading_depth=2, init_type2=2, seed=12345)
        cfg_b = SimConfig(n_steps=150, g_base=0.8, p_inspect=0.55, proofreading_depth=2, init_type2=2, seed=12345)
        res_a = run_simulation(cfg_a, record_history=True)
        res_b = run_simulation(cfg_b, record_history=True)

        for key in ("R", "lambda2", "gluing_energy", "rogue_frac", "tracking_acc"):
            self.assertTrue(np.array_equal(res_a["history"][key], res_b["history"][key]))
            self.assertTrue(np.all(np.isfinite(res_a["history"][key])))

        # Extreme high-conductance stress check (must remain finite without NaN/overflow)
        cfg_extreme = SimConfig(n_steps=100, g_base=25.0, p_inspect=1.5, seed=99)
        res_ext = run_simulation(cfg_extreme, record_history=True)
        for key, arr in res_ext["history"].items():
            self.assertTrue(np.all(np.isfinite(arr)), f"Non-finite values in {key}")
        self.assertTrue(np.all(np.isfinite(res_ext["final_x"])))

    def test_matrix_probe_so2_gauge_hodge_and_prop2a_bound(self) -> None:
        """Verify unified matrix probes, SO(2) flat/frustrated cohomology, Hodge flow, and Prop 2A bound."""
        edges, adj, _ = build_topology(6, 6, "torus")
        n_nodes = 36
        deg = np.sum(adj, axis=1)
        rng = np.random.default_rng(2026)

        # (i) Zero-noise matrix probe residual matches exact (1/deg(i)) sum ||(P_tilde - I_2)(sigma u)||_2
        x = rng.normal(1.5, 0.4, size=(n_nodes, 2))
        clone_type = np.zeros(n_nodes, dtype=np.int32)
        clone_type[5] = TYPE_II
        clone_type[19] = TYPE_II
        p_u, p_v = build_outgoing_projections(x, clone_type, edges)
        probes = rng.normal(size=(n_nodes, 4, 2))
        probes /= np.linalg.norm(probes, axis=2, keepdims=True)
        sigma = 0.85
        res_mat = compute_matrix_probe_residuals(p_u, p_v, edges, n_nodes, deg, probes, sigma)

        eye2 = np.eye(2)
        for node_i in (0, 5, 19):
            for k in range(4):
                u_pert = sigma * probes[node_i, k]
                vals = []
                for e_idx, (u_e, v_e) in enumerate(edges):
                    if u_e == node_i:
                        vals.append(np.linalg.norm((p_u[e_idx] - eye2) @ u_pert))
                    elif v_e == node_i:
                        vals.append(np.linalg.norm((p_v[e_idx] - eye2) @ u_pert))
                expected = float(np.mean(vals))
                self.assertAlmostEqual(res_mat[node_i, k], expected, places=10)
        self.assertAlmostEqual(float(np.max(res_mat[0])), 0.0, places=12)

        # (ii) Non-identity SO(2) flat sheaf (dim H^0 = 2) vs frustrated sheaf (dim H^0 = 0, lambda_1 > 0)
        g_unit = np.ones(edges.shape[0], dtype=np.float64)
        p_u_flat, p_v_flat, _ = build_so2_gauge_sheaf(edges, n_nodes, seed=11, holonomy_angle=0.0)
        l_flat = assemble_sheaf_laplacian(n_nodes, edges, g_unit, p_u_flat, p_v_flat)
        lam_d1_flat, dim_h0_flat = sheaf_spectral_metrics(l_flat, stalk_dim=2)
        evals_flat = np.linalg.eigvalsh(l_flat)
        self.assertEqual(dim_h0_flat, 2)
        self.assertLess(evals_flat[1], 1e-10)
        self.assertGreater(lam_d1_flat, 0.1)

        p_u_frust, p_v_frust, _ = build_so2_gauge_sheaf(edges, n_nodes, seed=11, holonomy_angle=0.8)
        l_frust = assemble_sheaf_laplacian(n_nodes, edges, g_unit, p_u_frust, p_v_frust)
        _, dim_h0_frust = sheaf_spectral_metrics(l_frust, stalk_dim=2)
        evals_frust = np.linalg.eigvalsh(l_frust)
        self.assertEqual(dim_h0_frust, 0)
        self.assertGreater(evals_frust[0], 1e-3)

        # (iii) Proposition 3 covariant gradient flow converges to Hodge harmonic residual < 1e-10
        b_vec = rng.normal(0.0, 1.0, size=2 * edges.shape[0])
        flow_res = run_covariant_gradient_flow(
            n_nodes, edges, g_unit, p_u_frust, p_v_frust, b_vec, n_flow_steps=600, dt_flow=0.50
        )
        self.assertGreater(flow_res["harmonic_energy"], 1.0)
        self.assertLess(flow_res["final_error"], 1e-10)

        # (iv) Proposition 2A spectral upper bound on non-identity SO(2) flat sheaf
        # Rogue subset C = 3x3 block (|C|=9, |V\C|=27, |dC|=12)
        c_nodes = {r * 6 + c for r in range(3) for c in range(3)}
        cut_mask = np.array([(u in c_nodes) != (v in c_nodes) for u, v in edges], dtype=bool)
        cut_size = int(np.sum(cut_mask))
        factor = (cut_size * n_nodes) / (len(c_nodes) * (n_nodes - len(c_nodes)))
        for eps in (0.0, 0.05, 0.25, 0.6, 1.0):
            g_eps = np.where(cut_mask, eps, 1.0)
            l_eps = assemble_sheaf_laplacian(n_nodes, edges, g_eps, p_u_flat, p_v_flat)
            lam_d1_eps, _ = sheaf_spectral_metrics(l_eps, stalk_dim=2)
            self.assertLessEqual(lam_d1_eps, eps * factor + 1e-10)

    def test_l6_controller_zero_label_leakage(self) -> None:
        """L6 Homeorhetic Plasticity Controller must never read hidden clone_type or step_false_kills."""
        import inspect
        import sheaf_cancer_sim as scs

        src = inspect.getsource(scs.run_simulation)
        marker = "# 8. L6 Homeorhetic Plasticity Controller"
        end_marker = "total_tracking_err +="
        start = src.index(marker)
        end = src.index(end_marker, start)
        l6_block = src[start:end]
        self.assertNotIn("step_false_kills", l6_block)
        self.assertNotIn("clone_type", l6_block)


if __name__ == "__main__":
    unittest.main(verbosity=2)
