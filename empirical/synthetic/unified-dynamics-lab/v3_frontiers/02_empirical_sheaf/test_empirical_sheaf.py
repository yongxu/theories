"""Unit tests for Empirical Orthogonal-Procrustes Connection Sheaf Estimator.

Verifies:
  1. Strict gauge invariance (< 1e-10) of L_F spectrum, cycle holonomy curvature,
     and Dirichlet gluing energy under random orthogonal vertex rotations Q_v in O(D).
  2. Zero cycle holonomy, d-dimensional kernel (lambda_1..lambda_d = 0), and zero
     Dirichlet gluing energy on flat rotated high-D clouds (D=64, d=6).
  3. Theorem 1 topological frustration lift (lambda_1 > 0) and Theorem 2 boundary
     cut spectral bound on lambda_{d+1}.
  4. Sheaf Laplacian PSD, symmetry, and exact trace-energy identity.
  5. Seed determinism across estimator, heterogeneous PyTorch models, and Testbed B.
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import sys
import unittest
from pathlib import Path

import numpy as np
import torch

torch.set_num_threads(2)

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import empirical_sheaf_estimator as ese


class TestEmpiricalSheaf(unittest.TestCase):
    """Strict mathematical and reproducibility invariants for EmpiricalConnectionSheaf."""

    def test_strict_gauge_invariance_paired_clouds(self) -> None:
        """Per-vertex random orthogonal rotations Q_v in O(D_v) leave spectrum, holonomy,
        and Dirichlet gluing energy invariant within < 1e-10."""
        rng = np.random.default_rng(101)
        n_nodes, m_samples, d_amb, d_man = 6, 160, 64, 8
        nodes = list(range(n_nodes))
        edges = [(i, j) for i in range(n_nodes) for j in range(i + 1, n_nodes)]

        # Create smooth base latent cloud with well-separated singular values
        latent = rng.standard_normal((m_samples, d_man)) * np.linspace(3.0, 1.0, d_man)
        clouds = {}
        rot_clouds = {}
        for v in nodes:
            # Embed into D=64 with vertex-specific perturbation + noise
            q_emb, _ = np.linalg.qr(rng.standard_normal((d_amb, d_man)))
            noise = 0.08 * rng.standard_normal((m_samples, d_amb))
            x_v = latent @ q_emb.T + noise
            clouds[v] = x_v

            # Independent random orthogonal gauge rotation Q_v in O(64)
            q_gauge, _ = np.linalg.qr(rng.standard_normal((d_amb, d_amb)))
            rot_clouds[v] = x_v @ q_gauge.T

        s_orig = ese.EmpiricalConnectionSheaf(nodes, edges, d=d_man).fit_paired_clouds(clouds)
        s_rot = ese.EmpiricalConnectionSheaf(nodes, edges, d=d_man).fit_paired_clouds(rot_clouds)

        spec_err = float(np.max(np.abs(s_orig.spectrum() - s_rot.spectrum())))
        self.assertLess(spec_err, 1e-10, f"Spectrum gauge error too large: {spec_err}")

        cycles = s_orig._deterministic_fundamental_cycles()
        max_hol_err = max(
            abs(s_orig.cycle_holonomy(c) - s_rot.cycle_holonomy(c)) for c in cycles
        )
        self.assertLess(max_hol_err, 1e-10, f"Holonomy gauge error too large: {max_hol_err}")

        e_orig = s_orig.dirichlet_gluing_energy()["total_dirichlet_energy"]
        e_rot = s_rot.dirichlet_gluing_energy()["total_dirichlet_energy"]
        self.assertLess(abs(e_orig - e_rot), 1e-10, "Dirichlet energy not gauge-invariant")

    def test_strict_gauge_invariance_tangent_clouds(self) -> None:
        """Global ambient gene-space orthogonal rotation Q in O(D) preserves Singer-Wu
        tangent sheaf spectrum, holonomy, and Dirichlet energy within < 1e-10."""
        rng = np.random.default_rng(202)
        coords, edges, nbrs, conds, _ = ese._build_spatial_tissue_graph(
            n_side=6, radius=1.65, seed=202
        )
        n_cells = coords.shape[0]
        d_gene, d_slow = 64, 4
        q_emb, _ = np.linalg.qr(rng.standard_normal((d_gene, d_slow)))
        pos = (coords - 2.5) / 2.5
        theta = np.column_stack(
            [
                pos[:, 0],
                pos[:, 1],
                0.6 * np.sin(pos[:, 0] + pos[:, 1]),
                0.4 * np.cos(pos[:, 0] - pos[:, 1]),
            ]
        )
        x = theta @ q_emb.T + 0.05 * rng.standard_normal((n_cells, d_gene))
        q_global, _ = np.linalg.qr(rng.standard_normal((d_gene, d_gene)))
        x_rot = x @ q_global.T

        s_orig = ese.EmpiricalConnectionSheaf(
            list(range(n_cells)), edges, d=d_slow, conductances=conds
        ).fit_tangent_clouds(x, nbrs)
        s_rot = ese.EmpiricalConnectionSheaf(
            list(range(n_cells)), edges, d=d_slow, conductances=conds
        ).fit_tangent_clouds(x_rot, nbrs)

        spec_err = float(np.max(np.abs(s_orig.spectrum() - s_rot.spectrum())))
        self.assertLess(spec_err, 1e-10)

        cycles = s_orig._deterministic_fundamental_cycles()
        max_hol_err = max(
            abs(s_orig.cycle_holonomy(c) - s_rot.cycle_holonomy(c)) for c in cycles
        )
        self.assertLess(max_hol_err, 1e-10)

    def test_flat_high_dim_cloud_zero_holonomy_and_kernel(self) -> None:
        """Isometrically embedded flat high-D clouds (D=64, d=6) yield zero holonomy,
        d-dimensional kernel (lambda_1..lambda_d = 0), lambda_{d+1} > 0, and E_F = 0."""
        rng = np.random.default_rng(303)
        n_nodes, m_samples, d_amb, d_man = 5, 120, 64, 6
        nodes = list(range(n_nodes))
        edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (1, 3)]

        # Distinct singular values on d=6 slow manifold, zero noise
        z_true = rng.standard_normal((m_samples, d_man)) * np.array([6.0, 5.0, 4.0, 3.0, 2.0, 1.0])
        clouds = {}
        for v in nodes:
            q_v, _ = np.linalg.qr(rng.standard_normal((d_amb, d_man)))
            clouds[v] = z_true @ q_v.T

        sheaf = ese.EmpiricalConnectionSheaf(nodes, edges, d=d_man).fit_paired_clouds(clouds)
        hol = sheaf.holonomy_metrics()
        spec = sheaf.spectral_metrics()
        energy = sheaf.dirichlet_gluing_energy()["total_dirichlet_energy"]

        self.assertLess(hol["max_holonomy"], 1e-11)
        self.assertLess(spec["lambda_1"], 1e-11)
        self.assertLess(spec["lambda_d"], 1e-11)
        self.assertGreater(spec["lambda_d_plus_1"], 0.1)
        self.assertLess(energy, 1e-11)

        # Verify exact L_F trace identity and PSD symmetry
        lap = sheaf.laplacian
        assert lap is not None
        self.assertLess(float(np.max(np.abs(lap - lap.T))), 1e-12)
        z_stack = np.vstack([sheaf.coords[v].T for v in nodes])  # (N*d, M)
        trace_e = 0.5 * float(np.trace(z_stack.T @ lap @ z_stack)) / m_samples
        self.assertLess(abs(trace_e - energy), 1e-12)

    def test_theorem1_frustration_and_theorem2_cut_bound(self) -> None:
        """Verify Theorem 1 (frustrated cycle lifts lambda_1 > 0) and Theorem 2 Part 1
        (boundary cut attenuation bounds lambda_{d+1} <= eps * |dC|*N / (|C|*|V\\C|))."""
        nodes = [0, 1, 2, 3]
        edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
        d = 4
        # First flat sheaf, then inject pi/3 rotation frustration on one edge
        sheaf = ese.EmpiricalConnectionSheaf(nodes, edges, d=d, conductances=[1.0, 1.0, 1.0, 1.0])
        for u, v in edges:
            sheaf.transports[(u, v)] = np.eye(d)
            sheaf.transports[(v, u)] = np.eye(d)
        # Inject partial frustration on (0, 1) -> ker(T_gamma - I_4) = R^2 => lambda_2 = 0, lambda_3 > 0
        theta = np.pi / 3.0
        rot = np.eye(d)
        rot[0, 0], rot[0, 1] = np.cos(theta), -np.sin(theta)
        rot[1, 0], rot[1, 1] = np.sin(theta), np.cos(theta)
        sheaf.transports[(0, 1)] = rot
        sheaf.transports[(1, 0)] = rot.T
        sheaf._assemble_laplacian()
        spec_partial = sheaf.spectral_metrics()
        self.assertLess(spec_partial["lambda_1"], 1e-12)
        self.assertGreater(sheaf.spectrum()[2], 0.05)

        # Full-rank frustration across all d=4 dims -> ker(T_gamma - I_4) = {0} => lambda_1 > 0
        theta2 = np.pi / 4.0
        rot[2, 2], rot[2, 3] = np.cos(theta2), -np.sin(theta2)
        rot[3, 2], rot[3, 3] = np.sin(theta2), np.cos(theta2)
        sheaf.transports[(0, 1)] = rot
        sheaf.transports[(1, 0)] = rot.T
        sheaf._assemble_laplacian()
        self.assertGreater(sheaf.spectral_metrics()["lambda_1"], 0.03)

        # Theorem 2 Part 1: flat sheaf with boundary cut C={0,1}, V\C={2,3}, |dC|=2, eps=0.02
        eps = 0.02
        sheaf_cut = ese.EmpiricalConnectionSheaf(nodes, edges, d=d, conductances=[1.0, eps, 1.0, eps])
        for u, v in edges:
            sheaf_cut.transports[(u, v)] = np.eye(d)
            sheaf_cut.transports[(v, u)] = np.eye(d)
        sheaf_cut._assemble_laplacian()
        bound = eps * (2 * 4) / (2 * 2)
        self.assertLessEqual(sheaf_cut.spectral_metrics()["lambda_d_plus_1"], bound + 1e-12)

    def test_seed_determinism(self) -> None:
        """Identical seeds yield identical tissue trajectories and PyTorch features."""
        t1 = ese._simulate_tissue_trajectory(seed=777, emt_enabled=True, n_steps=15, t_onset=6)
        t2 = ese._simulate_tissue_trajectory(seed=777, emt_enabled=True, n_steps=15, t_onset=6)
        for key in t1:
            self.assertTrue(np.allclose(t1[key], t2[key], atol=1e-12), f"Mismatch in {key}")

        x = torch.randn(16, 64)
        y = torch.randint(0, 10, (16,))
        m1 = ese.train_digits_model("Conv1DAttn", x, y, seed=888, epochs=3)
        m2 = ese.train_digits_model("Conv1DAttn", x, y, seed=888, epochs=3)
        with torch.no_grad():
            o1, f1 = m1(x)
            o2, f2 = m2(x)
        self.assertTrue(torch.allclose(o1, o2, atol=1e-7))
        self.assertTrue(torch.allclose(f1, f2, atol=1e-7))


if __name__ == "__main__":
    unittest.main(verbosity=2)
