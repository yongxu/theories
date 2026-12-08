#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unittest suite for `PGA3` Route 2B."""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import null_sheet_qnec_sparse_metric_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


def _jacobi_real_sym_ref(mat: list[list[float]], max_sweeps: int = 40, tol: float = 1e-13) -> list[float]:
    """Independent cyclic Jacobi reference eigensolver for unit-testing Householder+QL."""
    n = len(mat)
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        off_max = max(
            (abs(a[i][j]) for i in range(n) for j in range(i + 1, n)),
            default=0.0,
        )
        if off_max < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) <= tol:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                theta = (
                    (0.25 * math.pi if apq >= 0.0 else -0.25 * math.pi)
                    if abs(app - aqq) < 1e-15
                    else 0.5 * math.atan2(2.0 * apq, aqq - app)
                )
                c = math.cos(theta)
                s = math.sin(theta)
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
                a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
                a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
                a[p][q] = a[q][p] = 0.0
    return sorted(a[i][i] for i in range(n))


class PGA3NullSheetQNECUnitTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)

    def test_tridiag_ql_analytical_spectrum_and_gapped_eigensystem(self) -> None:
        n = 24
        j_coup = 1.0
        mu = -0.35
        evals, _ = lab.build_obc_chain_modes(n, kind="gapless_1d", j_coup=j_coup, mu=mu)
        expected = sorted(-2.0 * j_coup * math.cos(math.pi * (k + 1) / (n + 1)) - mu for k in range(n))
        for got, exp in zip(evals, expected):
            self.assertAlmostEqual(got, exp, places=11)

        m_mass = 0.8
        evals_g, vecs_g = lab.build_obc_chain_modes(n, kind="gapped_1d", j_coup=j_coup, staggered_mass=m_mass)
        for c1 in range(n):
            for c2 in range(n):
                dot = sum(vecs_g[r][c1] * vecs_g[r][c2] for r in range(n))
                self.assertAlmostEqual(dot, 1.0 if c1 == c2 else 0.0, places=10)
        for col in range(n):
            lam = evals_g[col]
            for r in range(n):
                hv = (m_mass if r % 2 == 0 else -m_mass) * vecs_g[r][col]
                if r > 0:
                    hv -= j_coup * vecs_g[r - 1][col]
                if r + 1 < n:
                    hv -= j_coup * vecs_g[r + 1][col]
                self.assertAlmostEqual(hv, lam * vecs_g[r][col], places=10)

    def test_householder_hermitian_matches_real_embedded_jacobi_and_slater_purity(self) -> None:
        rng = random.Random(12345)
        m = 10
        mat = [[0.0j] * m for _ in range(m)]
        for i in range(m):
            mat[i][i] = complex(rng.uniform(-2.0, 2.0), 0.0)
            for j in range(i + 1, m):
                z = complex(rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0))
                mat[i][j] = z
                mat[j][i] = z.conjugate()

        evals_hh = lab.hermitian_eigenvalues_householder(mat)
        a2 = [[0.0] * (2 * m) for _ in range(2 * m)]
        for i in range(m):
            for j in range(m):
                re = mat[i][j].real
                im = mat[i][j].imag
                a2[i][j] = a2[i + m][j + m] = re
                a2[i][j + m] = -im
                a2[i + m][j] = im
        evals_jac2 = _jacobi_real_sym_ref(a2)
        evals_ref = [0.5 * (evals_jac2[2 * k] + evals_jac2[2 * k + 1]) for k in range(m)]
        for got, exp in zip(evals_hh, evals_ref):
            self.assertAlmostEqual(got, exp, places=10)

        # Verify chiral wavepacket state on N=32 ring is an exact pure Slater determinant (S(full) == 0)
        ring = lab.build_pbc_ring_data(32, j_coup=1.0, mu=-0.35)
        w_k = lab.build_chiral_wavepacket_kspace(ring, x0=8, k0_over_pi=0.58, sigma=1.5, right_moving=True)
        w0 = lab.wavepacket_realspace_at_t(ring, w_k, t=0.0)
        c_full = lab.state_corr_from_wavepacket(ring["c_eq"], w0)
        evals_full = lab.hermitian_eigenvalues_householder(c_full)
        self.assertAlmostEqual(sum(lab.binary_entropy(l) for l in evals_full), 0.0, places=9)
        self.assertAlmostEqual(sum(evals_full), sum(ring["c_eq"][i][i].real for i in range(32)) + 1.0, places=9)

    def test_discrete_fejer_second_difference_identity(self) -> None:
        n = 40
        rng = random.Random(77)
        f = [rng.uniform(-3.0, 3.0) for _ in range(n)]
        d2_h1 = [f[(x + 1) % n] - 2.0 * f[x] + f[(x - 1) % n] for x in range(n)]
        for h in (1, 2, 4, 8):
            h2 = h * h
            for x in range(n):
                lhs = (f[(x + h) % n] - 2.0 * f[x] + f[(x - h) % n]) / h2
                rhs = lab.fejer_smear_periodic(d2_h1, x, h)
                self.assertAlmostEqual(lhs, rhs, places=12)

    def test_lattice_energy_continuity_and_chirality_sign(self) -> None:
        n = 32
        ring = lab.build_pbc_ring_data(n, j_coup=1.0, mu=-0.35)
        w_r = lab.build_chiral_wavepacket_kspace(ring, x0=8, k0_over_pi=0.58, sigma=2.0, right_moving=True)
        w_l = lab.build_chiral_wavepacket_kspace(ring, x0=8, k0_over_pi=0.58, sigma=2.0, right_moving=False)

        dt = 1e-4
        c_p = lab.state_corr_from_wavepacket(ring["c_eq"], lab.wavepacket_realspace_at_t(ring, w_r, t=+dt))
        c_m = lab.state_corr_from_wavepacket(ring["c_eq"], lab.wavepacket_realspace_at_t(ring, w_r, t=-dt))
        c_0 = lab.state_corr_from_wavepacket(ring["c_eq"], lab.wavepacket_realspace_at_t(ring, w_r, t=0.0))

        e_p, _, _, _ = lab.bond_aligned_stress_tensor(c_p, ring)
        e_m, _, _, _ = lab.bond_aligned_stress_tensor(c_m, ring)
        e_0, _, tpp_r, tmm_r = lab.bond_aligned_stress_tensor(c_0, ring)
        je_site = lab.site_energy_current(c_0, ring)

        # Exact lattice continuity: dE_{x-1/2}/dt == -(j_site[x] - j_site[x-1])
        for x in range(n):
            de_dt = (e_p[x] - e_m[x]) / (2.0 * dt)
            div_je = -(je_site[x] - je_site[(x - 1) % n])
            self.assertAlmostEqual(de_dt, div_je, places=8)

        self.assertGreater(sum(e_0), 0.0)
        self.assertGreater(sum(tpp_r), 0.1 * sum(e_0))
        self.assertLess(abs(sum(tmm_r)), 0.15 * sum(tpp_r))

        c_l = lab.state_corr_from_wavepacket(ring["c_eq"], lab.wavepacket_realspace_at_t(ring, w_l, t=0.0))
        _, _, tpp_l, tmm_l = lab.bond_aligned_stress_tensor(c_l, ring)
        self.assertGreater(sum(tmm_l), 0.1 * sum(e_0))
        self.assertLess(abs(sum(tpp_l)), 0.15 * sum(tmm_l))

    def test_sparse_dijkstra_matches_floyd_warshall(self) -> None:
        n = 32
        evals, vecs = lab.build_obc_chain_modes(n, kind="gapped_1d")
        cmat = lab.correlation_matrix_from_real_modes(evals, vecs)
        mi = lab.pairwise_mutual_information(cmat)
        i_cut = 1e-6

        adj: list[list[tuple[int, float]]] = [[] for _ in range(n)]
        weights = [[0.0 if i == j else lab.INF_DIST for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if mi[i][j] > i_cut:
                    w = -math.log(min(1.0, mi[i][j] / lab.TWO_LN2))
                    adj[i].append((j, w))
                    adj[j].append((i, w))
                    weights[i][j] = weights[j][i] = w

        d_dij = lab.all_pairs_dijkstra(adj)
        d_fw = lab.floyd_warshall(weights)
        for i in range(n):
            for j in range(n):
                self.assertAlmostEqual(d_dij[i][j], d_fw[i][j], places=10)
        viol, disc = lab.triangle_violation_rate(d_dij)
        self.assertEqual(disc, 0)
        self.assertEqual(viol, 0.0)

    def test_preregistration_and_results_integrity(self) -> None:
        prereg_path = HERE / "preregistered_predictions.json"
        results_path = HERE / "RESULTS.json"
        self.assertTrue(prereg_path.exists())
        if results_path.exists():
            prereg_sha = hashlib.sha256(prereg_path.read_bytes()).hexdigest()
            prereg = json.loads(prereg_path.read_text(encoding="utf-8"))
            results = json.loads(results_path.read_text(encoding="utf-8"))
            self.assertEqual(results["preregistered_sha256"], prereg_sha)
            self.assertTrue(results["NEVER_CERTIFIED_BY_FINITE_LOGS"])
            self.assertEqual(len(results["scored_predictions"]), len(prereg["predictions"]))
            self.assertEqual(
                results["supported_count"] + results["defeated_count"],
                len(prereg["predictions"]),
            )
            self.assertEqual(results["supported_count"], 3)
            self.assertEqual(results["defeated_count"], 2)
            for n_str, kinds in results["sparse_metric_geometry"].items():
                for kind in ("gapped_1d", "gapless_1d", "nonlocal_scrambled"):
                    p = kinds[kind]["primary"]
                    self.assertEqual(p["disconnected_pairs"], 0, n_str)
                    self.assertEqual(p["triangle_violation_rate"], 0.0, n_str)
                self.assertGreater(kinds["gapped_1d"]["primary"]["corr_1d"], 0.99, n_str)
                self.assertGreater(
                    kinds["gapless_1d"]["primary"]["corr_log1d"],
                    kinds["gapless_1d"]["primary"]["corr_1d"],
                    n_str,
                )
                self.assertLess(abs(kinds["nonlocal_scrambled"]["primary"]["corr_1d"]), 0.05, n_str)
            for mu_key in ("mu_0.0", "mu_-0.35"):
                q256 = results["null_sheet_qnec"][mu_key]["256"]["by_h"]
                self.assertGreater(q256["1"]["fejer_smeared"]["max_residual"], 1e-4)
                self.assertEqual(q256["4"]["fejer_smeared"]["viol_count"], 0)
                self.assertEqual(q256["8"]["fejer_smeared"]["viol_count"], 0)


if __name__ == "__main__":
    unittest.main()
