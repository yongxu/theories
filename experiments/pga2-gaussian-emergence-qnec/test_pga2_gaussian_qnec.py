#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unittest suite for `PGA2` Route 2B."""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import gaussian_qnec_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


def _mat_mul_complex(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    return [
        [sum(a[i][k] * b[k][j] for k in range(k_len)) for j in range(m)]
        for i in range(n)
    ]


class PGA2GaussianQNECUnitTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)

    def test_tridiag_qr_matches_analytical_obc_spectrum_and_orthogonality(self) -> None:
        n = 24
        j_coup = 1.0
        mu = -0.35
        evals, vecs = lab.build_chain_modes(n, kind="gapless_1d", j_coup=j_coup, mu=mu)
        expected = sorted(-2.0 * j_coup * math.cos(math.pi * (k + 1) / (n + 1)) - mu for k in range(n))
        for got, exp in zip(evals, expected):
            self.assertAlmostEqual(got, exp, places=11)

        # Verify Z^T Z = I and H Z = Z diag(evals) on gapped_1d
        m_mass = 0.8
        evals_g, vecs_g = lab.build_chain_modes(n, kind="gapped_1d", j_coup=j_coup, staggered_mass=m_mass)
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

    def test_jacobi_hermitian_degeneracy_and_gaussian_rel_ent_vs_fock(self) -> None:
        # 2-mode Gaussian state checked against explicit 4x4 many-body Fock density matrix
        # Mode 0: occ lam0, Mode 1: occ lam1 in rotated basis U(theta)
        theta = 0.43
        phi = 0.71
        c = math.cos(theta)
        s = math.sin(theta)
        e_ip = complex(math.cos(phi), math.sin(phi))
        u_mat = [
            [complex(c, 0.0), -s * e_ip.conjugate()],
            [s * e_ip, complex(c, 0.0)],
        ]
        lam_r = [0.82, 0.19]
        lam_s = [0.65, 0.30]

        def build_corr(u: list[list[complex]], lams: list[float]) -> list[list[complex]]:
            out = [[0.0j, 0.0j], [0.0j, 0.0j]]
            for i in range(2):
                for j in range(2):
                    out[i][j] = sum(lams[k] * u[i][k] * u[j][k].conjugate() for k in range(2))
            return out

        c_rho = build_corr(u_mat, lam_r)
        # Rotate sigma basis slightly so [C_rho, C_sigma] != 0
        c2, s2 = math.cos(0.9), math.sin(0.9)
        v_mat = [[complex(c2, 0.0), complex(-s2, 0.0)], [complex(s2, 0.0), complex(c2, 0.0)]]
        c_sig = build_corr(v_mat, lam_s)

        sig_evals, sig_vecs = lab.jacobi_hermitian(c_sig)
        s_rel_gauss = lab.gaussian_umegaki_rel_ent(c_rho, sig_evals, sig_vecs)
        self.assertAlmostEqual(
            lab.gaussian_umegaki_rel_ent(c_sig, sig_evals, sig_vecs), 0.0, places=10
        )

        # Construct full 4x4 Fock-space density matrices rho = U_F diag((1-l0)(1-l1), ...) U_F^dag
        # Note: C_ij = <c_i^dag c_j> = (U diag(lam) U^dag)_ji = (U* diag(lam) U^T)_ij
        # Equivalently, single-particle creation transform d_k^dag = sum_i u_bar_{ik} c_i^dag where u_bar = U*
        def fock_rho(u: list[list[complex]], lams: list[float]) -> list[list[complex]]:
            # Basis |00>, |10>, |01>, |11> (site 0, site 1)
            # d_k^dag = sum_i u[i][k].conjugate() c_i^dag gives <c_i^dag c_j> = sum_k lams[k] u[i][k] u[j][k]*
            u_f = [[0.0j] * 4 for _ in range(4)]
            u_f[0][0] = 1.0 + 0.0j
            # |10>_d = d0^dag |0> = u[0][0]* |10> + u[1][0]* |01>
            u_f[1][1] = u[0][0].conjugate()
            u_f[2][1] = u[1][0].conjugate()
            # |01>_d = d1^dag |0> = u[0][1]* |10> + u[1][1]* |01>
            u_f[1][2] = u[0][1].conjugate()
            u_f[2][2] = u[1][1].conjugate()
            # |11>_d = d0^dag d1^dag |0> = (u[0][0]* u[1][1]* - u[1][0]* u[0][1]*) |11>
            u_f[3][3] = u[0][0].conjugate() * u[1][1].conjugate() - u[1][0].conjugate() * u[0][1].conjugate()
            weights = [
                (1.0 - lams[0]) * (1.0 - lams[1]),
                lams[0] * (1.0 - lams[1]),
                (1.0 - lams[0]) * lams[1],
                lams[0] * lams[1],
            ]
            rho = [[0.0j] * 4 for _ in range(4)]
            for r in range(4):
                for col in range(4):
                    rho[r][col] = sum(weights[m] * u_f[r][m] * u_f[col][m].conjugate() for m in range(4))
            return rho

        rho_f = fock_rho(u_mat, lam_r)
        sig_f = fock_rho(v_mat, lam_s)
        ev_r, vec_r = lab.jacobi_hermitian(rho_f)
        ev_s, vec_s = lab.jacobi_hermitian(sig_f)
        tr_r_log_r = sum(lr * math.log(lr) for lr in ev_r if lr > 1e-13)
        tr_r_log_s = 0.0
        for a in range(4):
            if ev_r[a] <= 1e-13:
                continue
            for b in range(4):
                ov = sum(vec_r[r][a].conjugate() * vec_s[r][b] for r in range(4))
                tr_r_log_s += ev_r[a] * (ov.real * ov.real + ov.imag * ov.imag) * math.log(ev_s[b])
        s_rel_fock = tr_r_log_r - tr_r_log_s
        self.assertAlmostEqual(s_rel_gauss, s_rel_fock, places=9)

    def test_rank2_quench_matches_full_matrix_propagation(self) -> None:
        n = 16
        sub_size = 4
        beta = 6.0
        t = 1.75
        evals, vecs = lab.build_chain_modes(n, kind="gapless_1d", j_coup=1.0, mu=-0.35)
        c_eq = lab.correlation_matrix_from_modes(evals, vecs, beta_thermal=beta)

        x_left = n // 2 - sub_size // 2
        sub_sites = [x_left + idx for idx in range(sub_size)]
        x0 = x_left

        # Full N x N propagation: C(0) = V C_eq V^dag, C(t) = U(t)* C(0) U(t)^T
        c0 = [[complex(c_eq[r][c], 0.0) for c in range(n)] for r in range(n)]
        for i in range(n):
            if i != x0:
                c0[x0][i] = -c0[x0][i]
                c0[i][x0] = -c0[i][x0]

        u_star = [[0.0j] * n for _ in range(n)]
        for k in range(n):
            ph = complex(math.cos(evals[k] * t), math.sin(evals[k] * t))
            for r in range(n):
                vr = vecs[r][k]
                for c in range(n):
                    u_star[r][c] += ph * vr * vecs[c][k]
        u_t = [[u_star[c][r].conjugate() for c in range(n)] for r in range(n)]
        c_full_t = _mat_mul_complex(_mat_mul_complex(u_star, c0), u_t)
        c_sub_full = [[c_full_t[r][c] for c in sub_sites] for r in sub_sites]

        # Compare with rank-2 fast evolution from run_localized_quench_qnec
        c_eq_sub = [[complex(c_eq[r][c], 0.0) for c in sub_sites] for r in sub_sites]
        c_sig_ev, c_sig_vec = lab.jacobi_hermitian(c_eq_sub)
        s_rel_full = lab.gaussian_umegaki_rel_ent(c_sub_full, c_sig_ev, c_sig_vec)

        res = lab.run_localized_quench_qnec(
            n_sites=n, sub_size=sub_size, beta_thermal=beta, dt=1.75, t_max=1.75, dx_list=(1,)
        )
        self.assertAlmostEqual(res["s_rel_series"][1], s_rel_full, places=10)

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
            self.assertEqual(results["supported_count"], 0)
            self.assertEqual(results["defeated_count"], 4)
            for n_str, row in results["metric_triangle_inequality"].items():
                for kind in ("gapped_1d", "gapless_1d", "nonlocal_scrambled"):
                    self.assertEqual(row[kind]["geo_triangle_violation_rate"], 0.0, n_str)
                    self.assertEqual(row[kind]["cmi_triangle_violation_rate"], 0.0, n_str)
                self.assertLess(abs(row["nonlocal_scrambled"]["corr_geo_vs_1d"]), 0.05, n_str)
            self.assertGreater(
                results["mesoscopic_qnec"]["256"]["4"]["full_window_by_dx"]["16"]["min_d2"], 0.0
            )
            self.assertLess(
                results["mesoscopic_qnec"]["32"]["4"]["full_window_by_dx"]["16"]["min_d2"], 0.0
            )


if __name__ == "__main__":
    unittest.main()
