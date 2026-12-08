#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unittest suite for SW2 Track 4 Calibration Lab."""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
HOME_NEEDLE = "/" + "Users" + "/"

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lowdim_qg_calibration_lab as lab  # noqa: E402


class LowDimQGCalibrationLabTests(unittest.TestCase):
    def test_python_hygiene_stdlib_only_no_bare_asserts_or_home_paths(self) -> None:
        allowed = sys.stdlib_module_names | {"lowdim_qg_calibration_lab"}
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name, allowed, py_path.name)
                if isinstance(node, ast.ImportFrom) and node.module is not None:
                    top = node.module.split(".")[0]
                    self.assertIn(top, allowed, py_path.name)

    def test_jacobi_hermitian_and_pure_state_schmidt_symmetry(self) -> None:
        rng = random.Random(77)
        h_mat = lab.sample_gue_matrix(8, rng)
        evals, vecs = lab.jacobi_hermitian(h_mat)
        self.assertEqual(len(evals), 8)
        gram = lab.mat_mul(lab.mat_dag(vecs), vecs)
        self.assertLess(lab.frobenius_norm(lab.mat_sub(gram, lab.mat_eye(8))), 1e-12)
        diag_v = [[vecs[r][c] * evals[c] for c in range(8)] for r in range(8)]
        recon = lab.mat_mul(diag_v, lab.mat_dag(vecs))
        self.assertLess(lab.frobenius_norm(lab.mat_sub(recon, h_mat)), 1e-12)

        # Pure-state Schmidt symmetry for D = 16 (d_A = 4, d_B = 4)
        psi = lab.vec_normalize([complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(16)])
        s_a = lab.von_neumann_entropy_matrix(lab.partial_trace_pure_state(psi, 4, 4))
        s_b = lab.von_neumann_entropy_matrix(lab.partial_trace_complement(psi, 4, 4))
        self.assertAlmostEqual(s_a, s_b, places=12)

    def test_cs_holonomy_sl2r_expm_and_gott_threshold(self) -> None:
        # Cross-check exp_sl2r against 30-term Taylor series for elliptic and hyperbolic elements
        for coords in ((0.69, 0.0, 0.0), (0.0, 1.15, 0.0), (0.3, 0.7, -0.4)):
            x_mat = lab.sl2r_matrix_from_coords(*coords)
            exp_exact = lab.exp_sl2r(*coords)
            term = lab.mat_eye(2)
            taylor = lab.mat_eye(2)
            for k in range(1, 32):
                term = lab.mat_scale(1.0 / k, lab.mat_mul(term, x_mat))
                taylor = lab.mat_add(taylor, term)
            self.assertLess(lab.frobenius_norm(lab.mat_sub(exp_exact, taylor)), 1e-12)

        u_spin = lab.su2_conical_spinor_holonomy(0.25, (1.0, 2.0, -1.0))
        self.assertAlmostEqual(lab.trace_mat(u_spin).real, 2.0 * math.cos(0.75 * math.pi), places=13)
        u_btz = lab.btz_hyperbolic_holonomy(0.5)
        self.assertAlmostEqual(lab.trace_mat(u_btz).real, 2.0 * math.cosh(math.pi), places=13)

        # Gott threshold: rapidities 0 -> elliptic additive; 2.5 -> hyperbolic |Tr| > 2
        u1_0 = lab.sl2r_boosted_particle_holonomy(0.22, 0.0)
        u2_0 = lab.sl2r_boosted_particle_holonomy(0.22, 0.0)
        self.assertAlmostEqual(0.5 * lab.trace_mat(lab.mat_mul(u1_0, u2_0)).real, math.cos(0.44 * math.pi), places=12)
        u1_hi = lab.sl2r_boosted_particle_holonomy(0.22, 1.25)
        u2_hi = lab.sl2r_boosted_particle_holonomy(0.22, -1.25)
        self.assertLess(0.5 * lab.trace_mat(lab.mat_mul(u1_hi, u2_hi)).real, -1.0)

    def test_xxz_lanczos_matches_full_jacobi_and_continuity_equation(self) -> None:
        # L=6 (dim=20): verify Lanczos ground state matches full Jacobi diagonalization
        for delta in (0.0, 0.5, 1.0, 2.0):
            model = lab.XXZSectorModel(length=6, delta=delta, j_coup=1.0)
            e0_lan, psi0_lan, res = model.ground_state(seed=20261208)
            self.assertLess(res, 1e-11)

            h_dense = lab.mat_zero(model.dim, model.dim)
            for col in range(model.dim):
                e_col = [1.0 + 0.0j if r == col else 0.0j for r in range(model.dim)]
                h_col = model.apply_h(e_col)
                for row in range(model.dim):
                    h_dense[row][col] = h_col[row]
            evals_full, _ = lab.jacobi_hermitian(h_dense)
            self.assertAlmostEqual(e0_lan, evals_full[0], places=11)

        # L=8 (dim=70): verify continuity equation d/dt <h_x> = -(<j_E(x)> - <j_E(x-1)>)
        m8 = lab.XXZSectorModel(length=8, delta=0.5, j_coup=1.0)
        _, psi0_8, _ = m8.ground_state(seed=20261208)
        psi_wp = lab.build_chiral_wavepacket_xxz(m8, psi0_8, x0=4, theta=0.35, sigma=1.2)
        dt = 1e-5
        psi_p = m8.time_evolve(psi_wp, dt)
        psi_m = m8.time_evolve(psi_wp, -dt)
        je_site = [lab.vec_dot(psi_wp, m8.apply_site_energy_current(y, psi_wp)).real for y in range(8)]
        self.assertGreater(sum(je_site), 0.01)
        for x in range(8):
            dh_dt = (
                lab.vec_dot(psi_p, m8.apply_bond_h(x, psi_p)).real
                - lab.vec_dot(psi_m, m8.apply_bond_h(x, psi_m)).real
            ) / (2.0 * dt)
            neg_div = -(je_site[x] - je_site[(x - 1) % 8])
            self.assertAlmostEqual(dh_dt, neg_div, places=9)

    def test_frozen_preregistration_and_saved_results_consistency(self) -> None:
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)

        prereg_path = HERE / "preregistered_predictions.json"
        results_path = HERE / "RESULTS.json"
        self.assertTrue(prereg_path.exists())
        self.assertTrue(results_path.exists(), "Run lowdim_qg_calibration_lab.py --write first")

        prereg = json.loads(prereg_path.read_text(encoding="utf-8"))
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertTrue(prereg["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertTrue(saved["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(saved["scored_predictions"]), len(prereg["predictions"]))

        live = lab.run_all(write_outputs=False)
        self.assertEqual(saved["preregistered_predictions_sha256"], live["preregistered_predictions_sha256"])
        self.assertEqual(saved["verdicts"], live["verdicts"])
        self.assertEqual(saved["supported_count"], 4)
        self.assertEqual(saved["defeated_count"], 3)
        self.assertEqual(saved["verdicts"]["P_LD_1"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_LD_2"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_LD_3"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_LD_4"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_LD_5"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_LD_6"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_LD_7"], "DEFEATED")


if __name__ == "__main__":
    unittest.main()
