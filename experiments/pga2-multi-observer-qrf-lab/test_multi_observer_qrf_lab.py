#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unittest suite for PGA2 Route 3B Multi-Observer QRF Lab."""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
HOME_NEEDLE = "/" + "Users" + "/"

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import multi_observer_qrf_lab as lab  # noqa: E402
import qrf_linalg as la  # noqa: E402


class MultiObserverQRFLabTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name, sys.stdlib_module_names | {"qrf_linalg", "multi_observer_qrf_lab"})
                if isinstance(node, ast.ImportFrom) and node.module is not None:
                    top = node.module.split(".")[0]
                    self.assertIn(top, sys.stdlib_module_names | {"qrf_linalg", "multi_observer_qrf_lab"})

    def test_jacobi_hermitian_reconstruction_and_unitarity(self) -> None:
        _, sx, sy, sz = lab._pauli_matrices()
        h_test = la.mat_add(
            la.kron(sx, sz),
            la.mat_add(la.mat_scale(0.7, la.kron(sy, sx)), la.mat_scale(0.3, la.kron(sz, sy))),
        )
        evals, vecs = la.jacobi_hermitian(h_test)
        self.assertEqual(len(evals), 4)
        gram = la.mat_mul(la.mat_dag(vecs), vecs)
        self.assertLess(la.frobenius_norm(la.mat_sub(gram, la.mat_eye(4))), 1e-12)
        diag_mat = [[complex(evals[i], 0.0) if i == j else 0.0j for j in range(4)] for i in range(4)]
        recon = la.mat_mul(vecs, la.mat_mul(diag_mat, la.mat_dag(vecs)))
        self.assertLess(la.frobenius_norm(la.mat_sub(recon, h_test)), 1e-12)
        u_exp = la.expm_hermitian(h_test, 0.85)
        self.assertLess(
            la.frobenius_norm(la.mat_sub(la.mat_mul(la.mat_dag(u_exp), u_exp), la.mat_eye(4))),
            1e-12,
        )

    def test_triangle_holonomy_flat_recovery_and_gauss_commutator(self) -> None:
        flat_g0 = lab.evaluate_triangle_holonomy(0.0, 1.3, d_clock=4)
        self.assertLess(flat_g0["defect_op"], 1e-12)
        flat_phi0 = lab.evaluate_triangle_holonomy(1.2, 0.0, d_clock=4)
        self.assertLess(flat_phi0["defect_op"], 1e-12)
        pert = lab.evaluate_triangle_holonomy(0.05, 0.5, d_clock=4)
        self.assertAlmostEqual(pert["defect_op"], pert["analytic_op_exact"], places=12)
        self.assertGreater(pert["defect_op"], 0.024)
        comm0 = lab.measure_gauss_dressing_commutator(0.0, d_clock=4)
        comm1 = lab.measure_gauss_dressing_commutator(0.5, d_clock=4)
        self.assertEqual(comm0["commutator_frob"], 0.0)
        self.assertGreater(comm1["commutator_frob"], 0.5)

    def test_cech_cocycle_and_causal_order_ln2(self) -> None:
        p2 = lab.run_cech_cocycle_gluing_probe()
        self.assertTrue(p2["frustrated_z2_cocycle"]["all_pairs_locally_consistent"])
        self.assertEqual(p2["frustrated_z2_cocycle"]["global_section_count"], 0)
        self.assertEqual(p2["flat_z2_cocycle"]["global_section_count"], 2)
        self.assertLess(p2["flat_loop_trace_dist"], 1e-12)
        self.assertGreater(p2["twisted_loop_trace_dist"], 0.1)

        p3 = lab.run_causal_order_entropy_and_anti_ranking()
        self.assertAlmostEqual(p3["delta_s_branch"], math.log(2.0), places=10)
        self.assertEqual(p3["valid_total_preorders_crossed"], 0)
        self.assertTrue(p3["condorcet_cycle_exists"])

    def test_eps_qrf_corridor_and_frozen_results_match_preregistration(self) -> None:
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(la.NEVER_CERTIFIED_BY_FINITE_LOGS)
        results_path = HERE / "RESULTS.json"
        prereg_path = HERE / "preregistered_predictions.json"
        self.assertTrue(results_path.exists(), "Run multi_observer_qrf_lab.py --write first")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        prereg = json.loads(prereg_path.read_text(encoding="utf-8"))
        self.assertTrue(saved["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(saved["scored_predictions"]), len(prereg["predictions"]))
        live = lab.run_all(write_outputs=False)
        self.assertEqual(saved["preregistered_predictions_sha256"], live["preregistered_predictions_sha256"])
        self.assertEqual(saved["verdicts"], live["verdicts"])
        self.assertEqual(saved["verdicts"]["P_QRF_1"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_QRF_2"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_QRF_3"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_QRF_4"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_QRF_5"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_QRF_6"], "DEFEATED")


if __name__ == "__main__":
    unittest.main()
