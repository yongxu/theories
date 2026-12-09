#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unittest suite for SW3 Track A Numerical Lab."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True
HOME_NEEDLE = "/" + "Users" + "/"

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sw3_raychaudhuri_bms_lab as lab  # noqa: E402


class SW3RaychaudhuriBMSLabTests(unittest.TestCase):
    def test_python_hygiene_stdlib_only_no_bare_asserts_or_home_paths(self) -> None:
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(
                            alias.name,
                            sys.stdlib_module_names | {"sw3_raychaudhuri_bms_lab"},
                        )
                if isinstance(node, ast.ImportFrom) and node.module is not None:
                    top = node.module.split(".")[0]
                    self.assertIn(
                        top,
                        sys.stdlib_module_names | {"sw3_raychaudhuri_bms_lab"},
                    )

    def test_jacobi_hermitian_expm_and_thomas_solver(self) -> None:
        _, sx, sy, sz = lab.pauli_matrices()
        h = lab.mat_add(
            lab.kron(sx, sz),
            lab.mat_add(lab.mat_scale(0.6, lab.kron(sy, sx)), lab.mat_scale(0.25, lab.kron(sz, sy))),
        )
        evals, vecs = lab.jacobi_hermitian(h)
        self.assertEqual(len(evals), 4)
        gram = lab.mat_mul(lab.mat_dag(vecs), vecs)
        self.assertLess(lab.frobenius_norm(lab.mat_sub(gram, lab.mat_eye(4))), 1e-12)
        u_exp = lab.expm_hermitian(h, 0.75)
        self.assertLess(
            lab.frobenius_norm(lab.mat_sub(lab.mat_mul(lab.mat_dag(u_exp), u_exp), lab.mat_eye(4))),
            1e-12,
        )

        # Verify O(N) Thomas tridiagonal solver against direct forward product
        n = 6
        lower = [complex(-0.2, 0.1) for _ in range(n - 1)]
        upper = [complex(-0.2, -0.1) for _ in range(n - 1)]
        diag = [complex(2.5, 0.3 * k) for k in range(n)]
        rhs = [complex(1.0 + 0.2 * k, -0.15 * k) for k in range(n)]
        sol = lab.thomas_solve(lower, diag, upper, rhs)
        for k in range(n):
            lhs = diag[k] * sol[k]
            if k > 0:
                lhs += lower[k - 1] * sol[k - 1]
            if k < n - 1:
                lhs += upper[k] * sol[k + 1]
            self.assertLess(abs(lhs - rhs[k]), 1e-13)

    def test_exp1_coherent_raychaudhuri_bounce_solves_p_dyn_5(self) -> None:
        e1 = lab.run_exp1_raychaudhuri_bounce()
        self.assertLess(e1["max_norm_err"], 1e-12)
        self.assertGreaterEqual(e1["min_robertson_margin"], -1e-12)
        self.assertTrue(e1["all_above_a_min"])
        self.assertTrue(e1["monotone_decreasing_floor"])
        self.assertLess(e1["coh_001_over_010"], 0.25)
        self.assertLess(e1["coh_0005_over_010"], 0.10)
        self.assertLessEqual(e1["pre_bounce_err_001"], 0.15)
        self.assertLessEqual(e1["pre_bounce_err_0005"], 0.15)
        self.assertGreaterEqual(e1["min_rel_fluct_max"], 0.25)
        # Honest defeat controls
        self.assertGreater(e1["full_window_rel_err_001"], 0.20)
        self.assertGreater(e1["full_window_rel_err_0005"], 0.20)
        self.assertTrue(e1["fixed_all_above_a_min"])
        self.assertGreaterEqual(e1["fixed_001_over_010"], 0.25)

    def test_exp2_4d_bms_corner_algebra_and_spin2_shear(self) -> None:
        e2 = lab.run_exp2_4d_bms_and_shear()
        self.assertEqual(e2["n_modes"], 16)
        self.assertLessEqual(e2["so3_closure_err"], 1e-12)
        self.assertLessEqual(e2["supertrans_comm_err"], 1e-12)
        self.assertLessEqual(e2["l0_comm_err"], 1e-12)
        self.assertGreater(e2["min_l_nonabelian_comm"], 0.5)
        self.assertLessEqual(e2["balanced_flux_norm"], 1e-12)
        self.assertLessEqual(e2["trivial_lorentz_holonomy"], 1e-12)
        self.assertLessEqual(e2["l0_only_holonomy"], 1e-12)
        self.assertGreater(e2["bms_triangle_holonomy"], 0.1)
        self.assertGreater(e2["bms_translational_defect"], 0.05)
        self.assertGreater(e2["flat_lorentz_semidirect_holonomy"], 0.05)

        act = e2["active_shear_ref"]
        stat = e2["stationary_shear"]
        self.assertLessEqual(abs(stat["delta_mb"]), 1e-12)
        self.assertLessEqual(act["balance_err"], 1e-6)
        self.assertLess(act["delta_mb"], -1e-3)
        self.assertLessEqual(act["max_step_dmb"], 1e-12)
        self.assertGreater(e2["frozen_balance_mismatch"], 1e-3)
        self.assertGreaterEqual(e2["weak_shear_slope"], 1.90)
        self.assertLessEqual(e2["weak_shear_slope"], 2.10)
        # Honest strong-shear saturation defeat with Bondi positivity preserved
        self.assertGreater(e2["min_strong_mb_final"], 0.0)
        self.assertLess(e2["min_strong_shear_quad_ratio"], 0.75)

    def test_exp3_self_consistent_causal_superposition(self) -> None:
        e3 = lab.run_exp3_causal_superposition()
        self.assertLess(e3["max_unitarity_err"], 1e-12)
        self.assertGreater(e3["noncomm_ab_norm"], 0.5)
        self.assertLessEqual(e3["comm_ab_norm"], 1e-12)
        self.assertLessEqual(e3["p_minus_g0"], 0.5 + 1e-12)
        self.assertLessEqual(e3["order_entropy_g0"], 1e-12)
        self.assertLessEqual(e3["p_minus_commuting"], 0.5 + 1e-12)
        self.assertGreater(e3["p_minus_coupled_g1"], 0.70)
        self.assertGreater(e3["order_entropy_g1"], 0.10)
        self.assertLessEqual(e3["p_minus_dephased"], 0.5 + 1e-12)
        # Honest Rabi oscillation monotonicity defeat
        self.assertFalse(e3["strictly_monotone_p_minus_in_g"])

    def test_frozen_results_match_preregistration_determinism_and_verdicts(self) -> None:
        prereg_path = HERE / "preregistered_predictions.json"
        results_path = HERE / "RESULTS.json"
        results_md_path = HERE / "RESULTS.md"
        self.assertTrue(results_path.exists(), "Run sw3_raychaudhuri_bms_lab.py --write first")
        self.assertTrue(results_md_path.exists(), "Run sw3_raychaudhuri_bms_lab.py --write first")

        prereg_bytes = prereg_path.read_bytes()
        expected_sha = hashlib.sha256(prereg_bytes).hexdigest()
        prereg = json.loads(prereg_bytes.decode("utf-8"))
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        md_text = results_md_path.read_text(encoding="utf-8")

        self.assertTrue(saved["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(saved["preregistered_predictions_sha256"], expected_sha)
        self.assertIn(expected_sha, md_text)
        self.assertEqual(len(saved["scored_predictions"]), len(prereg["predictions"]))

        # Verify verbatim preservation of all claims, criteria, and defeaters
        for pred, scored in zip(prereg["predictions"], saved["scored_predictions"]):
            self.assertEqual(pred["id"], scored["id"])
            self.assertEqual(pred["claim"], scored["claim"])
            self.assertEqual(pred["success_criterion"], scored["success_criterion"])
            self.assertEqual(pred["defeater"], scored["defeater"])
            self.assertIn(pred["id"], md_text)

        # Verify exact determinism against a fresh live run
        live = lab.run_all(write_outputs=False)
        self.assertEqual(saved, live)

        self.assertEqual(saved["verdicts"]["P_SW3_1"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_SW3_2"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_SW3_3"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_SW3_4"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_SW3_5"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_SW3_6"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_SW3_7"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_SW3_8"], "DEFEATED")
        self.assertEqual(saved["supported_count"], 4)
        self.assertEqual(saved["defeated_count"], 4)


if __name__ == "__main__":
    unittest.main()
