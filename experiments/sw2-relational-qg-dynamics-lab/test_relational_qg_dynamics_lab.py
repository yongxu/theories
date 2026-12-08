#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unittest suite for SW2 Track 3 Relational QG Dynamics Lab."""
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

import relational_qg_dynamics_lab as lab  # noqa: E402


class RelationalQGDynamicsLabTests(unittest.TestCase):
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
                            sys.stdlib_module_names | {"relational_qg_dynamics_lab"},
                        )
                if isinstance(node, ast.ImportFrom) and node.module is not None:
                    top = node.module.split(".")[0]
                    self.assertIn(
                        top,
                        sys.stdlib_module_names | {"relational_qg_dynamics_lab"},
                    )

    def test_jacobi_hermitian_and_expm_unitarity(self) -> None:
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

    def test_exp1_coupled_su2_qrf_backreaction(self) -> None:
        e1 = lab.run_exp1_su2_qrf_backreaction()
        self.assertGreater(e1["tri_pulse_holonomy"], 1e-4)
        self.assertGreater(e1["tet_pulse_holonomy"], 1e-4)
        self.assertLessEqual(e1["flat_eq_holonomy"], 1e-12)
        self.assertLessEqual(e1["g0_holonomy"], 1e-12)
        self.assertGreater(e1["transport_deflection_tr"], 1e-3)
        self.assertLessEqual(e1["triangle_relaxation"]["max_step_delta_F"], 1e-12)
        self.assertLessEqual(e1["tetrahedron_relaxation"]["max_step_delta_F"], 1e-12)
        self.assertGreater(e1["triangle_relaxation"]["balance_ratio_frozen_over_coupled"], 5.0)
        self.assertGreater(e1["tetrahedron_relaxation"]["balance_ratio_frozen_over_coupled"], 5.0)
        self.assertLess(e1["min_normalized_response_ratio"], 0.90)

    def test_exp2_uv_bounce_and_classical_limit(self) -> None:
        e2 = lab.run_exp2_uv_bounce()
        mb = e2["main_bounce"]
        self.assertLessEqual(mb["A_cont_min"], 1e-6)
        self.assertGreaterEqual(mb["q_area_min"], mb["A_min"])
        self.assertLess(mb["unitarity_err"], 1e-12)
        self.assertGreaterEqual(mb["min_uncertainty_margin"], -1e-12)
        self.assertGreaterEqual(mb["rel_fluct_max"], 0.25)
        self.assertGreaterEqual(mb["rel_fluct_max"], 2.0 * mb["rel_fluct_init"])
        self.assertGreater(mb["max_rel_trajectory_err"], 0.20)
        self.assertTrue(e2["monotone_decreasing_floor"])
        self.assertGreaterEqual(e2["floor_001"], 0.25 * e2["floor_010"])

    def test_exp3_quantum_switch_and_3mass_bmv(self) -> None:
        e3 = lab.run_exp3_switch_and_bmv()
        self.assertLess(e3["switch_unitarity_err"], 1e-12)
        self.assertGreater(e3["max_switch_p_minus"], 0.75)
        self.assertLessEqual(e3["commuting_p_minus"], 0.5 + 1e-12)
        self.assertLessEqual(e3["decohered_p_minus"], 0.5 + 1e-12)
        self.assertLessEqual(e3["abelian_bch_max"], 1e-12)
        self.assertGreaterEqual(e3["weak_bch_slope"], 1.90)
        self.assertLessEqual(e3["weak_bch_slope"], 2.10)
        self.assertGreater(e3["bmv_3mass_trace_dist_008"], 1e-4)
        self.assertLess(e3["min_strong_bch_quad_ratio"], 0.75)

    def test_frozen_results_match_preregistration_and_verdicts(self) -> None:
        prereg_path = HERE / "preregistered_predictions.json"
        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.exists(), "Run relational_qg_dynamics_lab.py --write first")
        prereg_bytes = prereg_path.read_bytes()
        expected_sha = hashlib.sha256(prereg_bytes).hexdigest()
        prereg = json.loads(prereg_bytes.decode("utf-8"))
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertTrue(saved["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(saved["preregistered_predictions_sha256"], expected_sha)
        self.assertEqual(len(saved["scored_predictions"]), len(prereg["predictions"]))
        live = lab.run_all(write_outputs=False)
        self.assertEqual(saved["verdicts"], live["verdicts"])
        self.assertEqual(saved["verdicts"]["P_DYN_1"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_DYN_2"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_DYN_3"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_DYN_4"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_DYN_5"], "DEFEATED")
        self.assertEqual(saved["verdicts"]["P_DYN_6"], "SUPPORTED")
        self.assertEqual(saved["verdicts"]["P_DYN_7"], "DEFEATED")
        self.assertEqual(saved["supported_count"], 3)
        self.assertEqual(saved["defeated_count"], 4)


if __name__ == "__main__":
    unittest.main()
