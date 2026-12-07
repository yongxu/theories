#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unittest suite for `PGA1`."""
from __future__ import annotations

import ast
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

import bd_causal_set_mcmc_lab as bd_lab  # noqa: E402
import mesoscopic_window_observables_lab as obs_lab  # noqa: E402
import microscopic_quantum_emergence_lab as qm_lab  # noqa: E402
import premise_peeling_audit as audit_mod  # noqa: E402
import run_pga1_all  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


class PGA1SuiteTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)

    def test_premise_peeling_audit_zero_broken_anchors(self) -> None:
        ledger = audit_mod.run_audit(write_ledger=False)
        self.assertTrue(ledger["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(ledger["verified_receipts"], 8)
        self.assertEqual(ledger["missing_receipts"], [])
        self.assertEqual(ledger["broken_anchors"], [])
        self.assertEqual(ledger["total_authored_theorems_cfp10_to_cfp14"], 522)
        self.assertGreaterEqual(ledger["tier_counts"]["C_premise_loaded_effective_model"], 4)

    def test_myrheim_meyer_exact_dimensions(self) -> None:
        self.assertAlmostEqual(bd_lab.myrheim_meyer_dim(1.0), 1.0, places=6)
        self.assertAlmostEqual(bd_lab.myrheim_meyer_dim(0.5), 2.0, places=5)
        self.assertAlmostEqual(bd_lab.myrheim_meyer_dim(8.0 / 35.0), 3.0, places=5)
        self.assertAlmostEqual(bd_lab.myrheim_meyer_dim(0.1), 4.0, places=5)

    def test_bd_mcmc_preserves_poset_axioms_and_bipartite_action(self) -> None:
        # 2-layer K_{5,5} has N_0 = 25, N_1 = 0, N_2 = 0, S_BD = 10 - 50 = -40
        n = 10
        rel = [[(i < 5 and j >= 5) for j in range(n)] for i in range(n)]
        self.assertEqual(bd_lab.bd_action_2d(rel), -40.0)
        self.assertEqual(bd_lab.poset_height(rel), 2)
        res = bd_lab.run_bd_mcmc(n=8, beta=0.5, sweeps=60, burn_in=20, seed=11)
        self.assertGreater(res["acceptance_rate"], 0.05)
        self.assertGreaterEqual(res["mean_height"], 1.0)

    def test_jacobi_hermitian_and_umegaki_rel_ent_invariants(self) -> None:
        ham = qm_lab.build_tfim_hamiltonian(3, 1.0, 1.5)
        evals, vecs = qm_lab.jacobi_real_sym(ham)
        self.assertEqual(len(evals), 8)
        # Ground state must be strictly lower than first excited state
        self.assertLess(evals[0], evals[1])
        psi0 = [complex(vecs[r][0], 0.0) for r in range(8)]
        rho = qm_lab.reduced_density_matrix(psi0, 3, [0, 1])
        tr = sum(rho[i][i].real for i in range(4))
        self.assertAlmostEqual(tr, 1.0, places=10)
        self.assertAlmostEqual(qm_lab.umegaki_rel_ent(rho, rho), 0.0, places=9)
        rho_max = [[0.25 + 0.0j if i == j else 0.0j for j in range(4)] for i in range(4)]
        evals_max, vecs_max = qm_lab.jacobi_hermitian(rho_max)
        self.assertEqual(len(evals_max), 4)
        for c1 in range(4):
            for c2 in range(4):
                gram = sum(vecs_max[r][c1].conjugate() * vecs_max[r][c2] for r in range(4))
                expected = 1.0 if c1 == c2 else 0.0
                self.assertAlmostEqual(gram.real, expected, places=9)
                self.assertAlmostEqual(gram.imag, 0.0, places=9)
        pure11 = [[1.0 + 0.0j if (i == 3 and j == 3) else 0.0j for j in range(4)] for i in range(4)]
        self.assertAlmostEqual(qm_lab.umegaki_rel_ent(pure11, rho_max), math.log(4.0), places=9)
        self.assertGreaterEqual(qm_lab.umegaki_rel_ent(rho, rho_max), -1e-9)

    def test_observables_si_identities_and_grb_exclusion(self) -> None:
        ps = obs_lab.planck_scales()
        self.assertAlmostEqual(ps["identity_4hbarG_eta_c3"], 1.0, places=12)
        fermi = obs_lab.fermi_grb090510_bounds()
        self.assertTrue(fermi["linear_c1_excluded"])
        self.assertTrue(fermi["quadratic_c2_survives"])
        bmv = obs_lab.bmv_entanglement_witness()
        self.assertGreater(bmv["gravitational_phase_rad"], 0.5)

    def test_frozen_results_match_preregistration(self) -> None:
        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        prereg = json.loads((HERE / "preregistered_predictions.json").read_text(encoding="utf-8"))
        self.assertTrue(results["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(results["scored_predictions"]), len(prereg["predictions"]))
        self.assertEqual(results["verdicts"]["P_AUDIT_1"], "SUPPORTED")
        self.assertEqual(results["verdicts"]["P_BD_1"], "DEFEATED")
        self.assertEqual(results["verdicts"]["P_QM_2"], "SUPPORTED")
        self.assertEqual(results["verdicts"]["P_QM_3"], "DEFEATED")
        self.assertEqual(results["verdicts"]["P_OBS_1"], "SUPPORTED")
        self.assertEqual(run_pga1_all.NEVER_CERTIFIED_BY_FINITE_LOGS, True)


if __name__ == "__main__":
    unittest.main()
