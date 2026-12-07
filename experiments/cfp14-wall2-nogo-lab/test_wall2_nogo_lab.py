#!/usr/bin/env python3
"""Unit tests for CFP14 Wall 2 Triple No-Go Numerical Boundary Laboratory."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import wall2_triple_nogo_lab as lab


class TestWall2TripleNoGoLab(unittest.TestCase):
    def test_epistemic_exports_and_hygiene(self) -> None:
        self.assertIs(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertEqual(lab.OVERALL_CERTIFICATION, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for filename in ("wall2_triple_nogo_lab.py", "test_wall2_nogo_lab.py"):
            text = (Path(_HERE) / filename).read_text(encoding="utf-8")
            self.assertNotIn("/" + "Users/", text)
            for line in text.splitlines():
                stripped = line.lstrip()
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"bare assert found in {filename}: {stripped}",
                )

    def test_pillar1_shear_caustic_and_approx_hsmi_recovery(self) -> None:
        res = lab.verify_shear_hsmi_and_caustic()
        rows = res["rows"]
        self.assertEqual(len(rows), 4)
        flat = rows[0]
        self.assertEqual(flat["sigma_sq"], 0.0)
        self.assertFalse(flat["caustic_focusing"])
        self.assertEqual(flat["s_gen_dd_at_qnec_sat"], 0.0)
        self.assertTrue(flat["perturbative_qfc_survives"])
        for r in rows[1:]:
            self.assertGreater(float(r["sigma_sq"]), 0.0)
            self.assertTrue(r["caustic_focusing"])
            self.assertLess(float(r["rk4_err"]), 1e-8)
            self.assertLess(float(r["s_gen_dd_at_qnec_sat"]), 0.0)
            self.assertTrue(r["perturbative_qfc_survives"])

    def test_pillar2_gauss_dressing_linearity_and_clpw_invariance(self) -> None:
        res = lab.verify_gauss_dressing_microcausality()
        self.assertEqual(float(res["bare_commutator_norm"]), 0.0)
        self.assertGreater(float(res["dressing_unit_norm"]), 0.0)
        self.assertLess(float(res["clpw_cshift_max_drift"]), 1e-12)
        g_rows = res["g_sweep"]
        self.assertEqual(float(g_rows[0]["G"]), 0.0)
        self.assertEqual(float(g_rows[0]["commutator_frobenius"]), 0.0)
        for r in g_rows[1:]:
            self.assertGreater(float(r["commutator_frobenius"]), 0.0)
            self.assertLess(float(r["linearity_err"]), 1e-12)

    def test_pillar3_uncertainty_crossed_order_and_branch_entropy(self) -> None:
        res = lab.verify_area_expansion_uncertainty_and_branches()
        self.assertEqual(float(res["classical_z_var"]), 0.0)
        self.assertEqual(float(res["classical_z_comm_norm"]), 0.0)
        sweep = res["uncertainty_sweep"]
        self.assertEqual(float(sweep[0]["hbar_G"]), 0.0)
        self.assertEqual(float(sweep[0]["robertson_lhs"]), 0.0)
        for r in sweep[1:]:
            self.assertGreater(float(r["var_area"]), 0.0)
            self.assertGreater(float(r["var_theta"]), 0.0)
            self.assertAlmostEqual(float(r["robertson_lhs"]), float(r["hbar_G"]), places=12)
            self.assertLess(float(r["saturation_gap"]), 1e-12)
        for failure in res["crossed_order_failures"]:
            self.assertTrue(failure["violates_uniform_viability"])
        self.assertEqual(float(res["pure_branch_entropy"]), 0.0)
        self.assertAlmostEqual(float(res["mixed_branch_shannon_entropy"]), math.log(2.0), places=12)
        self.assertGreater(float(res["mixed_branch_shannon_entropy"]), 0.0)

    def test_run_all_bundle(self) -> None:
        bundle = lab.run_all()
        self.assertEqual(bundle["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIs(bundle["never_certified_by_finite_logs"], True)
        self.assertIn("pillar1", bundle)
        self.assertIn("pillar2", bundle)
        self.assertIn("pillar3", bundle)


if __name__ == "__main__":
    unittest.main()
