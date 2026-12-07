#!/usr/bin/env python3
"""Unit tests for CFP15 Perturbative Curved QFC & Finite-Capacity Coarse-Grained QNEC Lab."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import approx_hsmi_finite_capacity_lab as lab


class TestApproxHSMIFiniteCapacityLab(unittest.TestCase):
    def test_epistemic_exports_and_hygiene(self) -> None:
        self.assertIs(lab.NEVER_CERTIFIED_BY_FINITE_LOGS, True)
        self.assertEqual(lab.OVERALL_CERTIFICATION, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for filename in ("approx_hsmi_finite_capacity_lab.py", "test_approx_hsmi_finite_capacity_lab.py"):
            text = (Path(_HERE) / filename).read_text(encoding="utf-8")
            self.assertNotIn("/" + "Users/", text)
            for line in text.splitlines():
                stripped = line.lstrip()
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"bare assert found in {filename}: {stripped}",
                )

    def test_pillar1_perturbative_qfc_shear_assist_and_countermodel(self) -> None:
        res = lab.verify_perturbative_curved_qfc()
        sc = res["small_curvature"]
        sa = res["shear_assisted"]
        fl = res["flat_limit"]
        bad = res["strong_expansion_countermodel"]
        self.assertTrue(sc["envelope_holds"])
        self.assertTrue(sc["qfc_holds"])
        self.assertTrue(sa["envelope_holds"])
        self.assertTrue(sa["qfc_holds"])
        self.assertEqual(float(fl["curved_error_budget"]), 0.0)
        self.assertAlmostEqual(float(fl["s_gen_dd"]), -float(fl["s_rel_dd"]), places=12)
        self.assertEqual(float(bad["s_rel_dd"]), 0.0)
        self.assertGreater(float(bad["s_gen_dd"]), 0.0)
        self.assertFalse(bad["qfc_holds"])

    def test_pillar2_finite_capacity_and_coarse_error_shrinkage(self) -> None:
        res = lab.verify_finite_capacity_coarse_graining()
        cap = res["capacity_sweep"]
        self.assertEqual(len(cap), 4)
        for row in cap:
            self.assertGreater(float(row["G_eff"]), 0.0)
            self.assertLess(float(row["capacity_identity_err"]), 1e-14)
        self.assertGreater(float(cap[0]["G_eff"]), float(cap[-1]["G_eff"]))

        coarse = res["coarse_sweep"]
        for idx, row in enumerate(coarse):
            self.assertLess(float(row["coarse_ratio"]), 1.0)
            self.assertTrue(row["bound_holds"])
            self.assertTrue(row["approx_qnec_nonneg"])
            self.assertAlmostEqual(float(row["lipschitz_bound"]), float(row["dimless_bound"]), places=12)
            if idx > 0:
                self.assertLess(float(row["lipschitz_bound"]), float(coarse[idx - 1]["lipschitz_bound"]))

        self.assertGreater(float(res["aliasing_f_dd_at_zero"]), 0.0)
        self.assertAlmostEqual(float(res["aliasing_discrete_d2"]), -2.0, places=12)
        self.assertLess(float(res["aliasing_discrete_d2"]), 0.0)

    def test_run_all_bundle(self) -> None:
        bundle = lab.run_all()
        self.assertEqual(bundle["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIs(bundle["never_certified_by_finite_logs"], True)
        self.assertIn("pillar1", bundle)
        self.assertIn("pillar2", bundle)


if __name__ == "__main__":
    unittest.main()
