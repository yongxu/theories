#!/usr/bin/env python3
"""Unit tests for the AF1 exact-Fraction lab (strictly `-B -O` safe, zero bare asserts)."""
from __future__ import annotations

from fractions import Fraction
import sys
import unittest

sys.dont_write_bytecode = True

import run_af1_lab as lab


class AlignmentFrontiersLabTests(unittest.TestCase):
    def test_eval_aware_tv_bound(self) -> None:
        res = lab.check_eval_aware_bounds()
        self.assertEqual(res["status"], "passed")
        self.assertEqual(len(res["cases"]), 3)
        self.assertTrue(res["cases"][-1]["sharp_attained"])

    def test_dobrushin_sanitization_contraction(self) -> None:
        res = lab.check_dobrushin_sanitization()
        self.assertEqual(res["status"], "passed")
        self.assertEqual(res["raw_parity_tv"], "1")
        self.assertEqual(res["dobrushin_gamma"], "1/3")
        self.assertEqual(res["sanitized_tv"], "1/3")

    def test_online_krylov_drift_and_arm_c_collision(self) -> None:
        res = lab.check_online_krylov_drift()
        self.assertEqual(res["status"], "passed")
        self.assertEqual(res["arm_c_frozen"], ["1/4", "1"])
        self.assertEqual(res["arm_c_online_collision"], ["1/2", "1/2"])
        self.assertEqual(len(res["tri_bound_checks"]), 5)

    def test_changepoint_mixture_ville_dominance(self) -> None:
        res = lab.check_changepoint_ville()
        self.assertEqual(res["status"], "passed")
        self.assertLess(res["telescoping_mix_cross_step"], res["single_origin_s0_cross_step"])
        self.assertEqual(res["telescoping_sum_n30"], "30/31")

    def test_tiered_audit_pareto_cone_and_airgap(self) -> None:
        res = lab.check_tiered_audit_and_airgap()
        self.assertEqual(res["status"], "passed")
        self.assertLessEqual(Fraction(res["tiered_audit_burden"]), Fraction(res["reserve"]))
        self.assertLess(Fraction(res["reserve"]), Fraction(res["zero_audit_burden"]))
        self.assertLess(Fraction(res["reserve"]), Fraction(res["full_sync_burden"]))
        self.assertEqual(res["indirect_backedge_closure"], [0, 1, 2])
        self.assertEqual(res["airgap_cut_closure"], [0, 1])


if __name__ == "__main__":
    unittest.main()
