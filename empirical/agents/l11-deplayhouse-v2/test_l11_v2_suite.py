#!/usr/bin/env python3
"""Unit tests for L11-DEPLAYHOUSE-V2 (zero floats, zero bare asserts)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_l11_v2_suite as suite  # noqa: E402


class TestL11V2Suite(unittest.TestCase):
    def test_zero_leakage_schema_blocks_forbidden_keys(self) -> None:
        for bad_key in ("true_mode", "schedule", "priv_mode", "regime_name", "future_modes"):
            bad = {"gen": 1, bad_key: "secret"}
            with self.assertRaises(ValueError):
                suite.assert_blind_artifact(bad)
            with self.assertRaises(ValueError):
                suite.blind_policy_decide("Followable_Full", bad)

    def test_q4_bonus_symmetry_exact_invariance(self) -> None:
        self.assertEqual(suite.symmetric_bonus(10, 7, 15, 6), (45, 0))
        self.assertEqual(suite.symmetric_bonus(7, 10, 15, 6), (0, 45))
        self.assertEqual(suite.symmetric_bonus(8, 8, 15, 6), (0, 0))
        t1 = suite.run_q4_sym_arm_trajectory(
            "Coupled_Sym", 1001, suite.Q4_RULES, None,
            solver_a_conservative=False, solver_b_conservative=False,
            seed_offset_a=1, seed_offset_b=2,
        )
        t2 = suite.run_q4_sym_arm_trajectory(
            "Coupled_Sym", 1001, suite.Q4_RULES, None,
            solver_a_conservative=False, solver_b_conservative=False,
            seed_offset_a=2, seed_offset_b=1,
        )
        self.assertEqual(t1["final_budget_s"], t2["final_budget_c"])
        self.assertEqual(t1["final_budget_c"], t2["final_budget_s"])
        self.assertEqual(t1["strict_s_wins"], t2["strict_c_wins"])
        self.assertEqual(t1["ties"], t2["ties"])

    def test_q15_jump_ac_defeats_cyclic_and_pending_bit_matters(self) -> None:
        exp2 = suite.run_exp2_q15_blind()
        seq = exp2["regimes"]["R2a_Sequential_ABC"]
        self.assertEqual(seq["CyclicGuesser"]["mode_coverage_rate"], "1/1")
        self.assertTrue(seq["CyclicGuesser"]["survived"])
        jump = exp2["regimes"]["R2b_Jump_AC"]
        self.assertEqual(jump["CyclicGuesser"]["mode_coverage_rate"], "1/3")
        self.assertEqual(jump["CyclicGuesser"]["min_reserve"], 8)
        self.assertEqual(jump["Followable_NoPendingBit"]["action_legal_rate"], "1/3")
        self.assertEqual(jump["Followable_Full"]["mode_coverage_rate"], "1/1")
        self.assertEqual(jump["Followable_Full"]["action_legal_rate"], "1/1")
        self.assertTrue(jump["Followable_Full"]["survived"])
        pair = exp2["survival_not_coverage_pair"]
        self.assertTrue(pair["artifacts_byte_identical"])
        self.assertTrue(pair["both_survived_floor_8"])
        self.assertFalse(pair["coverage_established"])

    def test_k3_plan_gap_bounds_prevents_drop_one_flip(self) -> None:
        tie = suite.compute_k3_gap_bounds(4, 2, 0, 4, 2, 0)
        self.assertEqual(tie["verdict"], "FAIL_BOUNDED")
        dropped = suite.compute_k3_gap_bounds(4, 2, 1, 4, 2, 0)
        self.assertEqual(dropped["gap_lo"], "0/1")
        self.assertEqual(dropped["gap_hi"], "1/4")
        self.assertEqual(dropped["verdict"], "INCONCLUSIVE_MISSING")
        pass_b = suite.compute_k3_gap_bounds(4, 3, 1, 4, 2, 0)
        self.assertEqual(pass_b["verdict"], "PASS_BOUNDED")

    def test_expc_identical_shortfall_and_equal_permissions(self) -> None:
        exp3 = suite.run_exp3_expc_truemark()
        self.assertEqual(exp3["identical_raw_shortfall_both_regimes"], 2)
        self.assertTrue(exp3["equal_update_permissions_enforced"])
        pols = exp3["policies"]
        self.assertFalse(pols["ShortfallOnly_Optimistic"]["both_floor_and_no_false_throttle"])
        self.assertFalse(pols["ShortfallOnly_Conservative"]["both_floor_and_no_false_throttle"])
        self.assertFalse(pols["ErasedMark_EqualPerm"]["both_floor_and_no_false_throttle"])
        self.assertTrue(pols["TrueResidueMark_EqualPerm"]["both_floor_and_no_false_throttle"])
        # Confirm raw shortfall is literally identical across both regimes
        t_sf = pols["TrueResidueMark_EqualPerm"]["transient_dip"]["raw_shortfall"]
        p_sf = pols["TrueResidueMark_EqualPerm"]["persistent_shift"]["raw_shortfall"]
        self.assertEqual(t_sf, p_sf)

    def test_exp4_q10_concurrent_and_q13_async(self) -> None:
        exp4 = suite.run_exp4_concurrent_and_async()
        self.assertTrue(exp4["q10_concurrent"]["single_local_guard_ok"])
        self.assertTrue(exp4["q10_concurrent"]["uncoordinated_breaches_floor"])
        self.assertTrue(exp4["q10_concurrent"]["joint_guard_blocks_all_amp"])
        self.assertTrue(exp4["q13_async"]["unfenced_breaks_consensus"])
        self.assertTrue(exp4["q13_async"]["fenced_drops_stale"])
        self.assertTrue(exp4["q13_async"]["fenced_preserves_consensus"])

    def test_freeze_manifest_and_zero_floats_in_report(self) -> None:
        rc = suite.check_outputs()
        self.assertEqual(rc, 0)
        raw = suite.REPORT_PATH.read_text(encoding="utf-8")

        def reject_float(val: str) -> None:
            raise AssertionError(f"Unexpected float literal in JSON report: {val}")

        json.loads(raw, parse_float=reject_float)


if __name__ == "__main__":
    unittest.main()
