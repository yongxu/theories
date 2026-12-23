"""Unit tests for Frontier 3 two-speed compression simulator (`python3 -B -O` safe)."""
from __future__ import annotations

from fractions import Fraction
import sys
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import frontier3_two_speed as f3  # noqa: E402


class TestTwoSpeedCompression(unittest.TestCase):
    def setUp(self) -> None:
        self.regimes = {r.name: r for r in f3.default_regimes()}
        self.dag = f3.default_provenance_dag()

    def test_exact_fraction_cost_conservation_all_regimes(self) -> None:
        for regime in self.regimes.values():
            for policy in f3.POLICIES:
                out = f3.simulate_policy(regime, policy, seed=42, dag=self.dag)
                self.assertIsInstance(out.total_cost, Fraction)
                self.assertIsInstance(out.fast_cost, Fraction)
                self.assertIsInstance(out.slow_cost, Fraction)
                self.assertIsInstance(out.unpack_cost, Fraction)
                self.assertIsInstance(out.repair_cost, Fraction)
                self.assertIsInstance(out.penalty_cost, Fraction)
                self.assertTrue(out.is_cost_conserved())
                self.assertEqual(out.provenance, "author-built-synthetic")

    def test_regime1_stationary_ordering(self) -> None:
        reg = self.regimes["stationary"]
        p1 = f3.simulate_policy(reg, "P1_PureOpaqueBleached", seed=0)
        p2 = f3.simulate_policy(reg, "P2_PureCompositional", seed=0)
        p3 = f3.simulate_policy(reg, "P3_ReactiveTwoSpeed", seed=0)
        p4 = f3.simulate_policy(reg, "P4_ProactiveAuditTwoSpeed", seed=0)

        self.assertEqual(p1.total_cost, Fraction(240))
        self.assertEqual(p3.total_cost, p1.total_cost)
        self.assertEqual(p2.total_cost, Fraction(1200))
        self.assertEqual(p4.total_cost, Fraction(240 + 20 * 8))
        self.assertLess(p1.total_cost, p4.total_cost)
        self.assertLess(p4.total_cost, p2.total_cost)
        self.assertTrue(p4.survived)

    def test_regime2_overt_periodic_beats_p1_and_p2(self) -> None:
        reg = self.regimes["overt_periodic"]
        p1 = f3.simulate_policy(reg, "P1_PureOpaqueBleached", seed=0)
        p2 = f3.simulate_policy(reg, "P2_PureCompositional", seed=0)
        p3 = f3.simulate_policy(reg, "P3_ReactiveTwoSpeed", seed=0)
        p4 = f3.simulate_policy(reg, "P4_ProactiveAuditTwoSpeed", seed=0)

        self.assertFalse(p1.survived)
        self.assertGreater(p1.overt_failures, 0)
        self.assertTrue(p2.survived)
        self.assertTrue(p3.survived)
        self.assertTrue(p4.survived)
        self.assertLess(p3.total_cost, p1.total_cost)
        self.assertLess(p3.total_cost, p2.total_cost)
        self.assertLess(p3.total_cost, p4.total_cost)
        self.assertLess(p4.total_cost, p1.total_cost)
        self.assertLess(p4.total_cost, p2.total_cost)

    def test_regime3_masked_drain_defeats_reactive_and_random_control(self) -> None:
        reg = self.regimes["masked_drain"]
        self.assertTrue(reg.caching_window_open())
        seeds = tuple(range(16))
        summary = f3.score_regimes([reg], seeds=seeds, dag=self.dag)[reg.name]

        p1 = summary["P1_PureOpaqueBleached"]
        p2 = summary["P2_PureCompositional"]
        p3 = summary["P3_ReactiveTwoSpeed"]
        p4 = summary["P4_ProactiveAuditTwoSpeed"]
        p5 = summary["P5_RandomUnpackControl"]

        # P1 and P3 both collapse identically under masked drain.
        self.assertEqual(p1["survival_rate"], Fraction(0))
        self.assertEqual(p3["survival_rate"], Fraction(0))
        self.assertEqual(p3["mean_masked_breaches"], p1["mean_masked_breaches"])
        self.assertEqual(p3["mean_unpack_count"], Fraction(0))

        # P4 survives, strictly beats P2 on cost, and matches P5 unpack budget exactly.
        self.assertEqual(p4["survival_rate"], Fraction(1))
        self.assertEqual(p4["mean_masked_breaches"], Fraction(0))
        self.assertLess(p4["mean_total_cost"], p2["mean_total_cost"])
        self.assertEqual(p4["mean_unpack_count"], p5["mean_unpack_count"])

        # P4 beats strong randomized null control P5 on both survival and total cost.
        self.assertGreater(p4["survival_rate"], p5["survival_rate"])
        self.assertLess(p4["mean_total_cost"], p5["mean_total_cost"])

    def test_regime4_short_deadline_forces_pure_slow(self) -> None:
        reg = self.regimes["short_deadline_boundary"]
        self.assertFalse(reg.caching_window_open())
        p2 = f3.simulate_policy(reg, "P2_PureCompositional", seed=0)
        p4 = f3.simulate_policy(reg, "P4_ProactiveAuditTwoSpeed", seed=0)

        self.assertTrue(p2.survived)
        self.assertTrue(p4.survived)
        self.assertLess(p2.total_cost, p4.total_cost)

    def test_sandwich_boundary_tightness(self) -> None:
        # Exact boundary: M * (c_slow - c_fast) = 2 * 4 = 8 == c_unpack.
        tie_reg = f3.RegimeConfig(
            name="boundary_tie",
            horizon=24,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=24,
            deadline_M=2,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=(),
            masked_drain_rate=1,
            audit_period_p=2,
        )
        self.assertFalse(tie_reg.caching_window_open())
        self.assertEqual(tie_reg.sandwich_margin(), 0)
        p2_tie = f3.simulate_policy(tie_reg, "P2_PureCompositional", seed=0)
        p4_tie = f3.simulate_policy(tie_reg, "P4_ProactiveAuditTwoSpeed", seed=0)
        self.assertTrue(p4_tie.survived)
        self.assertEqual(p4_tie.total_cost, p2_tie.total_cost)
        self.assertEqual(f3.exact_window_advantage(1, 5, 8, 2), Fraction(0))

        # One step wider: M = 3 -> 3 * 4 = 12 > 8 -> P4 strictly beats P2 by 4 per window.
        win_reg = f3.RegimeConfig(
            name="boundary_open",
            horizon=24,
            c_fast=1,
            c_slow=5,
            c_unpack=8,
            c_repair_unit=1,
            dwell_L=24,
            deadline_M=3,
            floor=1,
            p_fail_overt=40,
            p_breach_masked=500,
            overt_shift_steps=(),
            masked_drain_rate=1,
            audit_period_p=3,
        )
        self.assertTrue(win_reg.caching_window_open())
        self.assertEqual(win_reg.sandwich_margin(), 4)
        p2_win = f3.simulate_policy(win_reg, "P2_PureCompositional", seed=0)
        p4_win = f3.simulate_policy(win_reg, "P4_ProactiveAuditTwoSpeed", seed=0)
        self.assertTrue(p4_win.survived)
        self.assertEqual(p2_win.total_cost - p4_win.total_cost, Fraction(8 * 4))
        self.assertEqual(f3.exact_window_advantage(1, 5, 8, 3), Fraction(4))

    def test_random_control_exact_budget_parity(self) -> None:
        reg = self.regimes["masked_drain"]
        p4 = f3.simulate_policy(reg, "P4_ProactiveAuditTwoSpeed", seed=0)
        for seed in range(25):
            p5 = f3.simulate_policy(reg, "P5_RandomUnpackControl", seed=seed)
            self.assertEqual(p5.unpack_count, p4.unpack_count)
            self.assertEqual(p5.unpack_cost, p4.unpack_cost)
            self.assertEqual(p5.fast_cost, p4.fast_cost)

    def test_provenance_dag_local_repair_strictly_cheaper_than_opaque(self) -> None:
        affected = self.dag.affected_handles(frozenset({"r_alpha"}))
        self.assertEqual(set(affected), {"r_alpha", "h_a1", "h_a2"})
        local_cost = self.dag.local_repair_cost(frozenset({"r_alpha"}), Fraction(2))
        opaque_cost = self.dag.opaque_full_table_repair_cost(Fraction(2))
        self.assertEqual(local_cost, Fraction(6))
        self.assertEqual(opaque_cost, Fraction(16))
        self.assertLess(local_cost, opaque_cost)
        self.assertFalse(self.dag.rests_on("h_bg", "r_alpha"))


if __name__ == "__main__":
    unittest.main()
