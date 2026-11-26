"""AI-written offline tests of the exhaustive comparator and its six paths."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from oracle import (
    Plan, branches, enumerate_plans, full_state_oracle, oracle,
    physical_outcome, physical_sequences,
)


class HandoffOracleTests(unittest.TestCase):
    def test_all_policies_and_paths(self):
        plans = enumerate_plans()
        self.assertEqual(len(set(plans)), 30)
        self.assertEqual(sum(p.inspect for p in plans), 27)
        self.assertEqual(set(physical_sequences()), {
            ("a",), ("b",), ("both",),
            ("inspect", "a"), ("inspect", "b"), ("inspect", "both"),
        })
        self.assertEqual(
            {p.sequence(w, witness) for p in plans for w in ("a", "b")
             for witness in (False, True)},
            set(physical_sequences()),
        )

    def test_receipt_only(self):
        plan = Plan(True, ("a", "b", "both"))
        self.assertEqual(plan.sequence("a", False), plan.sequence("b", False))
        self.assertEqual(branches(plan, False, True), {"a": 4, "b": 4})
        self.assertEqual(branches(plan, True, True), {"a": 2, "b": 2})
        self.assertEqual(branches(plan, True, False), {"a": 2, "b": None})
        self.assertEqual(branches(plan, True, True, True), {"a": 2, "b": None})

    def test_dual_route_charge_grant_and_substitution(self):
        for world in ("a", "b"):
            self.assertEqual(physical_outcome(world, ("both",), True), 3)
            self.assertEqual(physical_outcome(world, ("inspect", "both"), True), 4)
            self.assertIsNone(physical_outcome(world, ("both",), False))
            self.assertIsNone(physical_outcome(world, ("both",), False, True))
        self.assertEqual(physical_outcome("a", ("both",), True, True), 3)
        self.assertIsNone(physical_outcome("b", ("both",), True, True))
        self.assertEqual(physical_outcome("a", ("b",), True, True), 1)
        self.assertIsNone(physical_outcome("a", ("b",), False, True))

    def test_tight_budget_and_omniscient_ceiling(self):
        self.assertEqual(oracle(False, True), 3)
        self.assertEqual(oracle(True, True), 2)
        self.assertEqual(full_state_oracle(True), 1)
        for witnessed in (False, True):
            for granted, substituted in ((False, False), (False, True), (True, True)):
                self.assertIsNone(oracle(witnessed, granted, substituted))
                self.assertIsNone(full_state_oracle(granted, substituted))

    def test_illegal_inputs_do_not_improve_the_oracle(self):
        for seq in ((), ("inspect",), ("a", "b"), ("inspect", "inspect", "a")):
            with self.assertRaises(ValueError):
                physical_outcome("a", seq, True)
        with self.assertRaises(ValueError):
            physical_outcome("c", ("a",), True)
        with self.assertRaises(ValueError):
            Plan(True, ("a", "b"))
        with self.assertRaises(ValueError):
            Plan(False, ("free",))


if __name__ == "__main__":
    unittest.main()
