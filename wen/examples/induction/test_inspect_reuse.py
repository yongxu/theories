"""Check the reconstructed substitutions and the limits of these probes."""
from dataclasses import replace
from itertools import product
import unittest
from unittest.mock import patch

if __package__:
    from . import inspect_reuse as inspect
    from .learn import Conflict, Inquiry, normalized
else:
    import inspect_reuse as inspect
    from learn import Conflict, Inquiry, normalized


class InspectReuse(unittest.TestCase):
    def common(self, n, left, right):
        old = inspect.fit(Inquiry(n), left)
        self.assertEqual(old.log, inspect.fit(Inquiry(n), right).log)
        self.assertIsNone(old.ask())
        return old

    def check_conflict(self, old, proof, reply):
        self.assertTrue(proof.checks(old))
        self.assertTrue(proof.shared)
        with self.assertRaises(Conflict) as caught:
            old.hear(proof.query, reply(proof.query))
        conflict = caught.exception
        self.assertEqual((conflict.accepted, conflict.refused), proof.direction)

    def test_same_seven_then_one(self):
        old = self.common(3, inspect.pairs, inspect.tickets)
        self.assertEqual(len(old.log), 7)
        with patch.object(Inquiry, "audit", side_effect=AssertionError), \
             patch.object(Inquiry, "reopen", side_effect=AssertionError), \
             patch.object(inspect, "remaining", side_effect=AssertionError), \
             patch.object(inspect, "tickets", side_effect=AssertionError):
            proof, = inspect.focused(old, reverse=False)
            self.assertEqual(inspect.focused(old, reverse=True)[0], proof)
        self.assertEqual(proof, inspect.Substitution(6, (3, 5, 6), True, (7,), (0, 0, 0)))
        plans = inspect.plans(old)
        self.assertEqual(plans["只问未决"], ())
        for method, index, size in (("只合列", 1, 1), ("双向", 1, 33), ("穷举", 7, 157)):
            self.assertEqual(len(plans[method]), size)
            self.assertEqual(inspect.first_split(plans[method], inspect.pairs, inspect.tickets),
                             (index, (7,), True, False))
            self.assertIsNone(inspect.first_refutation(plans[method], old, inspect.pairs))
            self.assertEqual(inspect.first_refutation(plans[method], old, inspect.tickets),
                             (index, (7,), True, False))
        self.check_conflict(old, proof, inspect.tickets)

    def test_failed_singleton_predicts_failed_duplicate(self):
        rival = inspect.a_or_bs(2)
        old = self.common(2, inspect.has_a, rival)
        self.assertEqual(old.log, [((1,), True), ((0,), False), ((2,), False)])
        plans = inspect.plans(old)
        self.assertEqual(plans["只合列"], ())
        self.assertEqual(plans["双向"], ((0, 0), (2, 2), (0, 0, 0), (2, 2, 2)))
        for method, index in (("双向", 2), ("穷举", 9)):
            self.assertEqual(inspect.first_split(plans[method], inspect.has_a, rival),
                             (index, (2, 2), False, True))
        proof = inspect.focused(old, reverse=True)[1]
        self.assertEqual(proof, inspect.Substitution(3, (2,), False, (2, 2), (0, 0)))
        self.check_conflict(old, proof, rival)

    def test_shared_refutation_without_split(self):
        left, right = inspect.a_or_bs(2), inspect.a_or_bs(2)
        old = self.common(2, left, right)
        plans = inspect.plans(old)
        for method, index in (("双向", 2), ("穷举", 9)):
            self.assertIsNone(inspect.first_split(plans[method], left, right))
            for reply in (left, right):
                self.assertEqual(inspect.first_refutation(plans[method], old, reply),
                                 (index, (2, 2), False, True))

    def test_reverse_rows_change_which_column_to_duplicate(self):
        def left(m):
            return any(c & 2 for c in m)

        def right(m):
            return left(m) or sum(bool(c & 1) for c in m) >= 2

        old = self.common(2, left, right)
        probes = inspect.plans(old)
        self.assertEqual(probes["只合列"], ((3,),))
        self.assertIsNone(inspect.first_split(probes["只合列"], left, right))
        self.assertEqual(inspect.first_split(probes["双向"], left, right)[1:], ((1, 1), False, True))

    def test_every_first_settlement_and_its_indices(self):
        def both(m):
            return inspect.has_a(m) and any(c & 2 for c in m)

        old = inspect.fit(Inquiry(3), both)
        proofs = tuple(inspect.consequences(old))
        self.assertEqual({normalized(3, p.query) for p in proofs}, set(old.space.tables))
        self.assertEqual(len(proofs), len(old.space.tables))
        for proof in proofs + inspect.focused(old, reverse=True):
            self.assertTrue(proof.checks(old))
            replay = Inquiry(3)
            for observed, answer in old.log[:proof.step - 1]:
                replay.hear(observed, answer)
            self.assertIsNone(replay.predict(proof.query))
            replay.hear(*old.log[proof.step - 1])
            self.assertIs(replay.predict(proof.query), proof.expected)
        self.assertTrue(any(p.unused for p in proofs))
        swap = next(p for p in proofs if p.reordered)
        self.assertEqual((swap.direction, swap.route), (((1, 2), (2, 5)), (1, 0)))
        for route in ((0, 1), (1,), (1, -2), (1, 2)):
            self.assertFalse(replace(swap, route=route).checks(old))
        self.assertFalse(replace(swap, step=1).checks(old))

    def test_focused_miss_and_indistinguishable_pair(self):
        def blank_matters(m):
            return inspect.has_a(m) and 0 not in m

        old = self.common(2, inspect.has_a, blank_matters)
        plans = inspect.plans(old)
        self.assertIsNone(inspect.first_split(plans["双向"], inspect.has_a, blank_matters))
        split = inspect.first_split(plans["穷举"], inspect.has_a, blank_matters)
        self.assertEqual(split[1:], ((0, 1), True, False))

        rival = inspect.a_or_bs(4)
        old = self.common(2, inspect.has_a, rival)
        plans = inspect.plans(old)
        ordered = (m for k in range(1, 4) for m in product(range(4), repeat=k))
        raw = {tuple(sorted(m)) for m in ordered}
        self.assertEqual(len(plans["穷举"]), 31)
        self.assertEqual(set(plans["穷举"]) | set(dict(old.log)), raw)
        for questions in plans.values():
            self.assertIsNone(inspect.first_split(questions, inspect.has_a, rival))
        self.assertNotEqual(inspect.has_a((2,) * 4), rival((2,) * 4))


if __name__ == "__main__":
    unittest.main()
