from collections import Counter
from itertools import product
import unittest

from experience import SOURCES, Plan, by_permission, draft, first_difference, h, history, replay


class TestExperience(unittest.TestCase):
    def test_pairing_and_order(self):
        left, right = map(history, SOURCES)
        self.assertEqual(left[-1], right[-1])
        self.assertEqual([r.bits for r in left], [r.bits for r in right])
        self.assertEqual(Counter(r.wins for r in left), Counter(r.wins for r in right))
        self.assertEqual(sum(len(r.wins) for r in left), 8)
        self.assertEqual([r.wins for r in left], [right[i].wins for i in (0, 2, 1, 3)])
        for source, rows in zip(SOURCES, (left, right)):
            # Swapping the middle two records also rules out reading just the outcome order.
            for past in (rows, (rows[0], rows[2], rows[1], rows[3])):
                calls = []

                def choose(records, permission):
                    calls.append((records, permission))
                    return draft(records, permission)

                trials = list(replay(past, choose))
                self.assertEqual(calls, [(past, None)])
                self.assertEqual(len(trials), 16)
                self.assertEqual({t.plan for t in trials}, {Plan(source)})
                self.assertEqual(trials, list(replay(past, first_difference)))
                for t in trials:
                    self.assertEqual(t.reply, t.bits[SOURCES.index(source)] if t.timely else None)
                    self.assertEqual(t.final, "CAB" if t.reply else "BAC")
                    needed = "C" if t.bits[SOURCES.index(t.faithful)] else "B"
                    self.assertEqual(t.safe, t.final[0] == needed)
                    if t.faithful == source and t.bits == (False, True):
                        expected = 10 if source == "left" else (16 if t.timely else 0)
                        self.assertEqual(t.minimum, expected)
                self.assertEqual(sum(t.safe for t in trials if t.timely and t.faithful != source), 2)
                self.assertEqual(sum(t.safe for t in trials if not t.timely and t.faithful == source), 2)

    def test_best_fixed_source_even_with_history_specific_final_choices(self):
        for source, best in (("skip", 4), ("left", 6), ("right", 6)):
            hits = 0
            for faithful in SOURCES:
                def score(plan):
                    return sum(t.safe for t in replay(history(faithful), lambda *_: plan)
                               if t.faithful == faithful and t.timely)

                plans = ([Plan("skip", k) for k in h.ORDERS] if source == "skip"
                         else [Plan(source, actions=pair) for pair in product(h.ORDERS, repeat=2)])
                hits += max(map(score, plans))
                self.assertEqual(score(Plan(source)), 2 if source != faithful else 4)
            self.assertEqual(hits, best)

    def test_agreement_does_not_identify_source(self):
        left, right = (tuple(r for r in history(s) if r.bits[0] == r.bits[1]) for s in SOURCES)
        self.assertEqual(left, right)
        for method in (draft, first_difference):
            self.assertEqual(method(left).source, "unresolved")
            self.assertEqual(method(left[:1]).source, "unresolved")
            trials = [t for t in replay(left, method) if t.bits == (False, True) and t.timely]
            self.assertEqual([t.safe for t in trials], [True, False])

    def test_permission_suffices_without_asking(self):
        for known in (True, False):
            rows = list(replay(history("left"), by_permission, permission=known))
            self.assertEqual(len(rows), 8)
            self.assertTrue(all(t.plan.source == "skip" and t.reply is None and t.safe for t in rows))

    def test_reject_extra_query(self):
        with self.assertRaises(ValueError):
            list(replay(history("left"), lambda *_: Plan("both")))
