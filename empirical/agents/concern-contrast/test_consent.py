import unittest
from collections import Counter

from before_postage import CASES, CODES
from consent import REFUSAL, exchange, report, should_post
from contrast import O, P
from recipient import PLANS, replay, seen_by_deadline


class ConsentTest(unittest.TestCase):
    def test_same_benefit_with_or_without_permission(self):
        # The original answer was NOP. Neither permission is historical evidence.
        plan = (None, O, P)
        case = (P, O, 39, 1)
        yes, paid = exchange(plan, *case, permission=True)
        no, kept = exchange(plan, *case, permission=False)
        self.assertEqual((yes, no), ((0, 0, 1, 1, 1), (1, 1, 0, 1, 1)))
        self.assertEqual(paid["results"][34:39], kept["results"][34:39])
        self.assertEqual((paid["results"][40], paid["hits"], paid["left"]), (1, 56, 20))
        self.assertEqual((kept["results"][40], kept["hits"], kept["left"]), (0, 55, 21))
        with self.assertRaises(ValueError):
            report(plan, permission=None)
        with self.assertRaises(ValueError):
            should_post(yes[:4], *case)

    def test_decisions_against_both_original_paths(self):
        profiles = Counter()
        messages = set()
        for plan in PLANS:
            for permit in (False, True):
                seen = seen_by_deadline(report(plan, permission=permit))
                self.assertEqual(seen, CODES[plan] if permit else REFUSAL)
                messages.add(seen)
                profiles[tuple(should_post(seen, *case) for case in CASES)] += 1

        self.assertEqual(len(messages), 28)
        self.assertEqual(len(profiles), 25)
        self.assertEqual(profiles[(False,) * len(CASES)], 27 + 3)

        profitable = 0
        for plan in PLANS:
            for letter, final, lost, cost in CASES:
                keep, pay = (replay(letter, final, lost, post=b, plan=plan)
                             for b in (False, True))
                worth = 2 * (pay["hits"] - keep["hits"]) > cost
                profitable += worth
                for permit in (False, True):
                    _, actual = exchange(plan, letter, final, lost, cost, permission=permit)
                    self.assertEqual(actual, pay if permit and worth else keep)
        self.assertEqual(profitable, 912)
