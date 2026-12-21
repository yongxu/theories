"""Same 128 timetables as RETURN.zh.md, with hypothetical risk budgets.

Exact finite calculations. No new observations or fitted probabilities.
A single request, two departures to serve it, six complete starting days.
"""
from fractions import Fraction
from itertools import product
import unittest

CASES = set(product(range(1, 7), '东西'))
OPENING = {(1, '东'), (1, '西')}
EPS = Fraction(1, 10_000)
SMALL = EPS / 10
PRIOR = {case: (1 - EPS) / 2 if case in OPENING else SMALL for case in CASES}
OLD, NEW = '东西西西西西西', '东西东西东西东'


def misses(route):
    return frozenset((day, port) for day, port in CASES if port not in route[day-1:day+1])


def risk(route):
    return sum((PRIOR[case] for case in misses(route)), Fraction())


ROUTES = [''.join(xs) for xs in product('东西', repeat=7)]
MISSED = {p: misses(p) for p in ROUTES}
LOSS = {p: risk(p) for p in ROUTES}


class ReturnRiskTest(unittest.TestCase):
    def test_same_support_opposite_decisions(self):
        self.assertEqual(sum(PRIOR.values()), 1)
        self.assertTrue(all(p > 0 for p in PRIOR.values()))
        self.assertEqual(LOSS[OLD], EPS / 2)
        self.assertEqual(LOSS[NEW], 0)
        # One index costs 1, the loss incurred for missing one's own request varies.
        for penalty, extra_gain in [(100, Fraction(-199, 200)), (20_000, 0), (40_000, 1)]:
            self.assertEqual(penalty * (LOSS[OLD] - LOSS[NEW]) - 1, extra_gain)

    def test_accepting_each_exception_need_not_accept_their_union(self):
        ceiling = 2 * SMALL
        good = {p for p in ROUTES if LOSS[p] <= ceiling}
        self.assertTrue(all(any(MISSED[p] == {case} for p in good)
                            for case in CASES - OPENING))
        self.assertNotIn(OLD, good)
        # Even requiring all cases common to every acceptable table cannot
        # exclude OLD. Exhaust every possible checklist independently.
        self.assertEqual(CASES.difference(*(MISSED[p] for p in good)), OPENING)
        cases = sorted(CASES)
        for flags in product((False, True), repeat=len(cases)):
            checklist = {case for case, flag in zip(cases, flags) if flag}
            self.assertNotEqual({p for p in ROUTES if MISSED[p].isdisjoint(checklist)}, good)

    def test_exact_range_below_the_first_opening_loss(self):
        # Below (1-EPS)/2 neither opening may be missed. The set of good
        # routes can then change only at multiples of SMALL, up to 5*SMALL.
        relevant = {LOSS[p] for p in ROUTES if LOSS[p] < (1 - EPS) / 2}
        self.assertEqual(relevant, {i * SMALL for i in range(6)})
        for i in range(6):
            good = {p for p in ROUTES if LOSS[p] <= i * SMALL}
            forced = CASES.difference(*(MISSED[p] for p in good))
            represented = {p for p in ROUTES if MISSED[p].isdisjoint(forced)}
            self.assertEqual(represented == good, i in (0, 5))
