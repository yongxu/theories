"""Exact examples for docs/design/SHARED-HORIZONS.zh.md, not a field experiment.

The stock transition follows MultiSeasonRegen.stepStock. The game adds simultaneous
claims and one-fish-at-a-time rationing. No reward for keeping the stock alive.
"""
import unittest
from fractions import Fraction
from itertools import product

CAP, BROOD, GAIN = 10, 5, 4


def grow(left):
    return min(CAP, left + GAIN) if left >= BROOD else left


def deal(stock, claims, *, priority=False):
    landed = [0] * len(claims)
    # Normal service cycles through seats one fish per turn. The control
    # instead fills the first claim completely before moving to the next.
    for _ in range(stock):
        for i, claim in enumerate(claims):
            if landed[i] < claim and stock:
                take = min(stock, claim) if priority else 1
                landed[i] += take
                stock -= take
    return tuple(landed), grow(stock)


def share(count, n):
    return tuple((count + n - i - 1) // n for i in range(n))


def conservation(stock, n):
    if stock < BROOD + GAIN:
        return (CAP,) * n
    return share(stock - BROOD, n)


def continuation(stock, n, delta):
    """Return under the proposed policy starting *at* this stock."""
    if stock < BROOD + GAIN:
        return share(stock, n)
    return tuple(v + delta * (GAIN // n) / (1 - delta)
                 for v in conservation(stock, n))


def deviations(n, delta, stock, initial=None):
    claims = conservation(stock, n) if initial is None else initial
    current, next_stock = deal(stock, claims)
    for i, future_value in enumerate(continuation(next_stock, n, delta)):
        value = current[i] + delta * future_value
        for ask in range(CAP + 1):
            got, future = deal(stock, claims[:i] + (ask,) + claims[i+1:])
            yield got[i] + delta * continuation(future, n, delta)[i] - value


class Fishery(unittest.TestCase):
    def test_first_catches_against_all_finite_suffixes(self):
        values = [0] * (CAP + 1)
        for horizon in range(1, 21):
            new = []
            for s in range(CAP + 1):
                pay = [d + values[grow(s - d)] for d in range(s + 1)]
                new.append(max(pay))
                if s >= BROOD:
                    self.assertEqual(new[s], s + (horizon - 1) * GAIN)
                    optimal = {d for d, v in enumerate(pay) if v == new[s]}
                    expected = {s} if horizon == 1 else {
                        d for d in range(s + 1) if BROOD <= s - d <= CAP - GAIN}
                    self.assertEqual(optimal, expected)
            values = new

    def test_deviation_and_total_value_bounds(self):
        for n in (2, 4):
            cutoff = Fraction(n * BROOD, n * BROOD + GAIN)
            def bound(s):
                return s if s < BROOD else s + (n - 1) * BROOD

            for s in range(CAP + 1):
                for e in range(s + 1):
                    future = grow(e)
                    self.assertLessEqual(s - e + cutoff * bound(future), bound(s))
                    self.assertLessEqual(cutoff * bound(future), n * e)
                    if e:
                        self.assertLess(future, n * e)
                for delta in (cutoff, Fraction(99, 100)):
                    self.assertEqual(max(deviations(n, delta, s)), 0)
                if s >= BROOD + GAIN:
                    self.assertGreater(max(deviations(n, cutoff - Fraction(1, 100), s)), 0)
                for i in range(n):
                    for ask in range(CAP + 1):
                        claims = [CAP] * n
                        claims[i] = ask
                        got, future = deal(s, claims)
                        self.assertEqual(future, 0)
                        self.assertLessEqual(got[i], share(s, n)[i])

    def test_every_two_person_profile_in_the_backward_step(self):
        for s, a, b in product(range(CAP + 1), repeat=3):
            pay, future = deal(s, (a, b))
            if a + b < s:
                self.assertEqual(pay, (a, b))
                for i, alt in enumerate(((CAP, b), (a, CAP))):
                    got, after = deal(s, alt)
                    self.assertEqual(after, 0)
                    self.assertGreaterEqual(got[i] - pay[i], s - a - b)
                self.assertLess(future, 2 * (s - a - b))

    def test_priority_breaks_the_same_proposal(self):
        # At stock 9 the plan gives each 2 + (5/7) * 7 = 7.
        self.assertEqual(continuation(9, 2, Fraction(5, 7)), (7, 7))
        self.assertEqual(deal(9, (CAP, 2)), ((7, 2), 0))
        self.assertEqual(deal(9, (CAP, 2), priority=True), ((9, 0), 0))

    def test_first_season_alone_can_change_consent(self):
        # Refusal keeps priority and both full claims. Every later date,
        # on or off the agreed path, uses the usual stock-dependent policy.
        outside, end = deal(10, (10, 10), priority=True)
        self.assertEqual((outside, end), ((10, 0), 0))
        for delta in (Fraction(5, 7), Fraction(11, 15), Fraction(7, 9), Fraction(4, 5)):
            first, stock = deal(10, (5, 0))
            adapted = tuple(v + delta * c for v, c in
                            zip(first, continuation(stock, 2, delta)))
            ordinary = continuation(10, 2, delta)
            self.assertEqual(max(deviations(2, delta, 10, (5, 0))), 0)
            self.assertEqual(ordinary[0] >= outside[0], delta >= Fraction(7, 9))
            self.assertEqual(adapted[0] > outside[0], delta > Fraction(5, 7))
            self.assertGreaterEqual(adapted[0], outside[0])
            self.assertGreater(adapted[1], outside[1])
            self.assertEqual(sum(adapted), sum(ordinary))

    def test_notice_and_the_first_disputed_season(self):
        delta = Fraction(11, 15)
        self.assertLess(9 * delta**2, 5)
        for s in range(CAP + 1):
            # A public notice leaves one round of cyclic service. Both
            # demand the maximum, then priority starts at an empty stock.
            during, after = deal(s, (CAP, CAP))
            self.assertEqual(after, 0)
            self.assertLessEqual(during[0], continuation(s, 2, delta)[0])
            if s == CAP:
                self.assertLessEqual(during[0], 5 + delta * continuation(9, 2, delta)[0])
            for ask in range(CAP + 1):
                for i, claims in enumerate(((ask, CAP), (CAP, ask))):
                    got, later = deal(s, claims)
                    self.assertEqual(later, 0)
                    self.assertLessEqual(got[i], during[i])
        self.assertLess(continuation(9, 2, delta)[0], 9)
        # If a reserve can actually be enforced, even changing the manager
        # and the priority order need not destroy recruitment.
        for s, a, b in product(range(BROOD, CAP + 1), range(CAP + 1), range(CAP + 1)):
            catch, _ = deal(s - BROOD, (a, b), priority=True)
            self.assertGreaterEqual(grow(s - sum(catch)), BROOD + GAIN)
