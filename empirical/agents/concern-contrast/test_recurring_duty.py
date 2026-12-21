"""One duty per turn. Any single solvent account can cover it.

Every account is replenished after payment. Balances do not expire, move
between people or change their bills. Readiness here is physical, before
asking who sees enough to coordinate. See test_joint_messages for that test.
"""
from functools import lru_cache
from itertools import product
from math import lcm
import unittest


def balance_test(start, price, income):
    """Return first failing turn (zero based), or None and spare jobs now.

    Spare jobs are extra immediate payments before the regular turns, with
    no interim income. The model uses positive prices and natural balances.
    """
    period = lcm(*price)
    change = sum(period * r // c for r, c in zip(income, price, strict=True)) - period
    slots = [sum((b + t * r) // c for b, c, r in zip(start, price, income, strict=True)) - t
             for t in range(period)]
    if min(slots) <= 0:
        return next(t for t, n in enumerate(slots) if n <= 0), None
    if change < 0:
        loss = -change
        return min(t + period * ((n + loss - 1) // loss)
                   for t, n in enumerate(slots)), None
    return None, min(slots) - 1


def successors(start, price, income):
    for i, c in enumerate(price):
        if start[i] >= c:
            yield tuple(b + r - (c if j == i else 0)
                        for j, (b, r) in enumerate(zip(start, income, strict=True)))


class DutyTest(unittest.TestCase):
    def test_same_total_different_future(self):
        prices, refill = (3, 3, 3), (1, 1, 1)
        self.assertEqual(balance_test((3, 2, 1), prices, refill), (None, 0))
        self.assertEqual(balance_test((6, 0, 0), prices, refill), (2, None))
        self.assertEqual(balance_test((6, 2, 1), prices, refill), (None, 1))
        for n in range(1, 5):
            prices, refill = (n,) * n, (1,) * n
            viable = [sum(b) for b in product(range(n + 1), repeat=n)
                      if balance_test(b, prices, refill)[0] is None]
            self.assertEqual(min(viable), n * (n + 1) // 2)

    def test_spare_capacity_cannot_identify_the_next_payer(self):
        # Both choices clear a job forever. Only A is replenished.
        prices, income = (1, 1), (1, 0)
        both, just_a = (1, 1), (2, 0)
        self.assertEqual(list(successors(both, prices, income)), [both, just_a])
        self.assertEqual(list(successors(just_a, prices, income)), [just_a])
        for start in (both, just_a):
            self.assertEqual(balance_test(start, prices, income), (None, 1))

    def test_against_all_payment_paths(self):
        # Independent transition calculation, including every eligible payer.
        # An extra job pays the same prices, but yields no income.
        @lru_cache(None)
        def failures(b, c, r, turns):
            if turns == 0:
                return {None}
            steps = list(successors(b, c, r))
            if not steps:
                return {0}
            return {None if n is None else n + 1 for q in steps
                    for n in failures(q, c, r, turns - 1)}

        for prices in product((1, 2, 3), repeat=2):
            for income in product(range(3), repeat=2):
                for start in product(range(4), repeat=2):
                    stop, extra = balance_test(start, prices, income)
                    horizon = 2 * lcm(*prices) if stop is None else stop + 1
                    self.assertEqual(failures(start, prices, income, horizon), {stop})
                    if extra is None:
                        continue
                    now = {start}
                    for k in range(extra + 2):
                        can_continue = {None in failures(q, prices, income, horizon) for q in now}
                        if k <= extra:
                            self.assertEqual(can_continue, {True})
                        else:
                            self.assertNotIn(True, can_continue)
                        now = {q for b in now for q in successors(b, prices, (0, 0))}
                failures.cache_clear()
