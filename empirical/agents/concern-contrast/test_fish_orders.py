"""A hypothetical handoff on MultiSeasonRegen.Planning (5eede8f0bb).

The sender knows the pending order, not the later public menu of additions.
Only this season's additions can be withdrawn. The receiver sees the message
and menu, then next season's stock, with no terminal reserve requirement.
The benchmark stays the original maximum even after menu changes.
"""
import unittest
from itertools import combinations, product

STOCK, BROOD, GAIN, CAP = 9, 5, 4, 10
ORDERS = range(5)
FULL = set(range(STOCK + 1))


def landed(order, addition):
    first = min(STOCK, order + addition)
    left = STOCK - first
    stock = min(CAP, left + GAIN) if left >= BROOD else left
    return max(first + min(stock, last) for last in range(CAP + 1))


def minimum_messages(rows, menus, *, report_failure=False):
    # Search every deterministic encoding until the first feasible size.
    # Intersect only rows where the original target remains attainable.
    def works(code, menu):
        common = {}
        for label, row in zip(code, rows, strict=True):
            options = menu & row
            if report_failure and not options:
                # Failure must be distinguished from every feasible action.
                options = {None}
            if options:
                common[label] = common.get(label, options) & options
                if not common[label]:
                    return False
        return True

    for size in range(1, len(rows) + 1):
        for code in product(range(size), repeat=len(rows)):
            if all(works(code, menu) for menu in menus):
                return size
    raise AssertionError("Sending the order itself must suffice")


class FishOrdersTest(unittest.TestCase):
    def test_five_pending_orders(self):
        scores = [{x: landed(e, x) for x in FULL} for e in ORDERS]
        self.assertEqual([max(row.values()) for row in scores], [13] * 5)
        best = [{x for x, total in row.items() if total == 13} for row in scores]
        self.assertEqual(best, [{3, 4}, {2, 3}, {1, 2}, {0, 1}, {0}])

        single = [FULL] + [FULL - {x} for x in FULL]
        menus = [set(m) for k in range(len(FULL), 0, -1) for m in combinations(FULL, k)]
        self.assertEqual(minimum_messages(best, [FULL]), 3)
        caps = [set(range(x + 1)) for x in FULL]
        self.assertEqual(minimum_messages(best, caps), 3)
        self.assertEqual(minimum_messages(best, single), 4)
        self.assertEqual(minimum_messages(best, single, report_failure=True), 5)
        self.assertEqual(minimum_messages(best, menus), 4)

        # Changing the question to protecting this season's brood is cheaper.
        safe = [{x for x in FULL if STOCK - min(STOCK, e + x) >= BROOD} for e in ORDERS]
        self.assertEqual(set.intersection(*safe), {0})
        self.assertEqual(minimum_messages(safe, menus), 1)
        self.assertEqual(minimum_messages(safe, menus, report_failure=True), 5)

    def test_bounded_withdrawals(self):
        # Normalize the brood and gain to 1. Compute the rows from catches
        # and stock, then search all encodings independently of the formula.
        for m in range(5):
            stock = m + 1
            full = set(range(stock + 1))
            for h in range(6):
                cap = h + 2
                rows = []
                for order in range(m + 1):
                    scores = {}
                    for x in full:
                        first = min(stock, order + x)
                        left = stock - first
                        last = min(cap, left + 1) if left else 0
                        scores[x] = first + last
                    rows.append({x for x in full if scores[x] == stock + 1})
                caps = [set(range(x + 1)) for x in full]
                self.assertEqual(minimum_messages(rows, caps), 1 + m // (h + 1))
                menus = []
                for k in range(len(full)):
                    menus.extend(full - set(d) for d in combinations(full, k))
                    width = max(1, h + 1 - k)
                    expected = 1 + (max(0, m - h) + width - 1) // width
                    self.assertEqual(minimum_messages(rows, menus), expected, (m, h, k))

    def test_identical_decisions_on_the_same_message(self):
        # This season only. Anonymous receivers apply the same deterministic
        # integer rule in parallel. The sum, not each demand, is the addition.
        old = (0, 0, 1, 1, 2)
        self.assertTrue(all(landed(e, (3, 1, 0)[old[e]]) == 13 for e in ORDERS))
        pairs = [{x for x in FULL if landed(e, 2 * x) == 13} for e in ORDERS]
        self.assertEqual(pairs, [{2}, {1}, {1}, {0}, {0}])
        self.assertFalse(pairs[0] & pairs[1])  # Old first message fails.
        self.assertEqual(minimum_messages(pairs, [FULL]), 3)
        new = (0, 1, 1, 2, 2)
        self.assertTrue(all((2, 1, 0)[new[e]] in pairs[e] for e in ORDERS))
        self.assertTrue(all(landed(e, (4, 2, 0)[new[e]]) == 13 for e in ORDERS))

        # Even announcing e=2 cannot make a multiple of three equal 1 or 2.
        self.assertLess(max(landed(2, 3 * x) for x in FULL), 13)
        roles = ((2, 1, 1), (0, 1, 1), (0, 0, 0))
        self.assertTrue(all(b == c for _, b, c in roles))
        self.assertTrue(all(landed(e, sum(roles[new[e]])) == 13 for e in ORDERS))
