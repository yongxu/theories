"""Can people acting on local readings meet all requirements on one budget?"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import inf
import unittest


def minimum_cost(actions, tables):
    """Each variable chooses one action for one actor's local reading.

    A table pairs an ordered scope with integer costs keyed by action tuples.
    Missing rows are forbidden. Add each nonnegative preparation charge
    once. Mutually exclusive worlds impose zero-cost feasibility tests.
    Their separate running costs would need a different budget rule.
    """
    actions = {v: tuple(domain) for v, domain in actions.items()}
    tables = [(tuple(scope), dict(costs)) for scope, costs in tables]
    for scope, costs in tables:
        if any(v not in actions for v in scope):
            raise ValueError("Unknown local reading")
        if any(not isinstance(c, int) or c < 0 for c in costs.values()):
            raise ValueError("Expected nonnegative integer costs")
    for x in actions:
        local = [(s, t) for s, t in tables if x in s]
        tables = [(s, t) for s, t in tables if x not in s]
        # Keep the minimum for each joint choice of the remaining neighbors.
        boundary = tuple(dict.fromkeys(v for s, _ in local for v in s if v != x))
        joint = (*boundary, x)
        best = {}
        for row in product(*(actions[v] for v in joint)):
            choice = dict(zip(joint, row, strict=True))
            try:
                cost = sum(t[tuple(choice[v] for v in s)] for s, t in local)
            except KeyError:
                continue
            if cost < best.get(row[:-1], inf):
                best[row[:-1]] = cost
        tables.append((boundary, best))
    return sum(t[()] for _, t in tables) if all(() in t for _, t in tables) else inf


class JointMessagesTest(unittest.TestCase):
    def test_reuse_iterators_without_filling_missing_rows(self):
        actions = {v: iter(range(2)) for v in "AB"}
        prices = defaultdict(int, {(1, 0): 3})
        self.assertEqual(minimum_cost(actions, [(iter("AB"), prices)]), 3)
        self.assertEqual(dict(prices), {(1, 0): 3})

    def test_one_actor_receives_no_message(self):
        good = [{(0, 0), (1, 1)}, {(0, 0), (2, 1)},
                {(1, 0), (0, 1)}, {(2, 0), (0, 1)}]

        def brute(code, sees):
            # The first actor can always read the message. The second
            # reports one fixed bit unless also given the message.
            labels = max(code) + 1
            for first in product(range(3), repeat=labels):
                for second in product(range(2), repeat=labels if sees else 1):
                    if all((first[z], second[z if sees else 0]) in row
                           for z, row in zip(code, good, strict=True)):
                        return True
            return False

        def works(code, sees):
            actions = {("A", z): range(3) for z in code}
            actions.update({("B", z if sees else None): range(2) for z in code})
            tables = [((("A", z), ("B", z if sees else None)), dict.fromkeys(row, 0))
                      for z, row in zip(code, good, strict=True)]
            cost = minimum_cost(actions, tables)
            self.assertEqual(cost, 0 if brute(code, sees) else inf)
            return cost == 0

        merged = (0, 0, 1, 1)
        self.assertTrue(works(merged, sees=True))
        self.assertFalse(works(merged, sees=False))
        # With a silent second actor each pair is still mergeable in
        # some successful code. No single code can realize both merges.
        for code in ((0, 0, 1, 2), (0, 1, 2, 2)):
            self.assertTrue(works(code, sees=False))
        self.assertEqual({(i, j) for i, j in combinations(range(4), 2) if good[i] & good[j]},
                         {(0, 1), (2, 3)})
        self.assertFalse(any(works(code, sees=False) for code in product(range(2), repeat=4)))

    def test_pairwise_support_can_hide_a_cycle(self):
        # One reading per person. Even fixing any one person's bit leaves
        # every pair of requirements jointly satisfiable.
        unequal = {(0, 1): 0, (1, 0): 0}
        triangle = [(edge, unequal) for edge in ("AB", "BC", "CA")]
        actions = dict.fromkeys("ABC", range(2))
        for pair in combinations(triangle, 2):
            for person, bit in product(actions, range(2)):
                self.assertEqual(minimum_cost({**actions, person: [bit]}, pair), 0)
        self.assertEqual(minimum_cost(actions, triangle), inf)

    def test_one_public_bell_can_assign_three_turns(self):
        # First choose just one payer, then ask for an entire schedule
        # chosen at the start. Each pays three once, all gain one per round
        # after payment, so a balance n allows turns 4-n through 3.
        worlds = [w for w in product((1, 2, 3), repeat=3) if sum(w) == 7]

        def works(signal, *, schedule=False):
            allowed = dict.fromkeys(permutations((1, 2, 3) if schedule else (1, 0, 0)), 0)
            actions, tables = {}, []
            for world in worlds:
                heard = signal(*world)
                scope = tuple((i, n, heard) for i, n in enumerate(world))
                for v, n in zip(scope, world, strict=True):
                    if schedule:
                        actions[v] = range(4 - n, 4)
                    else:
                        actions[v] = (0, 1) if n >= 3 else (0,)
                tables.append((scope, allowed))
            return minimum_cost(actions, tables) == 0

        # Each lone 3 must pay, so two 3s would both pay in silence.
        # Even A's "I can pay" leaves 232, 223 and 133 together.
        # All reports by A alone, up to relabeling, including silence.
        for code in product(range(3), repeat=3):
            self.assertEqual(works(lambda a, b, c: code[a - 1]), len(set(code)) == 3, code)

        # One free public slot with reliable silence. A and C act locally.
        def bell(a, b, c):
            return a == 1 or c == 2

        self.assertTrue(works(bell))
        self.assertTrue(works(bell, schedule=True))
        for a, b, c in worlds:
            self.assertFalse(a == 1 and c == 2)
            # Use the earliest turn, delaying only C on a ring or A on silence.
            ring = bell(a, b, c)
            turns = (4 - a + int(not ring), 4 - b, 4 - c + int(ring))
            self.assertEqual(sorted(turns), [1, 2, 3])

    def test_one_extra_credit_with_and_without_its_receipt(self):
        # New custodians know only their own post-transfer balance and
        # whether they received a marked credit. No old record, public
        # bell or later reports. A choice now is a complete local schedule.
        old = list(permutations((1, 2, 3)))
        gifts = [(b, i) for b in old for i in range(3) if b[i] < 3]

        def works(marked, schedule):
            allowed = dict.fromkeys(permutations((1, 2, 3) if schedule else (1, 0, 0)), 0)
            actions, tables = {}, []
            for balances, recipient in gifts:
                scope = []
                for i, before in enumerate(balances):
                    now = before + (i == recipient)
                    receipt = i == recipient and before in marked
                    key = (i, now, receipt)
                    actions[key] = range(4 - now, 4) if schedule else range(1 + int(now >= 3))
                    scope.append(key)
                tables.append((scope, allowed))
            return minimum_cost(actions, tables) == 0

        for marks in (set(), {1}, {2}, {1, 2}):
            self.assertEqual(works(marks, False), 2 in marks)
            self.assertEqual(works(marks, True), marks == {1, 2})

        # A private receipt restores the old order without reclaiming the
        # credit. Three payments return every local balance to its start.
        for balances, recipient in gifts:
            after = [b + (i == recipient) for i, b in enumerate(balances)]
            turns = [4 - (b - int(i == recipient)) for i, b in enumerate(after)]
            self.assertEqual(sorted(turns), [1, 2, 3])
            current = after.copy()
            for turn in range(1, 4):
                payer = turns.index(turn)
                self.assertGreaterEqual(current[payer], 3)
                current[payer] -= 3
                current = [x + 1 for x in current]
            self.assertEqual(current, after)

        # If the first payer's identity becomes visible, mark only 2->3.
        # The original 3 pays first. Of the other two, a marked 3 pays
        # next, a 1 waits, and two 2s use cyclic order from that payer.
        for balances, recipient in gifts:
            after = [b + (i == recipient) for i, b in enumerate(balances)]
            marked = [i == recipient and n == 3 for i, n in enumerate(after)]
            first, = (i for i, n in enumerate(after) if n == 3 and not marked[i])
            for_second = [marked[i] or (n == 2 and i == (first + 1) % 3)
                          for i, n in enumerate(after)]
            self.assertEqual(sum(for_second), 1)
            for i, n in enumerate(after):
                turn = 1 if i == first else 2 if for_second[i] else 3
                self.assertGreaterEqual(n + turn - 1, 3)

    def test_cheapest_local_choice_can_raise_the_bill(self):
        # Two actual preparations on a chain, both charged once.
        left = ("AB", {(0, 0): 0, (1, 1): 1})
        right = ("BC", {(0, 0): 3, (1, 1): 0})
        actions = dict.fromkeys("ABC", range(2))
        self.assertEqual(minimum_cost(actions, [left]), 0)
        self.assertEqual(minimum_cost(actions, [right]), 0)
        self.assertEqual(minimum_cost({**actions, "B": [0]}, [left, right]), 3)
        self.assertEqual(minimum_cost(actions, [left, right]), 1)

    def test_all_binary_triangle_supports_against_enumeration(self):
        # All 16^3 patterns of allowed rows at fixed asymmetric prices.
        prices = {(0, 0): 1, (0, 1): 2, (1, 0): 0, (1, 1): 4}
        options = [dict(rows) for k in range(5) for rows in combinations(prices.items(), k)]
        actions = dict.fromkeys("ABC", range(2))
        for ab, bc, ca in product(options, repeat=3):
            expected = min((ab[a, b] + bc[b, c] + ca[c, a]
                            for a, b, c in product(range(2), repeat=3)
                            if (a, b) in ab and (b, c) in bc and (c, a) in ca), default=inf)
            tables = [("AB", ab), ("BC", bc), ("CA", ca)]
            self.assertEqual(minimum_cost(actions, tables), expected, tables)
