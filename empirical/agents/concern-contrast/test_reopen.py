"""Exhaustive closure under arbitrary repeats, not a fixed sample of schedules."""
import unittest
from itertools import product

from convention import CASES, EMPTY, State, move, reopen, revised_step, score, step


def closure(start, advance):
    seen = set(start)
    pending = list(seen)
    while pending:
        state = pending.pop()
        for case in CASES:
            after = advance(state, *case)
            if after not in seen:
                seen.add(after)
                pending.append(after)
    return seen


def after_coverage(states):
    # Track which pairs occurred anywhere in this block. Continue even after
    # coverage so that callers need not mark an end at the earliest such time.
    def advance(pair, rule, final):
        state, covered = pair
        return revised_step(state, rule, final), covered | {(rule, final)}

    reached = closure(((s, frozenset()) for s in states), advance)
    return {s for s, covered in reached if len(covered) == len(CASES)}


class ReopenTest(unittest.TestCase):
    def test_from_the_original_dead_end(self):
        # Start at an actual failed history, without resetting either memory.
        s = EMPTY
        for case in CASES:
            s = step(s, *case)
        for case in CASES:
            self.assertEqual(step(s, *case), s)
            self.assertEqual(move(s, *case), (0, False))
        # Either frozen table alone precludes an exact local response.
        for table in product((False, True), repeat=4):
            other = frozenset(c for c, stop in zip(CASES, table, strict=True) if stop)
            self.assertEqual(score(State(s.sender, other)), 2)
        for marks in CASES:
            other = tuple(c._replace(mark=m) for c, m in zip(s.sender, marks, strict=True))
            self.assertEqual(score(State(other, s.payer)), 2)
        self.assert_stable(after_coverage({s}))
        # The distinct mark must actually be visible. Preserve unrelated refusals.
        self.assertEqual(reopen(s.payer, 0), s.payer)
        self.assertEqual(reopen(s.payer | {(1, 0)}, 1), {(1, 0)})

    def assert_stable(self, states):
        self.assertEqual(len(states), 2)
        for end in states:
            self.assertEqual(score(end), 4)
            for case in CASES:
                self.assertEqual(revised_step(end, *case), end)

    def test_three_blocks_are_sufficient_and_two_may_not_be(self):
        old = closure([EMPTY], step)
        self.assertEqual(len(old), 15)
        current = old
        for _ in range(3):
            current = after_coverage(current)
        self.assert_stable(current)

        state = EMPTY
        for case in ((0, 0), (1, 0), (1, 1), (0, 1)) + CASES:
            state = revised_step(state, *case)
        self.assertEqual(score(state), 3)
        self.assertEqual(move(state, 0, 1), (0, True))
        self.assertEqual(score(revised_step(state, 0, 1)), 4)
