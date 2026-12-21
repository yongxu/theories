"""Exhaustive closure under arbitrary repeats, not a fixed sample of schedules."""
import unittest
from itertools import product

from convention import CASES, EMPTY, State, move, reopen, revised_step, score, split_collision, step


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
        self.assertEqual(reopen(s.payer | {(1, 0)}), {(1, 0)})
        self.assertEqual(reopen({(0, 0)}), {(0, 0)})

        # Without a change on the other side, a retry can repeat the same losses.
        start = s
        for case in ((0, 0), (1, 1), (0, 1), (1, 0)):
            retry = State(s.sender, reopen(s.payer))
            self.assertEqual(move(retry, *case), (0, True))
            s = step(retry, *case)
        self.assertEqual(s, start)

    def assert_stable(self, states):
        self.assertEqual(len(states), 2)
        for end in states:
            self.assertEqual(score(end), 4)
            for case in CASES:
                self.assertEqual(revised_step(end, *case), end)

    def test_two_blocks_are_sufficient_and_one_may_not_be(self):
        old = closure([EMPTY], step)
        self.assertEqual(len(old), 15)
        self.assert_stable(after_coverage(after_coverage(old)))
        state = EMPTY
        for case in CASES:
            state = revised_step(state, *case)
        self.assertEqual(state.payer, frozenset())
        self.assertEqual(score(state), 2)

    def test_waiting_for_mark_one_can_cost_an_extra_block(self):
        # Replay the same two blocks with the earlier version of the payer.
        delayed = immediate = EMPTY
        for case in ((0, 0), (1, 0), (1, 1), (0, 1)) + CASES:
            immediate = revised_step(immediate, *case)
            sender = split_collision(delayed.sender, case[0])
            payer = delayed.payer
            if sender[case[0]].mark == 1:
                payer = reopen(payer)
            delayed = step(State(sender, payer), *case)
        self.assertEqual(score(immediate), 4)
        self.assertEqual(score(delayed), 3)
        self.assertEqual(move(delayed, 0, 1), (0, True))
        self.assertEqual(score(revised_step(delayed, 0, 1)), 4)
