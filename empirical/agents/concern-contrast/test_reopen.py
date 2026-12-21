"""Exhaustive closure under arbitrary repeats, not a fixed sample of schedules."""
import unittest
from itertools import permutations, product

from meeting import meet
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
    def test_last_receipt_selects_a_code_whenever_the_sender_can_repair(self):
        # Keep one bit, initialized arbitrarily. The payer continues learning,
        # never reopening a closed cell. No private final is read by the sender.
        def advance(pair, rule, final):
            state, last = pair
            mark, post = move(state, rule, final)
            got = meet(rule, final, mark, post)["receipt"] is not None
            return step(state, rule, final), rule if mark == 0 and got else last

        histories = closure([(EMPTY, 0), (EMPTY, 1)], advance)
        self.assertEqual(len(histories), 18)
        for state, last in histories:
            possible = set()
            for code in CASES:  # Includes both constant tables.
                sender = tuple(c._replace(mark=m) for c, m in zip(state.sender, code))
                outcomes = set()
                for order in permutations(CASES):
                    current = State(sender, state.payer)
                    for case in order:
                        current = step(current, *case, freeze_sender=True)
                    outcomes.add(score(current))
                if outcomes == {4}:
                    possible.add(code)
            self.assertEqual(bool(possible), not {(0, 0), (0, 1)} <= state.payer)
            if possible:
                self.assertIn((last, 1 - last), possible)

    def test_equal_suffixes_require_opposite_repairs(self):
        def prefix(cases):
            state = EMPTY
            receipts = []
            for rule, final in cases:
                mark, post = move(state, rule, final)
                receipts.append(meet(rule, final, mark, post)["receipt"])
                state = step(state, rule, final)
            return state, receipts

        # The tempting prefix 01,11 has a refusal, not two receipts.
        self.assertEqual(prefix(((0, 1), (1, 1)))[1], [0, None])
        a, ra = prefix(((0, 0), (1, 0)))
        b, rb = prefix(((1, 1), (0, 1)))
        # 10,01 instead closes both, indistinguishable to the sender from B.
        both, also = prefix(((1, 0), (0, 1)))
        self.assertEqual(also, rb)
        self.assertEqual(both.sender, b.sender)
        self.assertEqual(both.payer, {(0, 0), (0, 1)})
        self.assertEqual(ra, rb)
        self.assertEqual(ra, [0, 0])
        self.assertEqual(a.sender, b.sender)
        self.assertEqual((a.payer, b.payer), ({(0, 0)}, {(0, 1)}))
        # Each repeat gives the sender rule 0, mark 0 and silence. Neither
        # state changes, so the common observed suffix can be arbitrarily long.
        for state, final in ((a, 0), (b, 1)):
            self.assertEqual(move(state, 0, final), (0, False))
            self.assertEqual(step(state, 0, final), state)

        # Even a probe before fixing the table can use up the last chance.
        # At 01, mark zero seals both zero cells in A. Mark one seals the
        # remaining way to post at final one in B. Neither permits a bijection.
        for state, mark, blocked in ((a, 0, {(0, 0), (0, 1)}),
                                     (b, 1, {(0, 1), (1, 1)})):
            probe = (state.sender[0]._replace(mark=mark), state.sender[1])
            after = step(State(probe, state.payer), 0, 1, freeze_sender=True)
            self.assertEqual(after.payer, blocked)
            for code in CASES:
                table = tuple(c._replace(mark=m) for c, m in zip(probe, code))
                self.assertTrue(any((table[x].mark, x) in blocked for x in (0, 1))
                                or code[0] == code[1])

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
