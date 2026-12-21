import unittest
from collections import Counter
from itertools import permutations

from contrast import O, P
from convention import CASES, EMPTY, Choice, State, move, score, step


def play(order, **freezes):
    state = EMPTY
    for rule, final in order:
        state = step(state, rule, final, **freezes)
    return state


class ConventionTest(unittest.TestCase):
    def test_zero_is_a_letter_even_after_two_misses(self):
        for case in CASES:
            self.assertEqual(move(EMPTY, *case), (0, True))
        bad = step(EMPTY, P, O)
        good = step(EMPTY, P, P)
        self.assertEqual(bad.sender, good.sender)
        self.assertEqual(bad.sender, (Choice(0, True), Choice(0, False)))
        self.assertEqual(good.payer, EMPTY.payer)
        self.assertEqual(bad.payer, {(0, O)})
        # Same refusal, but only the rule that never got a letter switches.
        self.assertEqual(step(bad, P, O), bad)
        changed = step(bad, O, O)
        self.assertEqual(changed.sender, (Choice(0, True), Choice(1, False)))
        self.assertEqual(changed.payer, bad.payer)
        self.assertEqual(move(changed, O, O), (1, True))

    def test_one_round_and_swapped_partners(self):
        counts = Counter(play(order) for order in permutations(CASES))
        winners = {s: n for s, n in counts.items() if score(s) == 4}
        self.assertEqual(sorted(winners.values()), [4, 4])
        self.assertEqual({tuple(c.mark for c in s.sender) for s in winners},
                         {(0, 1), (1, 0)})
        for a, b in permutations(winners):
            self.assertEqual(score(State(a.sender, b.payer)), 0)
        losers = {s: n for s, n in counts.items() if s not in winners}
        locked = State((Choice(0, True), Choice(0, True)), frozenset({(0, P), (0, O)}))
        self.assertEqual(losers, {locked: 16})
        self.assertEqual(score(locked), 2)

    def test_freeze_either_memory_from_the_start(self):
        for order in permutations(CASES):
            sender_fixed = play(order, freeze_sender=True)
            payer_fixed = play(order, freeze_payer=True)
            self.assertEqual(sender_fixed.sender, EMPTY.sender)
            self.assertEqual(payer_fixed.payer, EMPTY.payer)
            for state, post in ((sender_fixed, False), (payer_fixed, True)):
                self.assertEqual(score(state), 2, order)
                for case in CASES:
                    self.assertEqual(move(state, *case), (0, post), order)
