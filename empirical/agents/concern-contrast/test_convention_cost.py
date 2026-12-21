"""Charge the four actual encounters that form a convention, including mistakes."""
import unittest
from collections import Counter
from itertools import permutations

from convention import CASES, EMPTY, Choice, State, move, score, step
from meeting import meet


def bill(rows):
    hits = sum(sum(row["results"][39:41]) for row in rows)
    postage = sum(row["posted"] for row in rows)
    return hits, postage, 2 * hits - postage


def first_round(order, *, number=False):
    state = EMPTY
    if number:
        # Give the sender a numbering rule, using only the first private observation.
        first = order[0][0]
        sender = tuple(Choice(int(rule != first), False) for rule in (0, 1))
        state = State(sender, EMPTY.payer)
    rows = {}
    for case in order:
        rows[case] = meet(*case, *move(state, *case))
        state = step(state, *case, freeze_sender=number)
    return state, rows


class ConventionCostTest(unittest.TestCase):
    def subsequent_round(self, state, *, number=False):
        # A fixed point for every case makes the order of later rounds immaterial.
        for case in CASES:
            self.assertEqual(step(state, *case, freeze_sender=number), state)
        return bill([meet(*case, *move(state, *case)) for case in CASES])

    def test_postage_and_payback(self):
        never, always = (bill([meet(*case, 0, post) for case in CASES])
                         for post in (False, True))
        self.assertEqual((never, always), ((4, 0, 8), (4, 4, 4)))
        directions, missed, locked = Counter(), Counter(), Counter()
        for order in permutations(CASES):
            numbered, rows = first_round(order, number=True)
            marks = tuple(c.mark for c in numbered.sender)
            directions[marks] += 1
            self.assertEqual(marks[order[0][0]], 0)
            self.assertEqual(bill(rows.values()), always)
            self.assertEqual(score(numbered), 4)
            steady = self.subsequent_round(numbered, number=True)
            self.assertEqual(steady, (6, 2, 10))
            self.assertEqual(always[2] + 2 * steady[2], 3 * never[2])
            self.assertGreater(always[2] + 3 * steady[2], 4 * never[2])

            original, rows = first_round(order)
            first = bill(rows.values())
            steady = self.subsequent_round(original)
            if score(original) == 4:
                self.assertEqual((first, steady), ((3, 3, 3), (6, 2, 10)))
                self.assertEqual(tuple(c.mark for c in original.sender), marks)
                other = 1 - order[0][0]
                denied = [case for case in order if not rows[case]["posted"]]
                self.assertEqual(denied, [(other, other)])
                self.assertEqual(rows[other, other]["results"][39:41], [other, 1 - other])
                missed.update(denied)
                self.assertLess(first[2] + 2 * steady[2], 3 * never[2])
                self.assertGreater(first[2] + 3 * steady[2], 4 * never[2])
            else:
                locked[first] += 1
                self.assertEqual(steady, never)
        self.assertEqual(directions, {(0, 1): 12, (1, 0): 12})
        self.assertEqual(missed, {(0, 0): 4, (1, 1): 4})
        self.assertEqual(locked, {(2, 2, 2): 4, (3, 3, 3): 6, (4, 4, 4): 6})
