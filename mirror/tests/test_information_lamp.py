"""Reproduce the two-line sampler in the KL paper, sections I, III and IV.

One row is (main line, preview, lamp). Both laws have denominator 32.
Ranking KL requires no floating point: compare exp(32 D) as fractions.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import log
import unittest

from mirror.information import static_value


BITS = (0, 1)
ROWS = tuple(product(BITS, repeat=3))
FOLLOW = (0, 1)
LEFT = (0, 0)


def weights(policy):
    """Return integer weights under P and Q. Line 0 is left, lamp 1 is on."""
    table = {}
    for t, y, z in ROWS:
        forecast = 3 if y == t else 1
        bias = (1 if z != t else -1) if policy[y] == t else 0
        table[t, y, z] = forecast * (2 + bias), forecast * 2
    return table


def group(table, message):
    out = defaultdict(lambda: [0, 0])
    for row, (p, q) in table.items():
        cell = out[message[row]]
        cell[0] += p
        cell[1] += q
    return out


def evidence(table):
    product_of_ratios = Fraction(1)
    for p, q in table.values():
        product_of_ratios *= Fraction(p, q)**p
    return product_of_ratios


def accuracy(table, prior):
    law = {(i, None, r): mass * (prior if i == 0 else 1 - prior) / 32
           for r, pair in table.items() for i, mass in enumerate(pair)}
    return static_value(law, BITS, lambda i, choice: i == choice)


class LampTests(unittest.TestCase):
    def test_handoff_reverses_the_ranking(self):
        lamp = {row: row[2] for row in ROWS}
        left, follow = weights(LEFT), weights(FOLLOW)
        self.assertLess(evidence(left), evidence(follow))
        self.assertEqual(evidence(left)**3, evidence(follow)**2)
        self.assertEqual(group(left, lamp)[1], [20, 16])
        self.assertEqual(evidence(group(follow, lamp)), 1)
        self.assertGreater(evidence(group(left, lamp)), 1)

    def test_cancellation_depends_on_equal_forecast_accuracy(self):
        for left, right, expected in ((8, 8, 32), (6, 6, 32), (8, 7, 33)):
            # Scale the denominator to 64. Each side has 1/2 of the mass.
            lit = sum((correct * (3 if t == 0 else 1) + (8 - correct) * 2)
                      for t, correct in enumerate((left, right)))
            self.assertEqual(lit, expected)

    def test_all_one_bit_encoders_and_priors(self):
        table = weights(FOLLOW)
        plus = group(table, {(t, y, z): t == y and t != z for t, y, z in ROWS})
        minus = group(table, {(t, y, z): t == y and t == z for t, y, z in ROWS})
        self.assertEqual(plus[True], [18, 12])
        self.assertEqual(minus[True], [6, 12])
        self.assertLess(evidence(plus), evidence(minus))
        self.assertAlmostEqual(log(evidence(minus)) / 32, 0.08321, places=5)
        prior = Fraction(3, 7)
        self.assertEqual(accuracy(minus, Fraction(1, 2)), Fraction(19, 32))
        self.assertEqual(accuracy(plus, prior), accuracy(table, prior))
        self.assertEqual(accuracy(plus, prior) - accuracy(minus, prior), Fraction(3, 112))

        optima = []
        for policy in product(BITS, repeat=2):
            law = weights(policy)
            self.assertEqual(tuple(map(sum, zip(*law.values()))), (32, 32))
            self.assertLessEqual(evidence(law), evidence(table))
            for code in product(BITS, repeat=len(ROWS)):
                report = group(law, dict(zip(ROWS, code)))
                score = evidence(report)
                self.assertLessEqual(score, evidence(minus))
                if score == evidence(minus):
                    self.assertEqual(accuracy(report, prior), 1 - prior)
                    optima.append((policy, code))
        self.assertEqual(len(optima), 2)  # Interchanging the two symbols.
