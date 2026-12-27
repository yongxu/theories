"""Finite replays of INFORMATION-AND-TIME §§2,4, THE-SECOND-QUESTION §5 and WORDS."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import fsum, log, log2
import unittest

from mirror.information import controlled_value, online_value, static_value, total_variation


BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
HALF = Fraction(1, 2)


def reports(x, r, e):
    """Given the field x, draw site u, preview t and noisy reading y."""
    return {
        (t, (u, y)): HALF * (r if t == u else 1 - r) * (1 - e if x[u] == y else e)
        for t, u, y in product(BITS, repeat=3)
    }


def preview(r, e):
    return {(x, t, later): p / 4 for x in PAIRS for (t, later), p in reports(x, r, e).items()}


def translate(records, s, r, *, online):
    """The same translator must work in every field. It receives no x."""
    out = defaultdict(Fraction)
    for (t, (u, y)), p in records.items():
        if online:
            # Emit t unchanged. Only on a mismatch can we redirect and toss a coin.
            redirect = (r - s) / (1 - s) if u != t else 0
            out[t, (u, y)] += p * (1 - redirect)
            for bit in BITS:
                out[t, (t, bit)] += p * redirect / 2
        else:
            # With hindsight even the first output can use u.
            out[u, (u, y)] += p * r
            out[1 - u, (u, y)] += p * (1 - r)
    return out


def correct(x, site, guess):
    return x[site] == guess


class PreviewTests(unittest.TestCase):
    def test_static_tie_but_online_gap(self):
        for r, expected in ((HALF, Fraction(7, 10)), (1, Fraction(9, 10))):
            law = preview(r, Fraction(1, 10))
            for early, value in ((True, HALF), (False, Fraction(9, 10))):
                score = static_value(law, PAIRS, lambda x, b: correct(x, *b), early=early)
                self.assertEqual(score, value)
            self.assertEqual(online_value(law, BITS, BITS, correct), expected)

    def test_online_tv_upper_bound_matches_decision_lower_bound(self):
        for s, r, e in ((HALF, 1, Fraction(1, 10)),
                        (Fraction(2, 3), Fraction(4, 5), Fraction(1, 6))):
            weak = online_value(preview(s, e), BITS, BITS, correct)
            strong = online_value(preview(r, e), BITS, BITS, correct)
            # A [0,1] payoff gap lower-bounds the worst conditional TV.
            self.assertEqual(strong - weak, (r - s) * (HALF - e))
            for x in PAIRS:
                source, target = reports(x, s, e), reports(x, r, e)
                for records in (source, target):
                    self.assertEqual(sum(p for (t, _), p in records.items() if t == 0), HALF)
                timely = translate(source, s, r, online=True)
                late = translate(source, s, r, online=False)
                self.assertEqual(total_variation(timely, target), strong - weak)
                self.assertEqual(total_variation(late, target), 0)
                self.assertEqual(total_variation(translate(target, r, s, online=False), source), 0)

    def test_free_reassignment_erases_the_gap(self):
        e = Fraction(1, 10)
        for r, cost in product((HALF, 1), (0, Fraction(1, 5), 1)):
            def net(x, a, b):
                return correct(x, *b) - cost * (a != b[0])

            self.assertEqual(online_value(preview(r, e), BITS, PAIRS, net),
                             1 - e - (1 - r) * min(cost, HALF - e))


def lamp_trials(after_one):
    """OneName. List the sources that light the second probe after receiving 1."""
    law = {}
    for x, t, y in product("RDHP", BITS, BITS):
        first = x in "RD"  # A
        second = x in (after_one if t else "RDH")  # branch on received t, use V after 0
        # Uniform source, two independent flips of probability 1/4 each.
        law[x, t, y] = Fraction((3 if first == t else 1) * (3 if second == y else 1), 64)
    return law


def information_terms(law):
    """Mass and likelihood ratio for each atom under the uniform four-source prior."""
    reports = defaultdict(Fraction)
    for (_, t, y), p in law.items():
        reports[t, y] += p
    return sorted((p, 4 * p / reports[t, y]) for (_, t, y), p in law.items())


def observe(paths, lamps):
    """At each tick report which monitored lamp is lit, or None if all are dark."""
    records = defaultdict(Fraction)
    for path, mass in paths.items():
        records[tuple(j if j in lamps else None for j in path)] += mass
    return records


class LampTests(unittest.TestCase):
    def test_equal_information_opposite_questions(self):
        first, second = lamp_trials("R"), lamp_trials("RHP")  # Z and inverted U
        terms = information_terms(first)
        self.assertEqual(terms, information_terms(second))
        bits = fsum(p * log2(ratio) for p, ratio in terms)
        self.assertAlmostEqual(bits, 0.36614, places=5)
        for law, r, d in ((first, 13, 12), (second, 12, 13)):
            self.assertEqual(static_value(law, "RDHP", lambda x, b: x == b), Fraction(9, 16))
            same = static_value(law, BITS, lambda x, b: (x in "RP") == b)
            self.assertEqual(same, Fraction(11, 16))
            is_r = static_value(law, BITS, lambda x, b: (x == "R") == b)
            is_d = static_value(law, BITS, lambda x, b: (x == "D") == b)
            self.assertEqual((is_r, is_d), (Fraction(r, 16), Fraction(d, 16)))

    def test_time_reversal_one_lamp_loses_direction_two_keep_it(self):
        for p in (Fraction(1, 10), HALF, Fraction(9, 10)):
            paths = {(j,): Fraction(1, 3) for j in range(3)}
            for steps in range(1, 5):
                paths = {
                    path + ((path[-1] + step) % 3,): mass * chance
                    for path, mass in paths.items() for step, chance in ((1, p), (-1, 1 - p))
                }
                reverse = {path[::-1]: mass for path, mass in paths.items()}
                gap = total_variation(paths, reverse)
                self.assertEqual(gap == 0, p == HALF)
                nats = fsum(m * log(m / reverse[path]) for path, m in paths.items())
                self.assertAlmostEqual(nats, steps * (2 * p - 1) * log(p / (1 - p)))
                for lamps, expected in (((0,), 0), ((1,), 0), ((0, 1), gap)):
                    observed = total_variation(observe(paths, lamps), observe(reverse, lamps))
                    self.assertEqual(observed, expected)


def words(k, save):
    """ThreeWords.forecastTable for the later vertical outcome z."""
    law = defaultdict(Fraction)
    for word, raw, direction in (("甲", "横+", 0), ("乙", "横-", 0),
                                 ("丙", "纵+", 1), ("丙", "纵-", -1)):
        positive = HALF + direction * k**2 * Fraction(1, 5)
        for z in BITS:
            law[z, word, raw if save else None] += (positive if z else 1 - positive) / 4
    return law


def storage_laws():
    """A common fair prior on k, one intervention for each storage action."""
    return {
        save: {(k, word, (z, raw)): p / 2
               for k in BITS for (z, word, raw), p in words(k, save).items()}
        for save in (False, True)
    }


class HandoffTests(unittest.TestCase):
    def test_same_old_log_opposite_decisions_about_splitting(self):
        self.assertEqual(words(0, False), words(1, False))
        for k in (0, HALF, 1):
            law = words(k, True)
            old = static_value(law, BITS, lambda z, b: z == b, early=True)
            split = static_value(law, BITS, lambda z, b: z == b)
            self.assertEqual(old, HALF)
            self.assertEqual(split - old, k**2 * Fraction(1, 10))
            self.assertEqual(split - old > Fraction(1, 20), k == 1)

    def test_saving_only_at_the_ambiguous_word(self):
        # New assumption. A keeper chooses after seeing the word. The successor
        # sees the word, that decision, z and any saved reading. Guess k with
        # equal priors. These are expected scores, not bits or KL divergences.
        laws = storage_laws()
        self.assertEqual(static_value(laws[False], BITS, lambda k, b: k == b), HALF)
        self.assertEqual(static_value(laws[True], BITS, lambda k, b: k == b), Fraction(11, 20))

        # This storage charge is separate from the price of splitting the word.
        fee = Fraction(1, 20)

        def net(k, save, b):
            return (k == b) - fee * save

        for save, law in laws.items():
            self.assertEqual(controlled_value({save: law}, BITS, net), HALF)
        selective = {(k, t, y): p for save, law in laws.items()
                     for (k, t, y), p in law.items() if save == (t == "丙")}
        hit = static_value(selective, BITS, lambda k, b: k == b)
        saved = sum(p for (_, t, _), p in selective.items() if t == "丙")
        self.assertEqual(hit, Fraction(11, 20))
        self.assertEqual(saved, HALF)
        optimum = controlled_value(laws, BITS, net)
        self.assertEqual(optimum, hit - fee * saved)
        self.assertEqual(optimum, Fraction(21, 40))

    def test_storage_value_depends_on_the_later_decision(self):
        # Back to WORDS. The successor now makes one binding split decision
        # for n fresh uses with the same k. No intervening chance to revise it.
        laws = storage_laws()
        fee = Fraction(1, 20)
        for n in (1, 10, 11):
            def net(k, save, split):
                return n * (HALF + split * (k**2 * Fraction(1, 10) - fee)) - fee * save

            only_at_c = {(k, word, y): p for save, law in laws.items()
                         for (k, word, y), p in law.items() if save == (word == "丙")}
            # On this fixed policy the action is determined by the visible word.
            value = static_value(only_at_c, BITS, lambda k, split: net(k, False, split)) - fee / 2
            self.assertEqual(value, n * HALF + Fraction(n - 10, 400))
            self.assertEqual(controlled_value({False: laws[False]}, BITS, net), n * HALF)
            self.assertEqual(controlled_value(laws, BITS, net), max(value, n * HALF))

    def test_interventions_cannot_reassign_the_past(self):
        a = {(0, 0, None): HALF, (1, 1, None): HALF}
        b = {(0, 1, None): HALF, (1, 0, None): HALF}
        with self.assertRaisesRegex(ValueError, "marginal"):
            controlled_value({0: a, 1: b}, BITS, lambda x, a, b: x == b)

    def test_probability_and_payoff_checks(self):
        self.assertEqual(total_variation({0: 1}, {1: 1}), 1)
        for invalid in ({}, {0: 2, 1: -1}, {0: HALF}):
            with self.assertRaises(ValueError):
                total_variation(invalid, {0: 1})
        with self.assertRaises(TypeError):
            total_variation({0: "1"}, {0: 1})
        with self.assertRaises(TypeError):
            total_variation({0: True}, {1: 1})
        law = {(0, None, None): 1}
        with self.assertRaises(TypeError):
            static_value({(0, None, None): True}, BITS, lambda x, b: x == b)
        with self.assertRaises(TypeError):
            static_value(law, BITS, lambda x, b: "1")
        with self.assertRaises(ValueError):
            online_value(law, (), BITS, correct)
        with self.assertRaises(ValueError):
            static_value(law, (), lambda x, b: 1)
        self.assertEqual(static_value(law, BITS, lambda x, b: b - 2), -1)
