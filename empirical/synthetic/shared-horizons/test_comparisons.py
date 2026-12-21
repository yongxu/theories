"""Finite checks for docs/design/EXPERIENCE-AND-EVIDENCE.zh.md.

Inputs are hypothetical comparisons, permissions and schedules. No column
represents a measured experience. The general scale result is in Lean.
"""
from itertools import product
import unittest


def four_position_preorders():
    nodes = range(4)
    loops = {(i, i) for i in nodes}
    off = sorted(set(product(nodes, repeat=2)) - loops)
    for bits in product((False, True), repeat=len(off)):
        le = loops | {edge for edge, yes in zip(off, bits) if yes}
        if all((i, k) in le for i, j in le for jj, k in le if jj == j):
            yield le


def anchored():
    # Two intermediate labels, below and above the same fixed midpoint.
    for low, high in product(range(1, 5), range(6, 10)):
        yield {0: 0, 3: low, 5: 5, 7: high, 10: 10}


class Comparisons(unittest.TestCase):
    def test_pair_cut_witnesses(self):
        # Binary monotone numberings are a subclass of the Lean test family
        # when no strict comparisons are required. Check every four-node case.
        nodes = range(4)
        seen = 0
        for le in four_position_preorders():
            seen += 1
            cuts = [f for f in product(range(2), repeat=4)
                    if all(f[x] <= f[y] for x, y in le)]
            for a, b, c, d in product(nodes, repeat=4):
                upper = all(f[a] + f[b] <= f[c] + f[d] for f in cuts)
                matched = ((a, c) in le and (b, d) in le or
                           (a, d) in le and (b, c) in le)
                self.assertEqual(upper, matched, (le, a, b, c, d))
        self.assertEqual(seen, 355)

    def test_even_shared_endpoints_and_midpoint_leave_rank_and_drop_open(self):
        # The original labels 7 and 3 are the same for both. No cross-person
        # link except 0, 5, 10. Every personal ordering is strictly preserved.
        cases = list(product(anchored(), repeat=2))
        self.assertEqual(len(cases), 256)
        self.assertEqual({a[7] - b[7] for a, b in cases}, set(range(-3, 4)))
        self.assertEqual({(a[7] - a[3]) - (b[7] - b[3]) for a, b in cases},
                         set(range(-6, 7)))

    def test_order_and_history(self):
        # Number the options: no route, one route, both routes.
        directions = set()
        for middle in (1, 2):
            none, one, both = 0, middle, 3
            self.assertGreater(both - none, one - none)
            directions.add((both - one) - (one - none))
            early, late = (both, none), (none, both)
            self.assertEqual(sum(early), sum(late))
            self.assertNotEqual(early[-1], late[-1])
        self.assertEqual(directions, {-1, 1})

    def test_silencing_the_sound_or_restoring_the_message(self):
        # A voluntary soundtrack in a recorded presentation. Each row states
        # whether the sound remains and whether the words remain inaccessible.
        # A listener and a clean recording task may both require quiet.
        choices = {"original": (1, 1), "pause": (0, 0),
                   "mute": (0, 1), "captions": (1, 0)}
        for target, good in ((0, "mute"), (1, "captions")):
            self.assertGreater(choices["original"][target], choices["pause"][target])
            self.assertEqual([a for a in ("mute", "captions") if not choices[a][target]],
                             [good])

    def test_preserve_both_requests_without_interpersonal_scores(self):
        # Today's boat and tomorrow's, one slot each. A deadline of 0 means
        # tomorrow is too late. The later trip and its transfer must be real.
        def feasible(deadlines, second=True):
            return {first for first in (0, 1)
                    if second and deadlines[1 - first] >= 1 and deadlines[first] >= 0}
        self.assertEqual(feasible((0, 1)), {0})
        self.assertEqual(feasible((1, 0)), {1})
        self.assertEqual(feasible((1, 1)), {0, 1})
        self.assertEqual(feasible((0, 0)), set())
        self.assertEqual(feasible((0, 1), second=False), set())

    def test_renaming_islands_with_their_deadlines(self):
        # On asymmetric profiles, the two unique feasible choices commute
        # with renaming. At a fixed profile neither deterministic choice can.
        profiles = tuple(product((0, 1), repeat=2))
        policies = [dict(zip(profiles, outputs)) for outputs in product((0, 1), repeat=4)]
        possible = [p for p in policies if (p[(0, 1)], p[(1, 0)]) == (0, 1)]
        self.assertEqual(len(possible), 4)
        for p in possible:
            for deadlines in profiles:
                commutes = p[deadlines[::-1]] == 1 - p[deadlines]
                self.assertEqual(commutes, deadlines[0] != deadlines[1])

    def test_preferring_oneself_survives_renaming(self):
        def own_first(deadlines, who):
            return who

        def earlier_first(deadlines, who):
            if deadlines[0] == deadlines[1]:
                return who
            return deadlines.index(min(deadlines))

        for rule in (own_first, earlier_first):
            for dates in product((0, 1), repeat=2):
                for who in (0, 1):
                    self.assertEqual(rule(dates[::-1], 1 - who), 1 - rule(dates, who))
        self.assertEqual([own_first((0, 1), who) for who in (0, 1)], [0, 1])
        self.assertEqual([earlier_first((0, 1), who) for who in (0, 1)], [0, 0])
        self.assertEqual([earlier_first((1, 1), who) for who in (0, 1)], [0, 1])
