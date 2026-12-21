import unittest
from collections import Counter
from fractions import Fraction
from itertools import product

import formation
from contact import (BANDS, BITS, BLANK, ZERO, Alternator, Board, Material, abstract,
                     alternate, band, contact, delayed_step, distances, encounter, fair_return,
                     feedback, finite_cell, graph, physical_step, replay_split,
                     score, step)

CORNERS = tuple(Material(*map(Fraction, settings)) for settings in product(
    ("0.32", "0.34"), ("1.07", "1.10"), ("0", "0.125")))


def run(word, start=BLANK, update=step, crossed_at=(), **options):
    pair, log = start, []
    for t, x in enumerate(map(int, word), 1):
        log.append(encounter(pair, x, t in crossed_at))
        pair = update(pair, x, t in crossed_at, **options)
    return pair, log


def crossed_score(pair):
    return sum(encounter(pair, x, True)[2] for x in BITS)


class ContactTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.edges, cls.paths, cls.first = graph()

    def test_local_endpoints(self):
        for level, limits in BANDS.items():
            for z, m, v, used, ok in product(limits, CORNERS, BITS, BITS, (False, True)):
                old = Board((v, v), (z, z))
                charge = contact(old, int(not used), (m, m)).levels[0]
                out, left = feedback(v, charge, ok, m)
                self.assertEqual((out, band(left)), finite_cell(v, level, used, ok))
        # Equality is a switch even though the chosen bands avoid this tie.
        m = Material()
        self.assertEqual(feedback(0, m.threshold, False, m), (1, m.q * m.threshold))

    def test_all_edges_with_varying_materials(self):
        # One representative per state. Settings depend only on time and site.
        real = {BLANK: ZERO}
        for p, children in self.edges.items():
            t = len(self.paths[p])
            settings = [CORNERS[(t + 3 * i) % len(CORNERS)] for i in range(4)]
            materials = (settings[:2], settings[2:])
            for x, expected in enumerate(children):
                result = physical_step(real[p], x, materials=materials)
                self.assertEqual(abstract(result), expected)
                real.setdefault(expected, result)
        self.assertEqual(real.keys(), self.edges.keys())

    def test_reachability_and_persistence(self):
        self.assertEqual(Counter(map(score, self.edges)), {0: 14, 1: 112, 2: 16})
        self.assertEqual(list(self.first.values()), ["010", "1100010", "1111101", "101001101"])
        for p, children in self.edges.items():
            if score(p) == 2:
                self.assertTrue(all(score(q) == 2 for q in children))
        dist = distances(self.edges)
        self.assertEqual(dist.keys(), self.edges.keys())
        self.assertEqual(max(dist.values()), 7)
        self.assertEqual([score(run(w)[0]) for w in ("010", "110", "1100010")], [2, 0, 2])

    def test_fairness_is_insufficient(self):
        loops = [(w, loop) for p, w in self.paths.items()
                 if (loop := fair_return(self.edges, p))]
        self.assertEqual(len(loops), 126)
        self.assertEqual(min(loops, key=lambda t: len(t[0] + t[1])), ("0", "1100"))
        self.assertEqual(min(loops, key=lambda t: len(t[1])), ("011010", "100"))
        for prefix, loop in loops:
            p = run(prefix)[0]
            self.assertEqual(set(loop), {"0", "1"})
            self.assertEqual(run(loop, p)[0], p)
        misses = [loop for p in self.edges
                  if (loop := fair_return(self.edges, p, misses_only=True))]
        self.assertEqual(min(map(len, misses)), 8)
        p, log = run("11001100", ZERO, physical_step)
        self.assertEqual(abstract(p), BLANK)  # exact residuals need not be zero
        self.assertFalse(any(ok for _, _, ok in log))

    def test_replay_information(self):
        words = replay_split(self.edges)
        self.assertEqual(words, ("1010110", "1011000"))
        left, right = [run(w)[1] for w in words]
        self.assertEqual([ok for _, _, ok in left[:-1]], [ok for _, _, ok in right[:-1]])
        self.assertEqual((left[-1][:2], right[-1][:2]), ((1, 1), (1, 0)))
        # Without interventions, adding one's own tool log recovers every job.
        for p in self.edges:
            for x in BITS:
                _, tool, ok = encounter(p, x)
                self.assertEqual(tool ^ (not ok), x)

    def test_intervention_only_at_second_contact(self):
        for word in ("010", "110"):
            _, left = run(word, ZERO, physical_step)
            _, right = run(word, ZERO, physical_step, crossed_at=(2,))
            self.assertEqual([r[1:] for r in left[:2]], [r[1:] for r in right[:2]])
            self.assertEqual((left[1][0], right[1][0]), (0, 1))
            self.assertEqual((left[2][:2], right[2][:2]), ((0, 1), (0, 0)))

    def test_alternation_and_fixed_wiring(self):
        start = (Alternator(),) * 2
        self.assertEqual(score(alternate(start, 1)), 2)
        self.assertEqual(score(step(BLANK, 1)), 1)
        crossed = (1, 2, 3)
        learned, actual = run("010", ZERO, physical_step, crossed)
        rotating, control = run("010", start, alternate, crossed)
        self.assertEqual([r[1:] for r in actual], [(0, True), (0, False), (1, False)])
        self.assertEqual([r[1:] for r in actual], [r[1:] for r in control])
        self.assertEqual([w.table for w in learned], [(1, 0), (0, 1)])
        self.assertEqual((crossed_score(learned), crossed_score(rotating)), (2, 1))
        for table, slot, x in product(product(BITS, repeat=2), BITS, BITS):
            pair = (Alternator(table, slot),) * 2
            self.assertLess(crossed_score(pair), 2)
            a, b = alternate(pair, x, True)
            self.assertEqual(a, b)

    def test_waiting_changes_which_cells_switch(self):
        lower, upper = Fraction(81, 100), Fraction(81, 95)
        for g in (Fraction(1, 3), lower - Fraction(1, 10000), lower,
                  Fraction(9, 11), Fraction(90, 107), upper - Fraction(1, 10000),
                  upper, Fraction(9, 10), Fraction(1)):
            for wire in BITS:
                seq = (1, 2, 3) if wire else ()
                timed, log = run("010", ZERO, delayed_step, seq, g=g)
                self.assertEqual(all(encounter(timed, x, wire)[2] for x in BITS),
                                 lower <= g < upper)
                # Compare against the contact-time coordinates in the proof.
                m = Material(threshold=Fraction(9, 10) / g)
                normalized, other = run("010", ZERO, physical_step, seq,
                                        materials=((m, m),) * 2)
                self.assertEqual(log, other)
                for left, right in zip(timed, normalized, strict=True):
                    self.assertEqual(left.table, right.table)
                    self.assertEqual(left.levels, tuple(z / 3 for z in right.levels))

    def test_relearn_without_reset(self):
        for wire in BITS:
            seq = (1, 2, 3) if wire else tuple(range(4, 9))
            for g in (Fraction(9, 11), Fraction(5, 6), Fraction(90, 107)):
                at, _ = run("010", ZERO, delayed_step, seq, g=g)
                self.assertTrue(all(encounter(at, x, wire)[2] for x in BITS))
                self.assertFalse(any(encounter(at, x, not wire)[2] for x in BITS))
                last, _ = run("01010010", ZERO, delayed_step, seq, g=g)
                self.assertTrue(all(encounter(last, x, not wire)[2] for x in BITS))

            # The exact interval for learning on 010 is not an interval
            # of guaranteed recovery on this particular continuation.
            g = Fraction(341, 400)
            before, _ = run("010", ZERO, delayed_step, seq, g=g)
            self.assertTrue(all(encounter(before, x, wire)[2] for x in BITS))
            end, _ = run("01010010", ZERO, delayed_step, seq, g=g)
            self.assertFalse(all(encounter(end, x, not wire)[2] for x in BITS))

    def test_fixed_wiring_split_with_tool_history(self):
        normal, first = run("010", ZERO, physical_step)
        crossed, second = run("010", ZERO, physical_step, (1, 2, 3))
        self.assertEqual([row[1:] for row in first], [row[1:] for row in second])
        self.assertEqual(encounter(normal, 0), (1, 0, True))
        self.assertEqual(encounter(crossed, 1, True), (1, 1, True))

    def test_controls(self):
        old_hits = [list(formation.explore(p)[1].values()) for p in formation.blank()]
        self.assertEqual(old_hits, [[], ["10"], ["11"], []])
        for side in BITS:
            self.assertEqual(max(map(score, graph(cut=side)[0])), 1)
        states, _, hits = graph(erase_success=True)
        self.assertEqual((len(states), hits), (22, {}))
        for erase, count, shortest in ((False, 127, "01001"), (True, 102, "1100111")):
            states, _, hits = graph(reset=False, erase_success=erase)
            self.assertEqual((len(states), min(hits.values(), key=len)), (count, shortest))
        # Retaining the full charge after a flip both loses and gains paths.
        full = ((Material(q=Fraction(1)),) * 2,) * 2
        for word, expected in (("010", (2, 1)), ("1100111", (0, 2))):
            other, _ = run(word, ZERO, physical_step, materials=full)
            self.assertEqual(abstract(other), run(word, reset=False)[0])
            self.assertEqual((score(run(word)[0]), score(other)), expected)


if __name__ == "__main__":
    unittest.main()
