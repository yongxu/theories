import unittest
from collections import Counter
from itertools import groupby
from dataclasses import replace

from paired import BITS, MODES, blank, copy, follow, other, run, skip


class TestPairs(unittest.TestCase):
    def test_common_history(self):
        plans, revisions = [], []

        def decide(view, note):
            plans.append((view, note))
            return other(view, note)

        def revise(*observed):
            revisions.append(observed)
            return follow(*observed)

        rows = list(run(copy, decide, revise))
        self.assertEqual(len(rows), 48)
        self.assertEqual(len(plans), 8)
        self.assertEqual(len(revisions), len(set(revisions)))
        for key, group in groupby(rows, lambda t: (t.view, t.mode)):
            left, right = group
            self.assertEqual((left.hidden, right.hidden), BITS)
            self.assertEqual((left.note, left.initial, left.probe),
                             (right.note, right.initial, right.probe))
            self.assertEqual(left.reply != right.reply,
                             key[0].reading == "1" and key[1] != "late")

    def test_shortcut(self):
        plain = list(run(blank, other, follow))
        self.assertEqual(plain, [replace(t, note="") for t in run(copy, other, follow)])
        for rows, expected in ((plain, [8, 0, 4]),
                               (list(run(blank, skip, follow)), [4, 4, 4]),
                               (list(run(blank, other, lambda *args: "0")), [4, 4, 4])):
            self.assertTrue(all(t.correct and t.probe == "skip" for t in rows
                                if t.view.reading == "0"))
            scores = Counter(t.mode for t in rows if t.correct and t.view.reading == "1")
            self.assertEqual([scores[m] for m in MODES], expected)

    def test_invalid_actions(self):
        with self.assertRaises(ValueError):
            list(run(blank, lambda v, n: ("1", "C"), follow))
        with self.assertRaises(ValueError):
            list(run(blank, other, lambda *args: "unknown"))
