"""Small arithmetic fixtures. Use timing.py with the original file for the data check."""

from pathlib import Path
from unittest import TestCase

import timing


class TimingTest(TestCase):
    def test_pin_before_xlsx_parsing(self):
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            timing.read_panel(Path(__file__))

    def test_nonnegative_slope_and_constant(self):
        rows = [(0, 4), (1, 1), (2, 4)]
        for model in ("constant", "early"):
            for g in range(3):
                self.assertEqual(timing.predict(rows, g, timing.MODELS[model]), 3)

    def test_leave_one_mouse_out(self):
        rows = [(0, 0), (0, 0), (1, 3), (1, 5), (2, 2), (2, 2)]
        result = timing.scores(rows)
        # Within E the held-out residuals are +/-2. Pooling P and L
        # predicts 4/3 for each P and 2/3 for each L.
        self.assertEqual(result["separate"], 8)
        self.assertAlmostEqual(result["early"], 8 + 4 * (4 / 3)**2)
        self.assertEqual(len(list(timing.deletions(rows))), 6)

    def test_fixed_decay_can_win_after_deletion(self):
        rows = [(0, 0)] * 3 + [(1, 1)] * 3 + [(2, 0.36787944117144233)] * 3
        for subset in timing.deletions(rows):
            result = timing.scores(subset)
            self.assertAlmostEqual(result["decay"], 0)
            self.assertLess(timing.compare(result, "decay"), 0)
        self.assertEqual(timing.compare({"early": 2, "other": 2 - 1e-9}, "other"), 0)

    def test_drop_high_point_reverses_mean(self):
        rows = [(0, 100), (0, 100), (1, 95), (1, 119), (2, 105), (2, 105)]
        self.assertEqual(timing.margins(rows), (7, 7, 2))
        minima = tuple(map(min, zip(*map(timing.margins, timing.deletions(rows)))))
        self.assertEqual(minima, (-5, -5, -10))
