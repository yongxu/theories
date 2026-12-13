"""Hand-constructed words and outcomes only. No study inputs."""

import json
import math
import unittest

from heir import compile_word, review, text


def word(*ops):
    return json.dumps([1, ops], separators=(",", ":")).encode("ascii")


BASE = [0.0] * 40
ZERO = word([4, 0])


class Reading(unittest.TestCase):
    def test_two_sources_product_and_learned_threshold(self):
        left = [0, 0, 512, 512, *([0] * 15)]
        right = [0, 16, 768, *([0] * 15), -1024]
        signal = word(left, right, [2, 0, 1], [1, 39], [3, 2, 3, -512],
                      [4, 128, 0, 256, 4, -2048])
        f = compile_word(signal)
        x = BASE.copy()
        x[0], x[31], x[39] = 1.5, 2, -0.5
        a, b = 0.5 * math.tanh(0.75), 0.75 * math.tanh(-2)
        self.assertAlmostEqual(f(x), 0.125 + a / 4 - 2 * a * b)
        x[39] = math.nextafter(-0.5, math.inf)
        self.assertAlmostEqual(f(x), 0.125 + a / 4 + 2 * a * b)
        self.assertEqual(f(BASE), 0.125)
        rendered = text(signal)
        for token in ["x[0]", "x[31]", "x[39]", "v0 × v1", "v3 ≤ -512/1024",
                      "−v2", "(-2048/1024) × v4", "p = v5", "(1+p)/2"]:
            self.assertIn(token, rendered)

    def test_clamp_and_shared_operands(self):
        f = compile_word(word([1, 0], [4, 0, 0, 1024], [2, 1, 1], [4, 0, 2, -512]))
        self.assertEqual(f([-8] + BASE[1:]), -0.5)
        self.assertEqual(f([8] + BASE[1:]), -0.5)
        self.assertEqual(f([0.5] + BASE[1:]), -0.125)
        self.assertEqual(compile_word(word([4, -32767]))(BASE), -1)

    def test_invalid_bytes_or_nodes(self):
        bad = [
            "", 3, b"", b"\xff", b" " + ZERO, ZERO + b"\n", ZERO * 2,
            b"[1,[[4,-0]]]", b"[1,[[4,00]]]", b"[1,[[4,0.0]]]",
            b"[" * 1024 + b"]" * 1024, b"[true,[[4,0]]]", b"[2,[[4,0]]]",
            b"[1,0]", b"[1,[2]]", b"[1,[[4,42]]];x", b"[1,[[4,1e2]]]",
            b"[1,[[4,1024]],0]", word(), word([]), word([4, False]),
            word([4, [1]]), word([9]), word([4]), word([4, 0, 0]), word([4, 32768]),
            word([1, 40], [4, 1, 0, 512]), word([1, -1], [4, 1, 0, 1]),
            word([0, 1, 1024] + [0] * 16), word([0, 0, 1025] + [0] * 16),
            word([0, 16, -1] + [0] * 16), word([0, 0, 1] + [0] * 15),
            word([0, 0, 1024] + [0] * 15 + [-32768]),
            word([1, 0]), word([1, 0], [2, 0, 0]), word([1, 0], [3, 0, 0, 0]),
            word([4, 0, 0, 1]), word([1, 0], [4, 0, -1, 1]),
            word([1, 0], [2, 2, 0], [4, 0, 1, 1]),
            word([1, 0], [3, 0, 1, 0], [4, 0, 1, 1]),
            word([1, 0], [4, 0] + [0, 1] * 9), word([1, 0], [4, 0]),
            word([4, 0], *([4, 0, i, 1] for i in range(32))),
        ]
        for wire in bad:
            with self.subTest(wire=wire):
                for call in (compile_word, text, lambda w: review(w, [], [])):
                    with self.assertRaises(ValueError):
                        call(wire)

    def test_invalid_inputs_and_nonfinite_intermediates(self):
        f = compile_word(ZERO)
        for x in (BASE[1:], BASE + [0], None, [True], [math.inf], [-math.inf],
                  [math.nan], [10 ** 400], ["1"], [None]):
            if isinstance(x, list) and len(x) == 1:
                x = BASE[:-1] + x
            with self.assertRaises(ValueError):
                f(x)
        huge = [1e308] + BASE[1:]
        for w in (word([0, 0, 1, 2048] + [0] * 15),
                  word([1, 0], [2, 0, 0], [4, 0, 1, 0]),
                  word([1, 0], [4, 0, 0, 2048])):
            with self.assertRaises(ValueError):
                compile_word(w)(huge)


class Review(unittest.TestCase):
    def test_decisions_and_ties(self):
        positive, negative = word([4, 1024]), word([4, -1024])
        cases = [
            (positive, [], positive, "keep"),
            (positive, [1] * 48, positive, "keep"),
            (positive, [-1] * 64, negative, "reverse"),
            (positive, [1, -1], ZERO, "retire"),
            (positive, [1, 1, 1, -1], positive, "keep"),
            (positive, [-1, -1, -1, 1], ZERO, "retire"),
            (ZERO, [1, -1, 1], ZERO, "keep"),
        ]
        for w, ys, expected, decision in cases:
            self.assertEqual(review(w, [BASE] * len(ys), ys), (expected, decision))
        for ys in ([], [-1, 1], [True], [0], [1.0], [2], ["1"]):
            with self.assertRaises(ValueError):
                review(positive, [BASE], ys)

    def test_opposite_works_on_unseen_contexts(self):
        inputs = [[1.0] * 40, [-1.0] * 40]
        for w in (word([0, 0, 1024] + [1024] * 16),
                  word([1, 0], [1, 2], [4, 80, 0, 2000, 1, -120])):
            new, action = review(w, inputs, [-1, 1])
            self.assertEqual(action, "reverse")
            for x in inputs + [BASE, [0.02] * 40, [-0.04] * 40]:
                self.assertEqual(compile_word(new)(x), -compile_word(w)(x))

    def test_byte_limit_also_applies_to_new_word(self):
        chain = [[4, 1024]] + [[4, 1024] + [i, 1] * 8 for i in range(30)]
        chain.append([4, 0, 30, 1024])
        remaining = 2048 - len(word(*chain))
        for op in chain[1:-1]:
            for j in range(3, 18, 2):
                extra = min(remaining, 4)
                op[j] = 10 ** extra
                remaining -= extra
        w = word(*chain)
        self.assertEqual(len(w), 2048)
        self.assertEqual(compile_word(w)(BASE), 1)
        self.assertEqual(review(w, [BASE], [-1]), (ZERO, "retire"))
        chain[-1][-1] = -1024
        with self.assertRaises(ValueError):
            compile_word(word(*chain))


if __name__ == "__main__":
    unittest.main()
