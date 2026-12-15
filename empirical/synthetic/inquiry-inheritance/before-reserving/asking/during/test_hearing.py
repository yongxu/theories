"""Fictional agreements followed by disagreements, no held-out rows."""
import unittest
from fractions import Fraction

from hearing import S, listen
from size import allowance, risk, selective
import numpy as np


def toy(rule, sign, funds=150*S):
    actions = []
    def rows(j):
        if j != len(actions):
            raise ValueError("out of order")
        return (512, 512) if j%4 == 0 else (512, -512)

    def book(j, a):
        actions.append(a)
        return a*(2*S*(1 if j%4==0 else sign)-a)

    report = listen(rule, funds, rows, book)
    return actions, report


class TestHearing(unittest.TestCase):
    def test_silence(self):
        x, a = toy("quiet", -1)
        y, b = toy("quiet", 1)
        self.assertEqual((x, a), (y, b))
        self.assertEqual(a["weight"], .5)
        self.assertEqual(a["exposed"], 0)
        self.assertTrue(all(x[j] == 0 for j in range(256) if j%4))

    def test_probe_is_charged(self):
        x, a = toy("probe", -1)
        y, b = toy("probe", 1)
        self.assertEqual(x[:2], y[:2])
        self.assertEqual(a["first"][:5], [2,512,-512,1,-2049])
        self.assertEqual(b["first"][:5], [2,512,-512,1,2047])
        self.assertLess(x[2], 0)
        self.assertGreater(y[2], 0)
        self.assertEqual(a["probes"], 1)
        self.assertEqual(b["probes"], 1)
        for k in ("tiltOld", "tiltH"):
            self.assertGreater(toy(k, 1)[1]["weight"], .9)
            self.assertLess(toy(k, -1)[1]["weight"], .1)
        self.assertEqual(toy("token", 1)[1]["weight"], .5)

    def test_cannot_afford(self):
        x, a = toy("probe", 1, 0)
        self.assertEqual(set(x), {0})
        self.assertIsNone(a["first"])

    def test_small_batch(self):
        f = np.array([-.9, .1, .5, -.04]*64)
        for room in [0, 1, 7, 100, 12341, 100000, 9999999]:
            a, price = selective(f, room)
            self.assertLessEqual(risk(a), allowance(room))
            self.assertTrue(np.all(a*f >= 0))
            if price:
                self.assertTrue(np.all(a[np.abs(f)<price] == 0))
        self.assertEqual(allowance(1), 3071)
        self.assertEqual(round(Fraction(-3071,2048)), -1)
        self.assertEqual(round(Fraction(-3072,2048)), -2)


if __name__ == "__main__":
    unittest.main()
