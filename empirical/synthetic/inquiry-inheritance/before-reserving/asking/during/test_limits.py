"""Check the accounting in the retrospective, without drawing any new outcomes."""
from fractions import Fraction
import json
from pathlib import Path
import unittest

from opportunity import ceiling, smallest, floor_for, FEE, READY, S, LIMIT
from self_check import under, Missing
from size import allowance


class TestLimits(unittest.TestCase):
    def test_postings_only(self):
        post = under([(0, 0), (-4, -4*(2048+4))])
        self.assertEqual(post(0, 0), 0)
        with self.assertRaises(Missing) as err:
            post(0, -1)
        self.assertEqual(err.exception.row, 1)
        self.assertEqual(post(1, 7), 7*(2048-7))

    def test_rounding(self):
        for start in (0, 1, FEE-1, FEE, FEE+1, READY):
            for goal in (FEE, READY):
                edge = floor_for(start, goal)
                for b in (edge-1, edge):
                    end = start+round(Fraction(b-allowance(start), 2*S))
                    self.assertEqual(end >= goal, b == edge)

    def test_last_two(self):
        # Enumerate the admissible alignments for the first row. Exhaust
        # both rows for small balances, and the last row at the cap.
        for b, n in [(0, 2), (8*2049-1, 2), (8*2049, 2), (150000, 2),
                     (LIMIT-1, 1), (LIMIT, 1), (LIMIT+1, 1)]:
            ends = {}
            for a in range(S+1):
                if 8*a*(2048+a) > b:
                    break
                after = b+a*(2048-a)
                ends[a] = after if n == 1 else max(
                    after+x*(2048-x) for x in range(S+1) if 8*x*(2048+x) <= after)
            best = max(ends.values())
            self.assertEqual(ceiling(b, n), best)
            for due in (b, (b+best)//2, best-1, best, best+1):
                first = next((a for a, end in ends.items() if end >= due), None)
                self.assertEqual(smallest(b, n, due), first)

    def test_fee_and_next_day(self):
        def rows(money):
            b = allowance(money)
            for i in range(256):
                if b < 8*2049:
                    return i
                b -= 2049
            return 256
        self.assertEqual([rows(m) for m in (0, 262, 263)], [0, 255, 256])
        archive = json.loads(Path(__file__).with_name("late.json").read_text())
        extra = [p["fee"]["end"] for p in archive["affected"].values()
                 if p["reader"]["end"] < FEE <= p["fee"]["end"]]
        self.assertEqual(extra, [FEE]*16)
        ab = archive["examples"]["AB"]
        self.assertEqual(ab["balances"]["reader"][246:248], [36419, 36532])
        self.assertEqual(ab["priorBest"], 36419+10*512)
        self.assertEqual(ab["remainingBest"], 36532+9*512)
        self.assertEqual(ab["balances"]["fee"][:247], ab["balances"]["reader"][:247])
        self.assertEqual(ab["balances"]["fee"][247]+9*512, FEE)
        self.assertEqual(ab["data"]["fee"]["ceiling"]["less"], FEE-1)
        self.assertEqual(ab["balances"]["fit95"][246], 40320)
        self.assertEqual(ab["limits"][str(FEE)], [None, 247, 252, None])
