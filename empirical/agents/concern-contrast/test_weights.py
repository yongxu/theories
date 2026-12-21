"""How much of one five-bit report is needed after a change of valuation?"""
import unittest
from collections import defaultdict
from fractions import Fraction

from before_postage import CASES, gain, worth
from recipient import EARLY, PLANS, QUESTIONS, seen_by_deadline


def decisions(plan, weight):
    return tuple(weight * gain(plan, letter, final, lost) > cost
                 for letter, final, lost, cost in CASES)


class WeightTest(unittest.TestCase):
    def test_thresholds_and_minimum_bits(self):
        thresholds = set()
        for plan in PLANS:
            for letter, final, lost, cost in CASES:
                extra = gain(plan, letter, final, lost)
                if extra > 0:
                    thresholds.add(Fraction(cost, extra))
            self.assertEqual(decisions(plan, 2), tuple(worth(plan, *case) for case in CASES))
        self.assertEqual(thresholds, {Fraction(1, 2), 1, 2})
        # Strict comparison puts each threshold in the interval to its left.
        tables = [tuple(decisions(plan, w) for plan in PLANS)
                  for w in (0, Fraction(1, 2), 1, 2, 3)]
        self.assertEqual(tables[0], tables[1])
        self.assertEqual(len(set(tables)), 4)
        counts = [len(set(table)) for table in tables[1:]]
        self.assertEqual(counts, [1, 7, 25, 25])
        self.assertEqual([(n - 1).bit_length() for n in counts], [0, 3, 5, 5])

    def test_one_code_for_early_and_late_decisions(self):
        groups = defaultdict(lambda: defaultdict(list))
        for plan in PLANS:
            fine = (decisions(plan, 2), decisions(plan, 3))
            groups[decisions(plan, 1)][fine].append(plan)
        sizes = sorted(len(group) for group in groups.values())
        self.assertEqual(sizes, [1, 1, 2, 2, 2, 2, 15])
        # Each prefix serves one coarse class, with four or two suffixes.
        self.assertEqual(sum((n + 3) // 4 for n in sizes), 10)  # only 8 prefixes
        self.assertEqual(sum((n + 1) // 2 for n in sizes), 14)

        # Pair fine classes within each group. Send the prefix then a selector.
        early, full, codes = {}, {}, {}
        for coarse, group in groups.items():
            for i, (fine, plans) in enumerate(group.items()):
                if i % 2 == 0:
                    prefix = f"{len(early):04b}"
                    early[prefix] = coarse
                code = prefix + str(i % 2)
                full[code] = fine
                for plan in plans:
                    codes[plan] = code
        self.assertEqual((len(early), len(full)), (14, 25))
        # Independent permission by bit 3. One refusal prefix of length 2
        # would leave just 24 codes, too few for 25 distinct allowed policies.
        self.assertLess(32 - 8, len(full))
        for plan in PLANS:
            for permit in (True, False):
                code = codes[plan] if permit else '11100'
                sent = {t: QUESTIONS[t][1 + int(bit)]
                        for t, bit in zip(EARLY, code, strict=True)}
                def read(n):
                    prefix = {t: sent[t] for t in EARLY[:n]}
                    return ''.join(map(str, seen_by_deadline(prefix)))
                self.assertEqual(read(3) != '111', permit)
                if permit:
                    self.assertEqual(early[read(4)], decisions(plan, 1))
                    self.assertEqual(full[read(5)], (decisions(plan, 2), decisions(plan, 3)))

        # If every permitted plan must be restored, the three constant plans
        # no longer share one code. Fifteen 4-bit prefixes plus two for refusal.
        sizes = [sum(map(len, group.values())) for group in groups.values()]
        self.assertEqual(sorted(sizes), [1, 1, 2, 2, 2, 2, 17])
        self.assertEqual(sum((n + 1) // 2 for n in sizes) + 2, 17)
