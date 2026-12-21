"""Independent checks of the finite example in WEN-FROM-FEW."""
from itertools import combinations, combinations_with_replacement, product
import unittest

if __package__:
    from . import ticket_words as tw
    from .learn import covers
else:
    import ticket_words as tw
    from learn import covers


class TicketWords(unittest.TestCase):
    def test_old_judge_including_order_and_unusable_tickets(self):
        for n in (1, 2, 3):
            for raw in product(range(8), repeat=n):
                t = tuple(map(tw.support, raw))
                for word in tw.WORDS:
                    need = tuple(1 << "ABC".index(c) for c in word)
                    self.assertEqual(tw.can(t, word), covers(raw, need, distinct=True))

    def test_recovery_and_overlap(self):
        self.assertEqual(len(tw.PILES), 120)
        larger = combinations_with_replacement(tuple(map(tw.support, range(1, 8))), 4)
        for t in (*tw.PILES, *larger):
            def ask(w):
                self.assertNotEqual("".join(sorted(w)), "ABC")
                return tw.can(t, w)

            self.assertEqual(tw.recover(ask), tuple(sorted(t)))
            for a, b in combinations("ABC", 2):
                self.assertEqual(tw.share(ask, a, b), any(a in s and b in s for s in t))

    def test_readings(self):
        self.assertEqual([tw.count_readings(lambda w: len(w) <= k)
                          for k in (1, 2, 3)], [8, 37, 120])
        self.assertEqual(tw.count_readings(lambda w: len(set(w)) == len(w)), 16)
        self.assertEqual(tw.count_readings(lambda w: len(set(w)) == 1), 64)

    def test_fixed_and_adaptive(self):
        required = {w for w in tw.PROBES if len(w) == 2 or len(w) == 3 and len(set(w)) == 2}
        self.assertEqual(set(tw.necessary()), required)
        self.assertEqual(tw.plan(tw.ALL)[0], 6)
        for choose in (tw.run, tw.three):
            for pile in tw.PILES:
                seen = []

                def ask(w):
                    seen.append("".join(sorted(w)))
                    return tw.can(pile, w)

                self.assertEqual(choose(ask), tw.can(pile, "ABC"))
                self.assertLessEqual(len(seen), 6)
                self.assertTrue(set(seen) <= required)

    def test_larger_piles_for_the_proved_rule(self):
        for t in combinations_with_replacement(tuple(map(tw.support, range(1, 8))), 4):
            self.assertEqual(tw.three(lambda w: tw.can(t, w)), tw.can(t, "ABC"))
