import unittest
from itertools import product

from contrast import O, P, task
from meeting import meet
from recipient import replay


class MeetingTest(unittest.TestCase):
    def test_same_scores_and_accounts_as_original_and_reversed_plans(self):
        for final, mark, post in product((P, O), (0, 1), (False, True)):
            original = task["path"]("hold", P, {20, 41}, willing=post, final=final)
            reversed_plan = replay(P, final, 41, post=post, plan=(None, O, P))
            for rule, previous in ((0, original), (1, reversed_plan)):
                row = meet(rule, final, mark, post)
                sent = row.pop("sent")
                self.assertEqual(row, previous)
                self.assertEqual((row["measured"], row["left"]), (57, 21 - int(post)))
                self.assertEqual(row["receipt"], 0 if post else None)
                self.assertEqual(sent[34:39], (0, 1, 0, 1, mark))
                self.assertEqual(row["results"][38], 1)
                for t, (triple, j) in enumerate(zip(task["questions"](), sent, strict=True)):
                    truth = O if t < 19 else P if t <= 38 else final
                    bit = None if t in (20, 41) else task["review"](triple, j, truth)
                    self.assertEqual(row["results"][t], bit, (t, j, rule, final, mark, post))

    def test_fixed_mark_hides_plan_at_payment_and_in_silence(self):
        for final, mark in product((P, O), (0, 1)):
            silent = meet(0, final, mark, False)
            self.assertEqual(silent, meet(1, final, mark, False))
            self.assertEqual(silent["sent"][39:41], (1, 0))
            self.assertEqual(sum(silent["results"][39:41]), 1)
            for rule in (0, 1):
                paid = meet(rule, final, mark, True)
                for field in ("sent", "results"):
                    self.assertEqual(paid[field][:39], silent[field][:39])
                self.assertEqual(paid["sent"][39:41], (rule, rule))
                self.assertEqual(sum(paid["results"][39:41]), 2 if rule == final else 0)

    def test_settlements_are_independent(self):
        row = meet(0, P, 0, True)
        row["results"][38] = 0
        self.assertEqual(meet(0, P, 0, True)["results"][38], 1)
