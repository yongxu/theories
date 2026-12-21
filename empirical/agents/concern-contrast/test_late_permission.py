"""A fresh permission decision can come after the plan, but before postage."""
from itertools import product
import unittest

from before_postage import CASES, worth
from contrast import P, task
from meeting import meet
from recipient import EARLY, PLANS, QUESTIONS, seen_by_deadline


class LatePermissionTests(unittest.TestCase):
    def test_one_binary_choice_at_payment(self):
        # Both x and the new permission are hidden from the payer. The other
        # party does not know y. Fix all earlier observations, including memory.
        bits = (0, 1)
        tables = list(product(bits, repeat=4))
        best = 0
        for mark, reply in product(tables, repeat=2):
            kept, false_send = 0, False
            for x, permit, y in product(bits, repeat=3):
                seen = mark[2*x + permit]
                post = reply[2*seen + y]
                silent, paid = (meet(x, y, seen, b) for b in bits)
                should = permit and 2 * (paid["hits"] - silent["hits"]) > 1
                self.assertEqual(bool(should), bool(permit and x == y))
                kept += bool(post and should)
                false_send |= bool(post and not should)
            if not false_send:
                best = max(best, kept)
        self.assertEqual(best, 1)

    def test_one_earlier_choice_is_enough_if_x_is_known_then(self):
        for x, permit, y in product((0, 1), repeat=3):
            # Relax just slot 37. The baseline meet() fixes its choice to 1.
            sent = {37: QUESTIONS[37][1+x]}
            sent[38] = QUESTIONS[38][1+permit]
            plan, yes = seen_by_deadline(sent)
            post = yes and plan == y
            row = meet(x, y, permit, post)
            self.assertEqual(row["sent"][37:39], (1, permit))
            # Neither public choice changes a score, invitation, or delivery fee.
            self.assertEqual(task["review"](QUESTIONS[37], x, P), row["results"][37])
            self.assertEqual(row["left"], 21 - int(permit and x == y))
            self.assertEqual(sum(row["results"][39:41]), 1 + int(permit and x == y))

    def test_latest_permitted_choice_in_five_slots(self):
        profiles = {plan: tuple(worth(plan, *case) for case in CASES) for plan in PLANS}
        silent = (False,) * len(CASES)
        active = list(dict.fromkeys(profile for profile in profiles.values() if any(profile)))
        self.assertEqual(len(active), 24)
        # Given h prior bits each usable prefix must still allow refusal.
        def capacity(h):
            return 2**h * (2**(5-h) - 1)
        self.assertEqual([capacity(h) for h in (2, 3, 4)], [28, 24, 16])
        for explicit, h in ((True, 2), (False, 3)):
            possible = active + ([silent] if explicit else [])
            self.assertLessEqual(len(possible), capacity(h))
            self.assertGreater(len(possible), capacity(h+1))
            width = 5-h
            for plan, answers in profiles.items():
                index = possible.index(answers) if answers in possible else None
                prefix, suffix = divmod(index or 0, 2**width - 1)
                sent = {t: QUESTIONS[t][1+int(bit)] for t, bit in
                        zip(EARLY[:h], f"{prefix:0{h}b}", strict=True)}
                for permit in (False, True):
                    tail = suffix + 1 if permit and index is not None else 0
                    late = {t: QUESTIONS[t][1+int(bit)] for t, bit in
                            zip(EARLY[h:], f"{tail:0{width}b}", strict=True)}
                    message = seen_by_deadline({**sent, **late})
                    self.assertTrue(all(task["review"](QUESTIONS[t], b, P) == 1
                                        for t, b in zip(EARLY, message, strict=True)))
                    # Decode from the received bits, with no access to plan or permission.
                    value = int(''.join(map(str, message)), 2)
                    head, rest = divmod(value, 2**width)
                    got = possible[head * (2**width - 1) + rest - 1] if rest else silent
                    if explicit:
                        self.assertEqual(bool(rest), permit)
                    self.assertEqual(got, answers if permit else silent)
