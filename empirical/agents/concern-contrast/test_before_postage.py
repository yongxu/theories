import unittest
from collections import Counter, defaultdict
from itertools import product

from before_postage import CASES, CODES, RULES, decide, difference, gain, worth
from contrast import O, P, TAIL, experience, learn, old_gain, task
from recipient import EARLY, PLANS, QUESTIONS, announcement, replay, seen_by_deadline

ONE_LATE = (34, 35, 36, 37, 41)
TWO_LATE = (34, 35, 36, 41, 42)
NOP = (None, O, P)


class BeforePostageTest(unittest.TestCase):
    def test_same_hits_different_observations(self):
        for t, rule, j in product((*EARLY, 41, 42), (P, O), (0, 1)):
            triple = QUESTIONS[t]
            self.assertNotEqual(triple[1], triple[2])
            self.assertEqual(task["review"](triple, j, rule), 1)
        self.assertEqual(len(set(CODES.values())), 27)
        original = tuple(task["choose"](t, task["predictions"](QUESTIONS[t]), None)
                         for t in EARLY)
        self.assertEqual(original, (0, 1, 0, 1, 0))
        self.assertEqual(CODES[NOP], (0, 0, 1, 1, 1))
        self.assertEqual(CODES[None, P, O], (0, 0, 1, 0, 1))
        with self.assertRaises(ValueError):
            decide((1, 1, 1, 1, 1), P, O, 39, 1)
        with self.assertRaises(ValueError):
            announcement(NOP, (34, 35, 36, 37, 39))

    def test_one_choice_two_deadlines(self):
        first, second = (P, O, 39, 1), (O, P, 40, 1)
        for slots, expected in ((EARLY, (True, True)), (ONE_LATE, (True, None)),
                                (TWO_LATE, (None, None))):
            seen = seen_by_deadline(announcement(NOP, slots))
            self.assertEqual((decide(seen, *first), decide(seen, *second)), expected)
            for pay, hits, funds in ((False, 55, 21), (True, 56, 20)):
                row = replay(P, O, 39, post=pay, plan=NOP, slots=slots)
                self.assertEqual(row["results"][34:39], [1] * 5)
                self.assertEqual((row["hits"], row["left"]), (hits, funds))
        # Plans that agree up to the deadline but require different decisions.
        for slots, other, case in ((TWO_LATE, (None, P, O), first),
                                   (ONE_LATE, (None, O, None), second)):
            self.assertEqual(seen_by_deadline(announcement(NOP, slots)),
                             seen_by_deadline(announcement(other, slots)))
            self.assertTrue(worth(NOP, *case))
            self.assertFalse(worth(other, *case))

    def test_same_paid_path_opposite_effect(self):
        def paths(silent):
            return [replay(P, P, 41, post=post, plan=(silent, None, P))
                    for post in (False, True)]
        keep_a, pay_a = paths(O)
        keep_b, pay_b = paths(P)
        self.assertEqual(pay_a, pay_b)  # scores and accounts, not the candidate identities
        self.assertEqual(pay_a["hits"] - keep_a["hits"], 1)
        self.assertEqual(pay_b["hits"] - keep_b["hits"], -1)

    def test_all_decisions_against_the_full_paths(self):
        memory = learn(experience())
        classes = defaultdict(list)
        wrong = Counter()
        for plan in PLANS:
            choices = []
            for letter, final, lost, cost in CASES:
                send = decide(CODES[plan], letter, final, lost, cost)
                keep, post = (replay(letter, final, lost, post=b, plan=plan)
                              for b in (False, True))
                self.assertEqual(post["receipt"], letter)
                self.assertEqual((keep["left"], post["left"]), (21, 20))
                actual = post["hits"] - keep["hits"]
                self.assertEqual(gain(plan, letter, final, lost), actual)
                self.assertIs(send, 2 * actual > cost)
                # Transfer only the payer's own old outcomes, indexed by the
                # recipient's two promised rules instead of the raw signal.
                old_send = 2 * old_gain(memory, final, letter, {20, lost}) > cost
                if old_send != send:
                    wrong["extra" if old_send else "missed"] += 1
                prior = sum(memory[final, plan[letter + 1], t] - memory[final, plan[0], t]
                            for t in TAIL if t != lost)
                self.assertEqual(prior, actual)
                choices.append(send)
            classes[tuple(choices)].append(plan)
        self.assertEqual(len(classes), 25)
        self.assertEqual(wrong, {"extra": 690, "missed": 576})
        self.assertEqual(classes[(False,) * len(CASES)], [(r, r, r) for r in RULES])
        self.assertEqual(len({difference(plan, P) for plan in PLANS}), 7)
        settled = [case for case in CASES if decide((), *case) is not None]
        self.assertEqual(settled, [c for c in CASES if c[2] in (39, 40) and c[3] == 2])
        self.assertEqual(len(settled), 8)
