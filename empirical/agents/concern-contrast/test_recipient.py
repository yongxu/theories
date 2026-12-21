import unittest
from itertools import product

from contrast import O, P, TAIL, task
from recipient import replay


class RecipientTest(unittest.TestCase):
    def test_original_plan_matches_every_field(self):
        flags = (False, True)
        for site, final, lost, post, arrives in product((P, O), (P, O), TAIL, flags, flags):
            actual = replay(site, final, lost, post=post, plan=(None, P, O), arrives=arrives)
            original = task["path"]("hold", site, {20, lost}, willing=post,
                                    arrives=arrives, final=final)
            self.assertEqual(actual, original, (site, final, lost, post, arrives))

    def test_received_but_unused_still_costs_one(self):
        # In the original example, slot 39 gains a hit if 0 is followed.
        ignore = (None, None, None)
        keep = replay(P, P, 40, post=False, plan=ignore)
        unused = replay(P, P, 40, post=True, plan=ignore)
        used = replay(P, P, 40, post=True, plan=(None, P, O))
        self.assertEqual((keep["left"], unused["left"], used["left"]), (21, 20, 20))
        self.assertEqual(unused, dict(keep, posted=True, receipt=0, left=20))
        self.assertEqual((unused["results"][39], used["results"][39]), (0, 1))
        self.assertEqual(used["hits"] - unused["hits"], 1)

    def test_all_plans_with_both_key_slots_present(self):
        # Under final P the two key slots identify the rule from the hits alone.
        hits = {None: [0, 1], P: [1, 1], O: [0, 0]}
        for plan in product((None, P, O), repeat=3):
            silent, zero, one = plan
            for site in (P, O):
                keep = replay(site, P, 41, post=False, plan=plan)
                dropped = replay(site, P, 41, post=True, plan=plan, arrives=False)
                delivered = replay(site, P, 41, post=True, plan=plan)
                self.assertEqual(keep["results"][39:41], hits[silent])
                self.assertEqual(dropped, dict(keep, posted=True, receipt=None, left=20))
                self.assertEqual(delivered["receipt"], site)
                self.assertEqual(delivered["results"][39:41], hits[zero if site == P else one])
                for row in (keep, dropped, delivered):
                    self.assertEqual(row["hits"], row["results"].count(1))

    def test_plan_must_commit_even_on_unreached_branches(self):
        for plan in ((None, P), (None, P, 2), [None, P, O]):
            with self.assertRaises(ValueError):
                replay(P, P, 40, post=False, plan=plan)
