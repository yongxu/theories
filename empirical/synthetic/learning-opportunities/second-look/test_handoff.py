"""Recheck actual packets, predictions, paired outcomes and unobserved losses."""
from itertools import islice, product
import unittest

import first
import second
import second_draft
from archive import records
from replay import PAID, POOLS, SEEDS, cases, counts, play, report, scarce, schedule
from opportunities import payoff


class HandoffTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = report()

    def test_actual_six_columns(self):
        for i, (requests, log) in enumerate(islice(records(), 6)):
            errors = [0, 0, 0]
            for q, row in zip(requests, log, strict=True):
                if row.bit < 0:
                    continue
                old, chosen = q.triple[0], q.triple[1 + row.choice]
                for j, fn in enumerate((sum, lambda v: v[0] > v[1], lambda v: v[0] < v[1])):
                    errors[j] += (fn(old) != fn(chosen)) != row.bit
            self.assertEqual(errors[i % 2], 0)
            self.assertGreater(errors[1 - i % 2], 0)
            if i % 2:
                self.assertGreater(errors[2], 0)
        for (_, qs), expected in zip(cases(), ([], [8], []), strict=True):
            for site in 'PO':
                log = play(qs, site, second_draft)
                self.assertEqual([t for t, row in enumerate(log) if row.received >= 0], expected)

    def test_frozen_comparisons(self):
        for site, hits, fresh, lost, reverse in (('P', (1268, 1276, 1204), 33, 25, 1193),
                                                 ('O', (1742, 1931, 1864), 195, 6, 1817)):
            data = self.results["new"][site]
            self.assertEqual(tuple(data[k]["found"] for k in ("first_draft", "first", "first/blank")), hits)
            diff = data["first-first_draft"]
            self.assertEqual((diff["gain"], diff["loss"]), (fresh, lost))
            self.assertEqual(sum(diff[f"{u}_to_{v}"] for u, v in product(range(2), repeat=2)), 2557)
            self.assertEqual(diff["1_to_1"], hits[0] - lost)
            self.assertEqual(data["first_draft/blank"]["found"], 1198 if site == "P" else 1666)
            self.assertEqual(data["first/reverse"]["found"], reverse)
            for policy, fee in (("first_draft", 1113), ("first", 482), ("second", 479)):
                row = data[policy]
                self.assertEqual((row["postage"], row["empty"], row["measured"]), (fee, 0, 2557))
            self.assertEqual(data["second"]["found"], data["first"]["found"])
            self.assertEqual(data["second-first"]["fee_change"], 3)
            self.assertEqual(data["second-first"]["switch"], 0)

    def test_joint_ceiling_and_receipts(self):
        common = separate = 0
        skipped = []
        for seed in SEEDS:
            qs = schedule(seed, 23, POOLS)
            rows = {}
            for site in "PO":
                rows[site] = play(qs, site, first)
                self.assertEqual(rows[site], play(qs, site, second_draft))
                later = play(qs, site, second)
                for t, (a, b) in enumerate(zip(rows[site], later, strict=True)):
                    if a.status != b.status:
                        self.assertEqual((a.status, b.status, t), ('arrived', 'local', 6))
                        self.assertTrue(any(r.received >= 0 for r in rows[site][:t]))
                        if site == 'P':
                            skipped.append(seed)
            blank = [play(qs, s, first, "blank") for s in "PO"]
            for t, q in enumerate(qs):
                # These two unchosen outcomes are available to the auditor alone.
                p, o = payoff(q.triple, q.outgoing)
                bound = max(p[0]+o[0], p[1]+o[1])
                self.assertEqual(blank[0][t].choice, blank[1][t].choice)
                self.assertEqual(sum(x[t].bit == 1 for x in blank), bound)
                self.assertGreaterEqual(sum(x[t].bit == 1 for x in rows.values()), bound)
                common += bound
                separate += max(p) + max(o)
        self.assertEqual((common, separate), (3068, 3289))
        self.assertEqual(skipped, [6210034, 6210084, 6210087])

    def test_same_observations_different_price_of_revision(self):
        for policy, missed in ((first, 7), (second, 6)):
            for site in "PO":
                silent = play(scarce(None), site, policy)
                # The entire physical record is identical, including the local measurement.
                self.assertEqual(play(scarce(missed), site, policy), silent)
                for k in range(8):
                    rows = play(scarce(k), site, policy)
                    self.assertEqual(counts(rows)["measured"], 23)
                    self.assertEqual([t for t, row in enumerate(rows) if row.received >= 0],
                                     [] if k == missed else [k])
                    self.assertEqual(sum(r.bit for r in rows[15:17]),
                                     0 if k == missed and site == "P" else 2)
        for name, qs in cases():
            if name == 'tight':
                self.assertEqual([counts(play(qs, 'P', p))["found"] for p in (first, second)], [8, 10])

    def test_matching_randomized_bounds(self):
        for site, only in product('PO', range(8)):
            # Mix whole-column policies. A single guess serves both later choices.
            qs = scarce(only)
            deliveries = correct = 0
            for skip, guess in product(range(8), (0, 1)):
                class Trial:
                    @staticmethod
                    def choose(t, triple, inbox):
                        if t in (15, 16):
                            site_bit = inbox[0][3] if inbox else guess
                            return 1 - site_bit, False
                        return 0, t < 8 and t != skip

                    @staticmethod
                    def pay(t, left):
                        return True

                rows = play(qs, site, Trial)
                self.assertEqual(counts(rows)["measured"], 23)
                self.assertEqual(sum(x.status in PAID for x in rows), 7)
                deliveries += any(x.received >= 0 for x in rows)
                correct += rows[15].bit == rows[16].bit == 1
            self.assertEqual((deliveries, correct), (14, 15))


if __name__ == "__main__":
    unittest.main()
