"""Check the two fixed batches. The last example is a separate construction."""
import unittest
from unittest.mock import patch

import notice
from notice import first, first_draft, replay
from outward import experiment


class NoticeTests(unittest.TestCase):
    def test_original_runs_and_available_evidence(self):
        for seeds in notice.BATCHES.values():
            for seed in seeds:
                requests = replay.schedule(seed, 23, replay.POOLS)
                for site in "PO":
                    runs = notice.column(seed, site)
                    for mode, policy in (("draft", first_draft), ("final", first)):
                        self.assertEqual(runs[mode].rows, replay.play(requests, site, policy))
                    for mode, result in runs.items():
                        self.assertIn("C" if site == "P" else "O", result.rules)
                        if mode != "draft":
                            self.check_requests(requests, result, mode)

    def check_requests(self, requests, result, mode):
        # Reconstruct the chooser's inbox, excluding this stage and every local-only bit.
        inbox = ()
        for times in replay.ranges(23):
            prior = tuple(letter for letter in inbox if letter[0] not in result.extra)
            for t in times:
                triple = requests[t].triple
                j, ask = first.choose(t, triple, prior)
                self.assertEqual(result.rows[t].choice, j)
                p, q = triple[0], triple[1 + j]
                candidates = notice.remaining(inbox)
                predictions = {rule(p) != rule(q) for name, rule in notice.RULES.items()
                               if name in candidates}
                eligible = t < 15 and not ask
                self.assertEqual(t in result.notices, eligible and len(predictions) > 1)
                send = mode == "all" or (mode == "ask" and len(predictions) > 1)
                self.assertEqual(t in result.extra, eligible and send)
            for t in times:
                row = result.rows[t]
                if row.received >= 0:
                    triple = requests[t].triple
                    inbox += ((t, triple[0], triple[1 + row.choice], row.received),)
        self.assertEqual(result.rules, notice.remaining(inbox))

    def test_totals_and_reversals(self):
        # Draft, final, selective extra mail, all mail.
        for batch, site, found, unique, fees, joint in (
            ("old", "P", (1268, 1276), (128, 125, 128, 128), (1113, 482, 519), 0),
            ("old", "O", (1742, 1931), (66, 29, 76, 60), (1113, 482, 547), 36),
            ("new", "P", (1335, 1326), (127, 126, 128, 127), (1107, 473, 507), 1),
            ("new", "O", (1752, 1961), (64, 27, 84, 59), (1107, 473, 557), 31),
        ):
            report = notice.report(notice.BATCHES[batch], site)
            totals = report["totals"].values()
            self.assertEqual(tuple(x["found"] for x in totals), (*found, found[1], found[1]))
            self.assertEqual(tuple(x["unique"] for x in totals), unique)
            self.assertEqual(tuple(x["postage"] for x in totals), (*fees, fees[0]))
            pairs = report["comparisons"]
            self.assertEqual(pairs["final-draft"]["more_but_ambiguous"], joint)
            self.assertEqual(pairs["ask-final"]["lost_unique"], 0)
            self.assertEqual(pairs["ask-final"]["switch"], 0)
            self.assertEqual(pairs["all-ask"]["newly_unique"], 0)

    def test_which_possibility_was_lost(self):
        # Review after scoring. Restrict attention to just the two sampled sites.
        lost = []
        draft_unsure = 0
        for seed in notice.BATCHES["new"]:
            for site in "PO":
                draft, final, _, _ = notice.column(seed, site).values()
                self.assertEqual(len(set(final.rules) & set("CO")), 1)
                draft_unsure += len(set(draft.rules) & set("CO")) > 1
                if final.found > draft.found and draft.unique and not final.unique:
                    lost.append((draft.rules, final.rules))
        self.assertEqual(draft_unsure, 2)
        self.assertCountEqual(lost, [("C", "CL")] + [("O", "OL")] * 31)

    def test_postage_can_displace_a_later_reply(self):
        draft, final, ask, all_mail = notice.column(6220027, "O").values()
        self.assertEqual([x.rules for x in (draft, final, ask, all_mail)], ["O", "OL", "O", "OL"])
        self.assertEqual(ask.extra, [10])
        self.assertEqual([x.rows[10].received for x in (final, ask, all_mail)], [-1, 1, -1])
        self.assertEqual([t for t, row in enumerate(all_mail.rows) if row.status in replay.PAID],
                         [0, 1, 2, 3, 4, 6, 7, 8])
        runs = notice.column(6220115, "P")
        self.assertEqual([t for t, row in enumerate(runs["all"].rows)
                          if row.choice != runs["ask"].rows[t].choice], [20, 22])

    def test_post_hoc_counterexample_to_harmless_extra_mail(self):
        # A hand construction outside both batches. All deliveries succeed.
        order = [*range(0, 13, 2), 3, 1, 7, 9, 11, 13, 14, 15, 5, *range(16, 23)]

        def triple(r):
            if r in range(0, 13, 2):
                return (r//2, r//2), (22, r+1), (21, r+2)
            if r == 3:
                return (0, 3), (3, 0), (1, 2)
            if r == 1:
                return (12, 12), (0, 1), (11, 13)
            if r == 5:
                return (0, 5), (7, 21), (5, 0)
            if r <= 18:
                return (0, r), (22, r+1), (21, r+2)
            return (0, r), (r, 0), (r-1, 1)

        self.assertEqual(sorted(order), list(range(23)))
        qs = [experiment.Request(r, True, True, triple(r)) for r in order]
        for q in qs:
            self.assertEqual(len(set(q.triple)), 3)
            self.assertEqual({(x+y) % 23 for x, y in q.triple}, {q.r})
        final, ask = (notice.run(qs, "O", mode) for mode in ("final", "ask"))
        self.assertEqual((final.rules, ask.rules), ("O", "CO"))
        self.assertEqual((final.rows[15].bit, ask.rows[15].bit), (1, 0))
        self.assertLess(ask.found, final.found)

    def test_constructed_all_links_open(self):
        def triple(r):
            if r == 4:
                return (2, 2), (17, 10), (4, 0)
            if r == 6:
                return (3, 3), (18, 11), (1, 5)
            if 14 <= r <= 17:
                return (13, r-13), (0, r), (r+1, 22)
            if r in (18, 20):
                return (13, r-13), (r, 0), (r-13, 13)
            if r <= 13:
                return (0, r), (22, r+1), (21, r+2)
            return (0, r), (r, 0), (r-1, 1)

        order = [4, 14, 15, 16, 17, 18, 20, 1, 2, 3, 5, 7, 8, 9, 10, 6, 0, 11, 12, 13, 19, 21, 22]
        requests = [experiment.Request(r, True, True, triple(r)) for r in order]
        self.assertEqual(sorted(order), list(range(23)))
        for q in requests:
            self.assertEqual(len(set(q.triple)), 3)
            self.assertEqual({sum(p) % 23 for p in q.triple}, {q.r})
        without_first = [requests[0]._replace(incoming=False), *requests[1:]]
        original_read = experiment.read

        def read(site, p, modulus):
            # Add only the draft's strict-less candidate for this example.
            return int(p[0] < p[1]) if site == "L" else original_read(site, p, modulus)

        with patch.object(experiment, "read", read):
            for site, before, after in (("O", 21, 23), ("L", 19, 20)):
                draft = notice.run(requests, site, "draft")
                final = notice.run(requests, site, "final")
                self.assertEqual((draft.found, final.found), (before, after))
                self.assertEqual((draft.rules, final.rules), (site, "OL"))
                self.assertEqual([t for t, row in enumerate(final.rows) if row.received >= 0], [5, 6])
                self.assertEqual((draft.rows[15].choice, final.rows[15].choice), (int(site == "L"), 0))
                muted = notice.run(without_first, site, "draft")
                self.assertEqual((muted.rules, muted.rows[15].choice), ("OL", 0))
                self.assertEqual(muted.found, before - int(site == "L"))


if __name__ == "__main__":
    unittest.main()
