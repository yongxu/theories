import unittest
from itertools import product

from formation import BITS, Worker, blank, explore, meet, score, step


def run(pair, jobs, **rules):
    outcomes = []
    for x in map(int, jobs):
        outcomes.append(meet(pair, x, rules.get("swap", False))[2])
        pair = step(pair, x, **rules)
    return pair, outcomes


class FormationTest(unittest.TestCase):
    def test_first_coordination(self):
        both_rest, receiver, sender, both_ready = blank()
        self.assertEqual([len(explore(p)[0]) for p in blank()], [12, 24, 24, 12])
        self.assertEqual(explore(both_ready)[1], {})
        self.assertEqual(explore(both_rest)[1], {})
        for start, jobs, table in ((sender, "11", (0, 1)), (receiver, "10", (1, 0))):
            result = (Worker(table, start[0].ready), Worker(table, start[1].ready))
            self.assertEqual(explore(start)[1], {result: jobs})
            # Every other two-job prefix has already synchronized the pair.
            for seq in ("00", "01", "10", "11"):
                pair, _ = run(start, seq)
                if seq != jobs:
                    self.assertEqual(pair[0].ready, pair[1].ready)
                    self.assertLess(score(pair), 2)

    def test_synchronized_imperfect_pairs_stay_so(self):
        # Independent of reachability from the blank tables.
        for a, b in product(product(BITS, repeat=2), repeat=2):
            for ready, swap, x in product(BITS, repeat=3):
                pair = Worker(a, ready), Worker(b, ready)
                if score(pair, swap) < 2:
                    p, q = step(pair, x, swap)
                    self.assertEqual(p.ready, q.ready)
                    self.assertLess(score((p, q), swap), 2)

    def test_breaks_and_substitute(self):
        learned = []
        for start in blank():
            for side in ("sender", "receiver"):
                states, _ = explore(start, fixed=side)
                self.assertEqual(max(map(score, states)), 1)
            for pair, jobs in explore(start)[1].items():
                learned.append(pair)
                for seen in BITS:
                    self.assertEqual(score(pair, constant=seen), 1)
                assigned = Worker(pair[0].table), start[1]
                alternative, results = run(assigned, jobs, fixed="sender")
                self.assertEqual(score(alternative), 2)
                self.assertEqual(results, [False, jobs == "10"])
        (a, b), (c, d) = learned
        self.assertEqual((score((a, d)), score((c, b))), (0, 0))

    def test_same_jobs_after_swap(self):
        for start in blank():
            for pair, jobs in explore(start)[1].items():
                states, hits = explore(pair, swap=True)
                later = step(pair, 0)
                self.assertEqual(later, step(pair, 1))
                blocked, late_hits = explore(later, swap=True)
                self.assertEqual((len(states), len(blocked)), (37, 12))
                self.assertEqual(late_hits, {})
                suffix = "0100" if jobs == "11" else "0110"
                early, misses = run(pair, suffix, swap=True)
                late, record = run(later, suffix, swap=True)
                self.assertEqual(hits, {early: suffix})
                self.assertEqual(misses, [False] * 4)
                self.assertEqual(record, [False, False] + [jobs == "11"] * 2)
                self.assertEqual(score(early, True), 2)
                self.assertEqual(score(late, True), int(jobs == "11"))

    def test_post_hoc_freeze_after_learning(self):
        start = Worker(), Worker(ready=False)
        together, past = run(start, "110")
        fixed, other = run((Worker((0, 1)), start[1]), "110", fixed="sender")
        self.assertEqual(past, other)
        self.assertEqual(together, fixed)
        both, joint = run(together, "0110", swap=True)
        one, solo = run(together, "0110", swap=True, fixed="sender")
        self.assertEqual(joint, [False] * 4)
        self.assertEqual(solo, [False, False, False, True])
        self.assertEqual((score(both, True), score(one, True)), (0, 2))
