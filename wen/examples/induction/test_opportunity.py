"""Check certificates against the indistinguishable alternatives at each leaf."""
from itertools import combinations, product
import os
from pathlib import Path
import subprocess
import unittest

if __package__:
    from . import keep_open as k
else:
    import keep_open as k


def knows(rows, truth, plan, i, time):
    log = plan.trace(rows[i], time)
    return all(label == truth[i] or any(row[q] != r for q, r in log)
               for row, label in zip(rows, truth))


def feasible(rows, truth, due, pool, time=0):
    # Independent check using only the leaf definition, without pair deadlines.
    if len({truth[i] for i in pool}) == 1 or all(due[i] is None for i in pool):
        return True
    if time in (due[i] for i in pool):
        return False
    for col in range(len(rows[0])):
        branches = [[i for i in pool if rows[i][col] == v] for v in (0, 1)]
        if all(branches) and all(feasible(rows, truth, due, sub, time + 1) for sub in branches):
            return True
    return False


class KeepingOpen(unittest.TestCase):
    def test_initial_alternatives_include_those_without_opportunity(self):
        rows = ((1, 0), (0, 1), (0, 0), (0, 0))
        truth = (True, False, True, False)
        self.assertEqual(k.earliest(rows, truth), (1, 1, None, None))
        self.assertIsNone(k.solve(rows, k.deadlines(rows, truth, 1)))
        plan = k.solve(rows, k.deadlines(rows, truth, 2))
        self.assertEqual([knows(rows, truth, plan, i, 2) for i in range(4)],
                         [True, True, False, False])
        self.assertEqual(k.earliest(((), ()), (True, False)), (None, None))
        self.assertEqual(k.earliest(rows, [True] * 4), (0,) * 4)
        self.assertEqual(k.restart(rows, [True] * 4), [])

    def test_more_time_changes_the_obligation(self):
        rows, truth = k.receipt()
        self.assertEqual(k.earliest(rows, truth), (1, 1, 2, 2, 2))
        self.assertEqual([k.solve(rows, k.deadlines(rows, truth, b)) is not None
                          for b in (1, 2, 3)], [True, False, True])
        self.assertIsNone(k.restart(rows, truth))

    def test_unannounced_deadline_and_restart(self):
        rows, truth = k.agreement()
        costs = k.earliest(rows, truth)
        self.assertEqual(costs, (2, 1, 2, 2))
        self.assertIsNone(k.solve(rows, k.deadlines(rows, truth)))
        schedule = k.restart(rows, truth)
        self.assertEqual([b for b, p in schedule], [1, 2])
        self.assertEqual(schedule[0][1].check, 0)
        self.assertNotEqual(schedule[1][1].check, 0)
        for i, c in enumerate(costs):
            log = []
            for budget, plan in schedule:
                log.extend(plan.trace(rows[i], budget))
                if budget >= c:
                    break
            self.assertLess(len(log), 4 * c)
            self.assertEqual({y for row, y in zip(rows, truth)
                              if all(row[q] == r for q, r in log)}, {truth[i]})

    def test_small_binary_menus_against_leaf_definition(self):
        # Modulo permuting rows, flipping the truth, column order, duplicate
        # or constant columns and complementing individual checks.
        for n in range(2, 5):
            cols = [tuple((mask >> i) & 1 for i in range(n)) for mask in range(2, 1 << n, 2)]
            for size in range(1, min(4, len(cols)) + 1):
                for subset in combinations(cols, size):
                    rows = tuple(zip(*subset))
                    for count in range(1, n // 2 + 1):
                        truth = tuple(i < count for i in range(n))
                        costs = k.earliest(rows, truth)
                        ok = []
                        for b in (*range(1, size + 1), None):
                            due = costs if b is None else tuple(
                                b if c is not None and c <= b else None for c in costs)
                            plan = k.solve(rows, k.deadlines(rows, truth, b))
                            ok.append(plan is not None)
                            self.assertEqual(ok[-1], feasible(rows, truth, due, range(n)))
                            if plan:
                                for i, d in enumerate(due):
                                    if d is not None:
                                        self.assertTrue(knows(rows, truth, plan, i, d))
                        if 1 in costs and ok[0]:
                            self.assertTrue(all(ok[:-1]), (rows, truth, costs))
                        if n < 4 and all(ok[:-1]):
                            self.assertTrue(ok[-1], (rows, truth, costs))

    def test_an_interval_of_failure(self):
        # One freely varying bit and three positions with at most one mark.
        rows = [(u, int(i == 1), int(i == 2), int(i == 3))
                for u, i in product(range(2), range(4))]
        truth = [bool(u) != any(v) for u, *v in rows]
        self.assertEqual(k.earliest(rows, truth), (4, 2, 2, 2) * 2)
        self.assertEqual([k.solve(rows, k.deadlines(rows, truth, b)) is not None
                          for b in range(1, 5)], [True, False, False, True])

    def test_actual_handoff_and_omitted_history(self):
        cases = k.read_cases()
        self.assertEqual([len(g) for g in cases], [1, 2, 3])
        group = cases[-1]
        self.assertEqual([r["order"] for r in group], ["PABR", "PARB", "PRAB"])
        rows, a, b, gap = k.handoff(group, ("A", "B"))
        self.assertEqual(k.earliest(rows, gap), (1, 2, 1))
        self.assertIsNone(k.solve(rows, k.deadlines(rows, gap, 1)))
        self.assertIsNotNone(k.solve(rows, k.deadlines(rows, gap, 2)))
        due = [k.deadlines(rows, q, 1) for q in (a, b)]
        self.assertEqual([k.solve(rows, d).check for d in due], [0, 1])
        self.assertIsNone(k.solve(rows, k.together(*due)))
        # Omitting PARB predicts constant False. Either isolated answer is
        # compatible, but both together disprove that particular shortlist.
        short = (rows[0], rows[2])
        self.assertEqual(k.earliest(short, (gap[0], gap[2])), (0, 0))
        checks = k.challenge(short)
        self.assertEqual(checks, (0, 1))
        for col in range(2):
            self.assertFalse(k.contradicted(short, [col], rows[1].__getitem__))
        self.assertEqual([k.contradicted(short, checks, r.__getitem__) for r in rows],
                         [False, True, False])

        counts, a, b, gap = k.handoff(group, ("resumeCount",))
        self.assertEqual(counts, ((2,), (1,), (0,)))
        self.assertIsNotNone(k.solve(counts, k.together(
            *(k.deadlines(counts, q, 1) for q in (a, b, gap)))))
        for i, j in combinations(range(3), 2):
            lumped = tuple((i if v == j else v,) for v, in counts)
            self.assertTrue(any(None in k.earliest(lumped, q) for q in (a, b)))

    def test_familiar_replies_can_hide_a_new_triple(self):
        full = tuple(product(range(2), repeat=3))
        short = tuple((0, *t) for t in full if sum(t) % 2 == 0)
        self.assertIsNone(k.challenge(full))
        checks = k.challenge(short)
        self.assertEqual(checks, (1, 2, 3))
        for row in full:
            read = (0, *row).__getitem__
            for pair in combinations(checks, 2):
                self.assertFalse(k.contradicted(short, pair, read))
            self.assertEqual(k.contradicted(short, checks, read), bool(sum(row) % 2))


class OpportunityProof(unittest.TestCase):
    def test_axioms(self):
        root = Path(__file__).resolve().parents[3]
        result = subprocess.run(
            [os.environ.get("WEN_LEAN", "lean"), "-j1", "-DwarningAsError=true",
             root / "wen/proofs/InquiryOpportunity.lean"],
            cwd=root / "formal", text=True, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for name in ("knowsAfter", "fitsRun", "sameRun", "zeroIff", "before",
                     "keepsIffSeparates", "keepsIffCareful", "keepsOfIdentifies",
                     "reportIff", "reportSomeIff", "reportNoneIff", "keepsIffIdentifies"):
            self.assertIn(f"'InquiryOpportunity.Model.{name}' does not depend on any axioms",
                          result.stdout)
