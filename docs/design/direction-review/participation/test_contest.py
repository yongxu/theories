"""Can an auditor actually withdraw a recommendation and leave an objection?"""

from itertools import product
import unittest

import contest
from paid import HERE
from report import corrections, records


class Contest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.panel = contest.assemble()

    def test_all_budgets(self):
        index, values, _, count = self.panel
        self.assertEqual((index.size, len(index.disputed), count["suppressed"]), (257, 58, 152))
        for power, clue, trust, first in product([True, False], repeat=4):
            for budget in range(155):
                bills = []

                def buy(i):
                    self.assertNotIn(i, bills)
                    self.assertLess(len(bills), budget)
                    bills.append(i)
                    return values[i]

                result = contest.decide(
                    index,
                    budget,
                    buy,
                    power=power,
                    clue=clue,
                    totals=(2, 2) if trust else None,
                    order="safety" if first else "compare",
                )
                self.assertEqual([k for k, x in result["paid"]], bills)
                left = budget
                states = {}
                for piece in result["steps"]:
                    left -= piece["cost"]
                    self.assertEqual(left, piece["left"])
                    states[piece["task"]] = piece["outcome"]
                self.assertEqual(left, budget - len(bills))
                if trust:
                    self.assertEqual(states["compare"], "clear")
                else:
                    self.assertEqual(
                        states["compare"] == "clear", set(index.disputed) <= set(bills)
                    )
                self.assertEqual(states["safety"] == "witness", any(values[k] < 0 for k in bills))
                if states["compare"] == "clear":
                    self.assertEqual(
                        result["recommendation"], "withdraw" if power else "recommend withdrawal"
                    )
                else:
                    self.assertEqual(result["recommendation"], "unsettled")

    def test_each_unread_object_blocks_certification(self):
        index, grades, _, _ = self.panel
        for k in index.disputed:
            other = dict(grades)
            other[k] = -1
            left = contest.Index(
                index.size, tuple(j for j in index.disputed if j != k) + (k,), index.observations
            )
            a = contest.decide(left, 57, grades.__getitem__)
            b = contest.decide(left, 57, other.__getitem__)
            self.assertEqual(a, b)
            self.assertEqual(a["steps"][0]["outcome"], "pending")
            self.assertEqual(
                contest.decide(left, 58, grades.__getitem__)["steps"][0]["outcome"], "clear"
            )
            self.assertEqual(
                contest.decide(left, 58, other.__getitem__)["steps"][0]["outcome"], "conflict"
            )

    def test_court_and_successor(self):
        def result(budget, **preferences):
            return contest.run(self.panel, budget, **preferences)["steps"]

        self.assertEqual([s["outcome"] for s in result(58)], ["clear", "pending"])
        self.assertEqual([s["outcome"] for s in result(58, order="safety")], ["witness", "pending"])
        self.assertEqual([s["outcome"] for s in result(0, trust=True)], ["clear", "pending"])
        self.assertEqual(result(64)[1]["outcome"], "pending")
        self.assertEqual(result(65)[1]["source"]["seed"], 484)
        self.assertEqual(result(138, clue=False)[1]["cost"], 80)
        self.assertEqual(contest.run(contest.assemble(grouped=False), 152)["steps"][0]["cost"], 152)
        prior = contest.run(contest.assemble(prior=True), 4)
        self.assertEqual(prior["disputed"], 62)
        self.assertEqual(prior["steps"][0]["source"]["seed"], 356)
        self.assertEqual(prior["steps"][1]["cost"], 0)
        self.assertEqual(prior["recommendation"], "unsettled")

    def test_reject_wrong_assumptions(self):
        trials = records("halves")["trials"]
        target = next(e for t in trials for e in t["children"] if not e["uses"]["review"]["used"])
        target["test"]["policies"]["disagree"]["use"] = True
        with self.assertRaisesRegex(ValueError, "filter"):
            contest.registry(trials)
        with self.assertRaisesRegex(ValueError, "invalid grade"):
            contest.decide(self.panel[0], 1, lambda k: float("nan"))
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            contest.decide(self.panel[0], 0, None, totals=(2, 3))

    def test_withheld_page(self):
        index, grades, _, _ = self.panel
        for k in index.disputed:

            def incomplete(i):
                return None if i == k else grades[i]

            result = contest.decide(index, 257, incomplete)
            self.assertEqual(result["recommendation"], "unsettled")
            self.assertEqual(result["steps"][0]["outcome"], "pending")
            self.assertNotIn(k, dict(result["paid"]))

    def test_redacted_directory_and_broken_equivalence(self):
        trials = records("halves")["trials"]
        first = contest.directory(trials)
        index, labels, addresses, _ = first
        self.assertEqual(len(addresses), 713)
        self.assertEqual(self.panel[3]["issuerReads"], 713)
        self.assertEqual(self.panel[3]["issuerPairs"], 244)
        repeated = next(k for k in index.disputed if sum(1 for x, _, _ in addresses if x == k) > 1)
        a = labels[repeated]
        faulty = trials[a["row"]]["children"][a["branch"]]
        # This is a changed hypothetical grade, not another physical experiment.
        faulty["uses"]["review"]["quality"] = -1
        with self.assertRaisesRegex(ValueError, "unmatched grades"):
            contest.registry(trials)
        direct = contest.registry(trials, grouped=False)
        self.assertEqual(contest.run(direct, 152)["steps"][0]["outcome"], "conflict")
        for t in trials:
            for e in t["children"]:
                del e["uses"]["review"]["quality"]
                e["attempt"].pop("assessment", None)
                for key in ("original", "reduced"):
                    for r in e["revision"].get("next", {}).get(key, []):
                        r.pop("assessment", None)
        self.assertEqual(first, contest.directory(trials))

    def test_report_transcription(self):
        source = (HERE / "CORRECTION.zh.md").read_text()
        for original, wrong in [("−0.412", "+0.412"), ("100,480 | 28", "100,480 | 0")]:
            with self.assertRaisesRegex(ValueError, "row differs"):
                corrections(source.replace(original, wrong))


if __name__ == "__main__":
    unittest.main()
