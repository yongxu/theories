"""No archived outcomes or new draws are used to set these checks."""
import unittest

from compare import totals
from advance import offer, settle
from conduct import DUE, FEE, TEST, deposits, respond, restore, terms
from score import conflict, options, rights


class Terms(unittest.TestCase):
    def test_quote_uses_only_the_current_budget(self):
        self.assertEqual(offer([9439, 43059]), [16810, -16810])
        self.assertEqual(offer([43059, 9439]), [-16810, 16810])
        for x in range(16):
            for y in range(16):
                feasible = {d: min(x+d, y-d)-4 for d in range(-4, 5)
                            if x+d >= 4 and y-d >= 4}
                quote = offer([x, y], half=4)
                if not feasible:
                    self.assertIsNone(quote)
                    continue
                self.assertEqual(sum(quote), 0)
                if min(x, y) >= 4:
                    self.assertEqual(quote[0], 0)
                else:
                    self.assertEqual(quote[0], max(feasible, key=lambda d: (feasible[d], -abs(d))))

    def test_group_and_personal_outcomes_are_separate(self):
        empty = totals([])
        self.assertEqual(empty["lost"], [])
        self.assertEqual(empty["review"]["lost"], [])

    def test_return_boundary(self):
        for i in (0, 1):
            for income in (0, 15648, 15649, 25088):
                step = 1 if i == 0 else -1
                end, owed = settle([1161+income]*2, [16810*step, -16810*step])
                self.assertEqual(owed, max(15649-income, 0))
                self.assertEqual(sum(end), 2*(1161+income))
                self.assertEqual(end[i], max(0, income-15649))

    def test_scope(self):
        self.assertEqual(deposits([DUE-1, 10*DUE]), [0, 0])
        cash = [DUE+TEST, DUE+TEST-1]
        self.assertEqual(deposits(cash), [TEST, 0])
        self.assertEqual(rights(cash), [True, False])
        self.assertEqual(rights(cash, 48), [False, False])

    def test_each_person_can_stop_before_fee(self):
        floor = DUE+TEST+FEE
        for side in (0, 1):
            cash = [floor, floor]
            self.assertEqual(terms(cash, [TEST]*2)[1], [True, True])
            cash[side] -= 1
            votes = terms(cash, [TEST]*2)[1]
            self.assertFalse(votes[side])
            self.assertTrue(votes[1-side])

    def test_poorer_person_can_recover_alone(self):
        # With a one-sided charge, comparing minima can accept a loss.
        d = [300, 320]
        g = [300, 304]
        self.assertGreaterEqual(min(g), min(d))
        self.assertFalse(restore(g, d))
        self.assertTrue(restore([316, 320], d))

    def test_actions_do_not_mix_alternative_futures(self):
        r = dict(initial=[True, True], arms=dict(
            live=dict(rights=[True, False], usable=True, complete=True),
            rest=dict(rights=[True, True], usable=False, complete=False)))
        self.assertEqual(options(r, ("usable", "complete")), set())
        r["arms"]["live"]["rights"][1] = True
        self.assertEqual(options(r, ("usable", "complete")), {"live"})
        r["arms"]["rest"]["usable"] = True
        r["arms"]["rest"]["complete"] = True
        self.assertEqual(options(r, ("usable", "complete")), {"live", "rest"})

    def test_split_can_coexist_with_an_insoluble_case(self):
        def row(rep, use, can):
            return dict(key=[5, rep], initial=[True, True], arms=dict(
                live=dict(rights=[True, can], usable=True, complete=False),
                rest=dict(rights=[True, True], usable=use, complete=False)))
        result = conflict([row(0, True, False), row(1, False, True), row(2, False, False)])
        self.assertEqual(result["neither"], [[5, 2]])
        self.assertEqual(result["splits"], [[[5, 0], [5, 1]]])
        self.assertEqual((result["byOrigin"], result["hindsight"]), (1, 2))

    def test_disagreement_and_redecision(self):
        def review(wire, xs, ys):
            self.assertEqual(len(xs), len(ys))
            return (wire, "keep") if sum(ys) >= 0 else (b"-", "reverse")
        first = ([1, 2], [1, -1])
        other = ([3, 4], [-1, -1])
        def action(rule, again=other):
            return respond(review, b"0", b"+", first, again, rule)
        self.assertEqual(action("ignore"), (b"+", "keep", "reverse"))
        self.assertEqual(action("veto"), (b"0", "retire", "reverse"))
        self.assertEqual(action("reopen"), (b"-", "reverse", "reverse"))
        self.assertEqual(action("noise", first), (b"+", "keep", "keep"))
        self.assertEqual(action("veto", first), (b"+", "keep", "keep"))


if __name__ == "__main__":
    unittest.main()
