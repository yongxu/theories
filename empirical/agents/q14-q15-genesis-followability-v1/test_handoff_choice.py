"""Check the behavioral counterexample, information bounds and their limits."""
import unittest

if __package__:
    from . import handoff_choice as h
else:
    import handoff_choice as h


class HandoffChoiceTest(unittest.TestCase):
    def test_rotate_only_on_low_yield(self):
        h.check_rotation()
        # This old success does not extend to a shift in the opposite direction.
        other = h.World("ACCC", shock=10)
        self.assertEqual(h.play(other, None)[0][5:7], [10, 2])
        direct = h.frozen._simulate_q15_generations(
            strategy="FollowableHarmony", shock_penalty=10,
            regime_schedule=["mode" + m for m in other.modes for _ in range(4)],
        )
        self.assertEqual(direct["reserve_trace"][5:7], [10, 12])
        self.assertTrue(direct["survived"])

    def test_minimum_answers_with_any_sender(self):
        for cost in range(10):
            expected = [None, 2 if not cost else 3, 3 if cost <= 6 else None]
            if cost == 9:
                expected[1] = None
            self.assertEqual([h.minimum_replies(g, cost) for g in (1, 2, 3)], expected)

    def test_rule_uses_only_the_requested_answers(self):
        for cost in range(9):
            snapshot = h.table(cost)
            use = ("ge26", "revised") if cost else ("ge26",)
            rule = h.questions(snapshot)[use]
            self.assertEqual(len(rule), 3 if cost else 2)
            for row in snapshot["rows"]:
                key = tuple(row["values"][k] for k in use)
                orders = ("BAC", rule[key], "BCA")
                trace, _ = h.play(h.WORLDS[row["id"]], orders, ask_at=2, fee=cost)
                self.assertGreaterEqual(min(trace), 8)
        self.assertEqual(h.questions(h.table(9)), {})
        self.assertEqual(min(h.play(h.WORLDS["r1"], ("BAC", "CAB", "BCA"),
                                    ask_at=2, fee=1)[0]), 7)

    def test_late_question_and_local_permission(self):
        rows = h.alternatives(3, 6, ("BAC", "BCA"))
        self.assertEqual([(r.premise, r.revised) for r, _ in rows.values()],
                         [("A", True), ("C", True), ("C", True), ("A", False)])
        for w in h.WORLDS.values():
            # Old premise updates only on revision. With no revision it is still A.
            _, receipts = h.play(w, ("BAC", "BCA", "ABC"))
            old = receipts[2]
            start = old.premise if old.revised else "B"
            order = next(k for k in h.ORDERS if k.startswith(start))
            plan = ("BAC", "BCA", order)
            self.assertGreaterEqual(min(h.play(w, plan, ask_at=3, fee=6)[0]), 8)
            # Different information contract. No new transmission needed.
            local = ("BAC", "CAB" if w.can_revise else "BAC", "BCA")
            self.assertGreaterEqual(min(h.play(w, local)[0]), 8)

    def test_only_ten_of_twenty_four_trials_needed_for_this_rule(self):
        snapshot = h.table(0)
        # Start with three successes and one failure of the very same policy.
        known = {"r1": {"cab"}, "r2": {"cab"}, "r3a": {"cab"}, "r3b": {"cab"}}

        def reveal():
            for actual, row in zip(h.table(0)["rows"], snapshot["rows"], strict=True):
                row["ok"] = {k: v if k in known[row["id"]] else None
                             for k, v in actual["ok"].items()}
            result = h.evaluate(h.compare(snapshot, (), ("ge26",)))
            return result["before"]["kind"], result["current"]["kind"]

        self.assertEqual(reveal(), ("pending", "pending"))
        known["r3a"].update(("abc", "acb", "bac", "bca"))
        known["r3b"].add("cba")
        self.assertEqual(reveal(), ("blocked", "pending"))
        self.assertEqual(h.questions(snapshot), {})
        known["r3b"].add("bac")
        self.assertEqual(reveal(), ("blocked", "rule"))
        self.assertEqual(h.questions(snapshot), {
            ("ge26",): {(True,): "CAB", (False,): "BAC"},
        })
