"""Incomplete action lists, single-state impossibility and joint conflicts."""

import unittest

from mirror import cards, thermometer


ROWS = [{"obs": "同一读数", "state": state} for state in "甲乙丙"]
PARTIAL = {"甲": ["早", "中"], "乙": ["中", "晚"]}
PROBE = {
    "probe_safe": True,
    "probe_delay": 1,
    "probe_cost": 1,
    "deadline": 2,
    "agency": 2,
    "action_time": 1,
    "action_cost": 1,
}


def evaluate(actions, rows=ROWS, **kwargs):
    result = thermometer.evaluate_thermometer_spec({
        "rows": rows,
        "observation": "obs",
        "state_key": "state",
        "ok_actions_by_state": actions,
        "fallback": "中",
        **kwargs,
    })
    return result["common_fallback"], cards.format_thermometer_card(result)


class TestFallbackActions(unittest.TestCase):
    def test_missing_is_pending_and_filling_the_list_can_restore_a_choice(self):
        for actions in (PARTIAL, {**PARTIAL, "丙": None}):
            with self.subTest(actions=actions):
                result, card = evaluate(actions)
                cell = result["cells"][0]
                self.assertEqual(result["overall"], "MISSING_OK_ACTIONS")
                self.assertEqual(result["standing"], "WEI")
                self.assertFalse(result["any_conflict"])
                self.assertEqual(cell["missing_action_states"], ["丙"])
                self.assertIsNone(cell["common_ok"])
                self.assertIsNone(cell["selected_action"])
                self.assertNotIn("rejected_by", cell)
                self.assertIn("丙", card)
                self.assertIn("待补", card)

        result, _ = evaluate({**PARTIAL, "丙": ["中"]})
        self.assertEqual(result["overall"], "COMMON_FALLBACK_SUFFICIENT")
        self.assertEqual(result["cells"][0]["selected_action"], "中")

    def test_empty_requires_more_than_distinguishing_the_states(self):
        actions = {**PARTIAL, "丙": []}
        result, card = evaluate(actions)
        cell = result["cells"][0]
        self.assertEqual(result["overall"], "NO_ACTION_IN_STATE")
        self.assertEqual(result["standing"], "FEILI")
        self.assertFalse(result["any_conflict"])
        self.assertEqual(cell["empty_action_states"], ["丙"])
        self.assertEqual(cell["common_ok"], [])
        self.assertIsNone(cell["selected_action"])
        self.assertIn("丙", card)
        self.assertIn("没有可选动作", card)

        read_only, _ = evaluate(actions, probe_spec=PROBE, probe_out_key="state")
        self.assertEqual(read_only["cells"][0]["mode"], "POST_PROBE_DEAD_END_OBSTRUCTED")
        changed, _ = evaluate(
            {**actions, "改期": ["中"]}, probe_spec=PROBE,
            handoff_after={s: {"确认": [s if s != "丙" else "改期"]} for s in actions},
        )
        self.assertEqual(changed["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(changed["cells"][0]["contingent_policy"], {"确认": "中"})

    def test_only_the_three_lists_together_rule_out_every_action(self):
        actions = {**PARTIAL, "丙": ["早", "晚"]}
        result, card = evaluate(actions)
        self.assertEqual(result["overall"], "OPEN_LOCUS_NEEDS_PROBE")
        self.assertEqual(result["standing"], "QUE")
        self.assertTrue(result["any_conflict"])
        self.assertEqual(result["cells"][0]["rejected_by"], {"早": "乙", "中": "丙", "晚": "甲"})
        self.assertIn("没有共同动作", card)
        for omitted in ROWS:
            pair, _ = evaluate(actions, rows=[row for row in ROWS if row != omitted])
            self.assertEqual(pair["overall"], "COMMON_FALLBACK_SUFFICIENT")

        split, _ = evaluate(actions, probe_spec=PROBE, probe_outcomes_by_state={
            "甲": "原定", "乙": "原定", "丙": "另排",
        })
        self.assertEqual(split["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(split["cells"][0]["contingent_policy"], {"原定": "中", "另排": "早"})

    def test_known_witness_survives_an_unfilled_row(self):
        result, card = evaluate({"甲": ["早"], "乙": ["晚"]})
        cell = result["cells"][0]
        self.assertEqual(cell["missing_action_states"], ["丙"])
        self.assertEqual(cell["rejected_by"], {"早": "乙", "晚": "甲"})
        self.assertTrue(result["any_conflict"])
        self.assertIn("待补", card)
        self.assertIn("没有共同动作", card)

    def test_only_lists_are_action_menus(self):
        for invalid in ("", "早晚", {}, [False]):
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "丙"):
                evaluate({**PARTIAL, "丙": invalid})

    def test_safety_must_be_supplied_before_trying_a_probe(self):
        actions = {"甲": ["早"], "乙": ["晚"]}

        def do_not_probe(state, report):
            self.fail("no probe is authorized")

        for spec in ({}, {k: v for k, v in PROBE.items() if k != "probe_safe"}):
            pending, card = evaluate(actions, rows=ROWS[:2], probe_spec=spec, handoff_after=do_not_probe)
            self.assertEqual(pending["overall"], "MISSING_PROBE_SAFETY")
            self.assertEqual(pending["standing"], "WEI")
            self.assertIsNone(pending["cells"][0]["selected_action"])
            self.assertIn("待核实", card)
            self.assertNotIn("探问不安全", card)

        unsafe, card = evaluate(
            actions, rows=ROWS[:2], probe_spec={"probe_safe": False}, handoff_after=do_not_probe,
        )
        self.assertEqual(unsafe["cells"][0]["mode"], "UNSAFE_PROBE_OBSTRUCTED")
        self.assertEqual(unsafe["standing"], "FEILI")
        self.assertIn("探问不安全", card)

    def test_report_which_looks_like_a_generated_key_cannot_overwrite_a_branch(self):
        result, card = evaluate(
            {"甲": ["早"], "乙": ["中"], "丙": ["晚"]},
            probe_spec=PROBE, probe_outcomes_by_state={"甲": 1, "乙": "1", "丙": "int:1"},
        )
        self.assertEqual(result["overall"], "TIMELY_PROBE_FEASIBLE")
        cell = result["cells"][0]
        self.assertEqual(cell["reports_by_key"], {"int:1": 1, "str:1": "1", "str:int:1": "int:1"})
        self.assertEqual(cell["post_probe_states"], {"int:1": ["甲"], "str:1": ["乙"], "str:int:1": ["丙"]})
        self.assertEqual(cell["contingent_policy"], {"int:1": "早", "str:1": "中", "str:int:1": "晚"})
        for instruction in ("收到 1 选「早」", "收到 '1' 选「中」", "收到 'int:1' 选「晚」"):
            self.assertIn(instruction, card)

    def test_post_probe_lists_are_checked_with_their_report(self):
        def after(actions):
            return evaluate(
                {"当前": [], **actions}, rows=[{"obs": "初读", "state": "当前"}],
                probe_spec=PROBE, handoff_after={"当前": {"另一路": ["甲"], "再读": list("甲乙丙")}},
            )

        missing, card = after(PARTIAL)
        cell = missing["cells"][0]
        self.assertEqual(missing["overall"], "MISSING_OK_ACTIONS")
        self.assertEqual(missing["standing"], "WEI")
        self.assertEqual(cell["post_probe_issues"], [{"report": "再读", "missing_action_states": ["丙"]}])
        self.assertNotIn("contingent_policy", cell)
        self.assertIsNone(cell["selected_action"])
        for word in ("再读", "丙", "待补"):
            self.assertIn(word, card)

        dead, card = after({**PARTIAL, "丙": []})
        cell = dead["cells"][0]
        self.assertEqual(cell["mode"], "POST_PROBE_DEAD_END_OBSTRUCTED")
        self.assertEqual(cell["post_probe_issues"], [{"report": "再读", "empty_action_states": ["丙"]}])
        self.assertIn("丙", card)

        conflict, _ = after({**PARTIAL, "丙": ["早", "晚"]})
        cell = conflict["cells"][0]
        self.assertEqual(cell["mode"], "INDECISIVE_PROBE_OBSTRUCTED")
        self.assertEqual(cell["post_probe_issues"], [{
            "report": "再读", "rejected_by": {"早": "乙", "中": "丙", "晚": "甲"},
        }])

    def test_independent_post_probe_dead_end_is_not_hidden_by_an_unknown_branch(self):
        branches = [("待核", ["丙"]), ("已核", ["乙"])]
        for ordered in (branches, branches[::-1]):
            result, _ = evaluate(
                {"甲": [], "乙": []}, rows=ROWS[:1], probe_spec=PROBE,
                handoff_after={"甲": dict(ordered)},
            )
            cell = result["cells"][0]
            self.assertEqual(cell["mode"], "POST_PROBE_DEAD_END_OBSTRUCTED")
            self.assertCountEqual(cell["post_probe_issues"], [
                {"report": "待核", "missing_action_states": ["丙"]},
                {"report": "已核", "empty_action_states": ["乙"]},
            ])

    def test_unrelated_rows_cannot_fill_the_gap_or_fail_the_whole_table(self):
        rows = [*ROWS, {"state": "丁", "obs": "另一读数"}]
        result, _ = evaluate({**PARTIAL, "丁": ["早"], "未到达": []}, rows=rows)
        self.assertEqual(result["overall"], "MISSING_OK_ACTIONS")
        self.assertFalse(result["any_conflict"])
        self.assertEqual(result["cells"][1]["selected_action"], "早")
