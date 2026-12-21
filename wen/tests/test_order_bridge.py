"""Check the order comparison's batch contract without starting Lean."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wen.bridges import replay_order as order  # noqa: E402


def rehearsal():
    original = order.load_bundle(order.bridges.REPO / "wen/web/response-rehearsal.json")
    table = original["current"]
    table["columns"].append({"id": "extra", "label": "另一条消息"})
    for row in table["rows"]:
        row["values"]["extra"] = None
    current = deepcopy(table)
    current["visible"] = ["early"]
    return {"schema": original["schema"], "before": table, "current": current}


def cell(seen, *lower, obstruction=()):
    return {"seen": seen, "lower": list(lower), "pick": lower[-1] if lower else None,
            "obstruction": list(obstruction)}


def answers(jobs, *cells):
    return [{"job": deepcopy(job), "cells": group} for job, group in zip(jobs, cells, strict=True)]


def slots(jobs, *_args, **_kwargs):
    blocked = [cell([], obstruction="bca")]
    split = [cell([True], "morning"), cell([False], "noon", "evening")]
    return answers(jobs, blocked, split, blocked, [cell([], "morning", "noon")],
                   [cell([], "noon", "evening")], [cell([], "morning", "evening")])


class OrderBridgeTests(unittest.TestCase):
    def test_one_batch_no_row_id_as_signal_and_hidden_null_allowed(self):
        data = rehearsal()
        data["current"] = dict(reversed(data["current"].items()))
        with patch.object(order, "run_lean", side_effect=slots) as run:
            result = order.replay(data, order.LOCAL)
        run.assert_called_once()
        jobs = run.call_args.args[0]
        self.assertEqual([[r["seen"] for r in j["rows"]] for j in jobs],
                         [[[], [], []], [[True], [False], [True]], [[], [], []], [[]], [[]], [[]]])
        self.assertEqual([j["rows"][0]["id"] for j in jobs[3:]], list("abc"))
        self.assertEqual([result[k] for k in ("each", "common", "late", "early", "signal")],
                         ["rule", "blocked", "blocked", "rule", "early"])
        self.assertEqual(result["evidence"]["early"][0]["rows"], ["a", "c"])
        self.assertEqual(result["evidence"]["late"][0]["obstruction"], list("bca"))

    def test_old_readings_can_already_work_even_when_no_action_is_universal(self):
        data = rehearsal()
        for table in (data["before"], data["current"]):
            for row in table["rows"]:
                row["values"]["extra"] = False
        data["before"]["visible"] = ["early"]
        data["current"]["visible"] = ["early", "extra"]

        def lean(jobs, *args, **kwargs):
            out = slots(jobs)
            out[0]["cells"] = deepcopy(out[1]["cells"])
            for c in out[1]["cells"]:
                c["seen"].append(False)
            return out

        with patch.object(order, "run_lean", side_effect=lean):
            result = order.replay(data, order.LOCAL)
        self.assertEqual([result[k] for k in ("common", "late", "early")], ["blocked", "rule", "rule"])

    def test_a_single_impossible_row_blocks_all_four_questions(self):
        data = rehearsal()
        for table in (data["before"], data["current"]):
            table["rows"] = table["rows"][:1]
            table["rows"][0]["ok"] = dict.fromkeys(table["rows"][0]["ok"], False)
        blocked = [cell([], obstruction="a")]
        with patch.object(order, "run_lean", side_effect=lambda jobs, *a, **kw: answers(
                jobs, blocked, [cell([True], obstruction="a")], blocked, blocked)):
            result = order.replay(data, order.LOCAL)
        self.assertEqual([result[k] for k in ("each", "common", "late", "early")], ["blocked"] * 4)

    def test_require_identical_cases_and_menu_and_one_appended_signal(self):
        for change in (
            lambda t: t.update(scope="明天"), lambda t: t["actions"].reverse(),
            lambda t: t["rows"].reverse(), lambda t: t["columns"].reverse(),
            lambda t: t["rows"][0]["ok"].update(morning=False),
            lambda t: t["rows"][0]["values"].update(extra=True),
            lambda t: t["rows"][0]["values"].update(early=1),
            lambda t: t.update(visible=[]), lambda t: t.update(visible=["early", "extra"]),
        ):
            data = rehearsal()
            change(data["current"])
            self.reject_before_lean(data)
        data = rehearsal()
        data["before"]["visible"] = ["extra"]
        data["current"]["visible"] = ["early", "extra"]
        self.reject_before_lean(data, "visible")

    def test_missing_signal_or_action_stops_before_lean(self):
        for field, key in (("values", "early"), ("ok", "morning")):
            data = rehearsal()
            for table in (data["before"], data["current"]):
                table["rows"][0][field][key] = None
            self.reject_before_lean(data, "待补")

    def reject_before_lean(self, data, message=".+"):
        with patch.object(order, "run_lean") as run, self.assertRaisesRegex(ValueError, message):
            order.replay(data, order.LOCAL)
        run.assert_not_called()

    def test_check_even_the_last_row_and_reject_missing_results(self):
        for truncate in (True, False):
            def lean(jobs, *args, **kwargs):
                out = slots(jobs)
                if truncate:
                    return out[:-1]
                out[-1]["cells"][0]["pick"] = "noon"
                return out
            with patch.object(order, "run_lean", side_effect=lean), self.assertRaises(ValueError):
                order.replay(rehearsal(), order.LOCAL)


if __name__ == "__main__":
    unittest.main()
