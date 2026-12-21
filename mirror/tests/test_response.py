"""A common action must survive every listed row with the same reading."""

from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from mirror import cli, response


def case(key, lamp, east, west, side):
    return {"id": key, "label": f"情形 {key}", "values": {"lamp": lamp},
            "ok": {"east": east, "west": west, "side": side}}


def doors():
    old = {
        "question": "选哪扇门？", "observer": "来客", "scope": "开门前只能选一次",
        "columns": [{"id": "lamp", "label": "西门灯亮"}], "visible": [],
        "actions": [{"id": "west", "label": "西门"}, {"id": "east", "label": "东门"},
                    {"id": "side", "label": "侧门"}],
        "rows": [case("a", True, False, True, True), case("b", False, True, False, True)],
    }
    current = deepcopy(old)
    current["rows"].append(case("c", True, True, True, False))
    return {"schema": "dao-response-v1", "before": old, "current": current}


class ResponseTests(unittest.TestCase):
    def test_three_rows_can_block_every_choice_though_each_pair_works(self):
        bundle = doors()
        original = deepcopy(bundle)
        result = response.evaluate(bundle)
        self.assertEqual(bundle, original)
        self.assertEqual(result["current"], {
            "kind": "blocked", "unresolved": [], "noAction": [],
            "cells": [{"seen": [], "rows": ["a", "b", "c"], "lower": [], "upper": [],
                       "rejects": [{"action": "west", "row": "b"}, {"action": "east", "row": "a"},
                                   {"action": "side", "row": "c"}], "missing": []}],
        })
        self.assertEqual(result["replay"][-1], {"id": "c", "output": "side", "status": "wrong"})
        for i in range(3):
            pair = doors()
            pair["current"]["rows"].pop(i)
            self.assertEqual(response.evaluate(pair)["current"]["kind"], "rule")
        bundle["current"]["visible"] = ["lamp"]
        repaired = response.evaluate(bundle)
        self.assertEqual(repaired["current"]["kind"], "rule")
        self.assertEqual([c["lower"] for c in repaired["current"]["cells"]], [["west"], ["east", "side"]])
        self.assertEqual(repaired["replay"], result["replay"])

    def test_bounds_agree_with_all_completions_of_two_rows_by_two_actions(self):
        bundle = doors()
        current = bundle["current"]
        current["actions"].pop()
        current["rows"].pop()
        actions = ["west", "east"]
        for values in product((True, False, None), repeat=4):
            with self.subTest(values=values):
                for row, pair in zip(current["rows"], (values[:2], values[2:]), strict=True):
                    row["ok"] = dict(zip(actions, pair, strict=True))
                options = [(True, False) if v is None else (v,) for v in values]
                completions = [{a for i, a in enumerate(actions) if flags[i] and flags[i + 2]}
                               for flags in product(*options)]
                solved = response.evaluate(bundle)["current"]
                cell = solved["cells"][0]
                self.assertEqual(set(cell["lower"]), set.intersection(*completions))
                self.assertEqual(set(cell["upper"]), set.union(*completions))
                kind = "rule" if all(completions) else "pending" if any(completions) else "blocked"
                self.assertEqual(solved["kind"], kind)

    def test_only_gaps_on_still_possible_actions_matter(self):
        bundle = doors()
        old = bundle["before"]
        old["rows"] = [case("s", None, None, None, None), case("t", None, None, False, None),
                       case("u", None, True, False, True)]
        result = response.evaluate(bundle)
        self.assertEqual(result["before"]["kind"], "pending")
        self.assertEqual(result["before"]["cells"], [{
            "seen": [], "rows": ["s", "t", "u"], "lower": [], "upper": ["east", "side"],
            "rejects": [{"action": "west", "row": "t"}],
            "missing": [{"action": a, "row": r} for a in ("east", "side") for r in ("s", "t")],
        }])
        self.assertEqual(result["replay"], [])
        old["rows"][0]["ok"]["east"] = old["rows"][1]["ok"]["east"] = True
        self.assertEqual(response.evaluate(bundle)["before"]["kind"], "rule")

    def test_pending_reading_need_not_have_a_working_completion(self):
        # Dao.Test.BookingClient.unknownReading, with doors instead of slots.
        bundle = doors()
        old = bundle["before"]
        old["visible"] = ["lamp"]
        old["rows"] = [case("a", True, True, False, False), case("b", False, True, False, False),
                       case("c", None, False, True, False)]
        report = response.evaluate(bundle)
        self.assertEqual(report["before"]["kind"], "pending")
        self.assertIn("补完也可能无解", response.format_report(bundle, report))
        for reply in (True, False):
            old["rows"][2]["values"]["lamp"] = reply
            self.assertEqual(response.evaluate(bundle)["before"]["kind"], "blocked")

    def test_one_row_can_refute_the_menu_without_a_reading(self):
        bundle = doors()
        old = bundle["before"]
        old["visible"] = ["lamp"]
        old["rows"] = [case("lost", None, None, False, False)]
        self.assertEqual(response.evaluate(bundle)["before"]["kind"], "pending")
        old["rows"][0]["ok"]["east"] = False
        result = response.evaluate(bundle)
        self.assertEqual(result["before"], {
            "kind": "blocked", "unresolved": ["lost"], "noAction": ["lost"], "cells": [],
        })
        self.assertEqual(result["replay"], [])
        self.assertIn("补读数也无解", response.format_report(bundle, result))

    def test_first_old_action_is_not_reselected_or_used_for_an_unseen_signal(self):
        bundle = doors()
        old, current = bundle["before"], bundle["current"]
        old["visible"] = ["lamp"]
        old["rows"] = [case("known", True, True, True, None)]
        current["actions"].reverse()
        current["rows"] = [case("a", True, True, True, None), case("b", True, True, False, True),
                           case("c", False, None, None, None), case("d", None, True, True, True),
                           case("e", True, True, None, True)]
        self.assertEqual(response.evaluate(bundle)["replay"], [
            {"id": "a", "output": "west", "status": "correct"},
            {"id": "b", "output": "west", "status": "wrong"},
            {"id": "c", "output": None, "status": "unseen"},
            {"id": "d", "output": None, "status": "unknown"},
            {"id": "e", "output": "west", "status": "unknown"},
        ])
        current["columns"] = [{"id": "other", "label": "另一个灯"}]
        for row in current["rows"]:
            row["values"] = {"other": True}
        self.assertTrue(all(r["status"] == "unknown" for r in response.evaluate(bundle)["replay"]))

    def test_changed_meaning_or_menu_keeps_the_output_but_withholds_scores(self):
        for field in ("question", "observer", "scope", "columns", "actions", "removed"):
            with self.subTest(field=field):
                bundle = doors()
                bundle["before"]["visible"] = ["lamp"]
                current = bundle["current"]
                if field == "removed":
                    current["actions"].pop(0)
                    for row in current["rows"]:
                        del row["ok"]["west"]
                elif field in ("columns", "actions"):
                    current[field][0]["label"] += "改"
                else:
                    current[field] += "改"
                replay = response.evaluate(bundle)["replay"]
                self.assertEqual([r["status"] for r in replay], ["changed"] * 3)
                self.assertEqual(replay[0]["output"], "west")

    def test_validate_before_evaluating(self):
        actions = doors()["before"]["actions"]
        for where, key, value in (
            ("bundle", "schema", "dao-reading-v1"), ("bundle", "replay", []),
            ("table", "actions", []), ("table", "actions", actions * 5),
            ("table", "actions", actions[:1] * 2), ("table", "visible", ["west"]),
            ("row", "answer", False), ("row", "ok", {}), ("ok", "other", None),
            ("ok", "west", 1), ("ok", "east", "false"), ("values", "lamp", 0),
        ):
            with self.subTest(where=where, key=key, value=value):
                bundle = doors()
                table = bundle["current"]
                row = table["rows"][0]
                targets = {"bundle": bundle, "table": table, "row": row, **row}
                targets[where][key] = value
                with self.assertRaises(ValueError):
                    response.evaluate(bundle)

    def test_cli_recomputes_and_rejects_duplicate_fields(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.json"
            command = ["response", "--input-json", str(path)]
            raw = json.dumps(doors())
            path.write_text(raw, encoding="utf-8")
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(cli.main(command + ["--json"]), 0)
            self.assertEqual(json.loads(out.getvalue()), response.evaluate(doors()))
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(cli.main(command), 0)
            for phrase in ("选哪扇门", "没有共同动作", "不可行", "只核对所列"):
                self.assertIn(phrase, out.getvalue())
            path.write_text(raw.replace('"east": false', '"east": true, "east": false', 1))
            with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
                self.assertEqual(cli.main(command + ["--json"]), 2)
            self.assertEqual(out.getvalue(), "")
            self.assertIn("duplicate JSON field", err.getvalue())
