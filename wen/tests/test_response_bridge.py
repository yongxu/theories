"""Wire checks for the two complete response tables. The CLI runs Lean separately."""

from copy import deepcopy
from itertools import combinations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from wen.bridges import replay_response as replay  # noqa: E402


def reply(seen, lower, pick=None, obstruction=()):
    return {"seen": seen, "lower": lower, "pick": pick, "obstruction": list(obstruction)}


class ResponseBridgeTests(unittest.TestCase):
    def test_bridge_reads_the_same_import_closure_and_checks_lake_outputs(self):
        with TemporaryDirectory() as tmp:
            formal = Path(tmp)
            (formal / "Dao").mkdir()
            (formal / "Dao/Head.lean").write_text(
                "public import /- /- import Dao.Ghost -/ -/\n Dao.«Base» import Dao.Middle -- real\n"
                'def txt := "import Dao.Fake"\n', encoding="utf-8",
            )
            (formal / "Dao/Middle.lean").write_text("import Dao.Base\n", encoding="utf-8")
            (formal / "Dao/Base.lean").write_text("def value := 0\n", encoding="utf-8")
            self.assertEqual(replay.bridges.dao_closure(formal, ["Dao.Head"]),
                             ["Dao.Base", "Dao.Head", "Dao.Middle"])
            with patch.object(replay.subprocess, "run") as run:
                run.return_value.returncode = 3
                with self.assertRaisesRegex(ValueError, "stale Dao outputs"):
                    replay.bridges.check_outputs(formal, "pinned", ["Dao.Head"])
                self.assertEqual(run.call_args.args[0], [
                    "lake", "+pinned", "--offline", "--no-build", "--no-cache", "--rehash", "build", "Dao.Head",
                ])

    def setUp(self):
        self.bundle = replay.load_bundle(replay.bridges.REPO / "wen/web/response-rehearsal.json")
        self.table = self.bundle["current"]

    def check(self, *answers):
        wire = {"job": replay.project(self.table, "current"), "cells": list(answers)}
        return replay.check_table(self.table, wire, replay.evaluate(self.bundle)["current"])

    def test_each_pair_can_rehearse_but_three_require_three_witnesses(self):
        self.assertEqual(self.check(reply([], [], obstruction="cab"))["kind"], "blocked")
        for invalid in ("", "ab", "aac", "abx", "abca"):
            with self.subTest(witness=invalid), self.assertRaisesRegex(ValueError, "obstruction"):
                self.check(reply([], [], obstruction=invalid))
        for pair, pick in zip(combinations(self.table["rows"], 2), ("noon", "morning", "evening"), strict=True):
            self.table["rows"] = list(pair)
            self.assertEqual(self.check(reply([], [pick], pick))["kind"], "rule")

    def test_all_readings_checked_without_prescribing_lean_choice(self):
        self.table["visible"] = ["early"]
        morning = reply([True], ["morning"], "morning")
        other = reply([False], ["noon", "evening"], "evening")
        first, second = self.check(morning, other)["cells"]
        self.assertEqual(first["rows"], ["a", "c"])
        self.assertEqual((second["action"], second["leanPick"]), ("noon", "evening"))
        for answers in ([morning], [morning, other, other], [other, morning],
                        [morning, {**other, "pick": "morning"}],
                        [morning, {**other, "lower": ["evening", "noon"]}],
                        [morning, {**other, "seen": [0]}], [morning, None]):
            with self.subTest(cells=answers), self.assertRaises(ValueError):
                self.check(*answers)

    def test_obstruction_may_repeat_but_must_stay_at_this_reading(self):
        self.table["visible"] = ["early"]
        for row in self.table["rows"]:
            row["ok"] = dict.fromkeys(row["ok"], False)
        a = reply([True], [], obstruction="aaa")
        b = reply([False], [], obstruction="b")
        self.assertEqual(self.check(a, b)["kind"], "blocked")
        with self.assertRaisesRegex(ValueError, "obstruction"):
            self.check(a, a | {"seen": [False]})

    def test_visible_or_action_gaps_stop_before_lean_even_if_already_blocked(self):
        for side, field, key in (("before", "values", "early"), ("current", "ok", "morning")):
            bundle = deepcopy(self.bundle)
            if field == "values":
                bundle[side]["visible"] = [key]
            bundle[side]["rows"][0][field][key] = None
            with (patch.object(replay, "run_lean") as run,
                  self.assertRaisesRegex(ValueError, f"{side}.a.{field}.{key}")):
                replay.replay(bundle, replay.LOCAL)
            run.assert_not_called()

    def test_hidden_null_is_not_projected_and_no_question_becomes_code(self):
        self.table["question"] = '"\n#eval 1'
        self.table["rows"][0]["values"]["early"] = None
        jobs = [replay.project(self.bundle[k], k) for k in replay.SIDES]
        self.assertEqual(set(jobs[1]), {"menu", "rows"})
        self.assertEqual(jobs[1]["rows"][0], {"id": "a", "seen": [],
                         "ok": [["morning", True], ["noon", True], ["evening", False]]})
        wire = [{"job": jobs[0], "cells": [reply([], ["noon"], "noon")]},
                {"job": jobs[1], "cells": [reply([], [], obstruction="abc")]}]
        with patch.object(replay, "run_lean", return_value=wire) as run:
            result = replay.replay(self.bundle, replay.LOCAL)
            run.assert_called_once_with(jobs, replay.LOCAL, build=False)
            self.assertEqual(result["current"]["question"], self.table["question"])
            jobs[1]["rows"][0]["ok"][2][1] = 0
            with self.assertRaisesRegex(ValueError, "projection"):
                replay.replay(self.bundle, replay.LOCAL)

    def test_mirror_cannot_drop_a_legal_choice_or_change_menu_priority(self):
        self.table["rows"] = self.table["rows"][:1]
        audit = replay.evaluate(self.bundle)["current"]
        wire = {"job": replay.project(self.table, "current"),
                "cells": [reply([], ["morning", "noon"], "morning")]}
        for choices in (["noon"], ["noon", "morning"]):
            audit["cells"][0]["lower"] = choices
            with self.assertRaisesRegex(ValueError, "Mirror"):
                replay.check_table(self.table, wire, audit)

    def test_build_never_writes_an_external_worktree(self):
        with patch.object(replay.subprocess, "run") as run, self.assertRaisesRegex(ValueError, "worktree"):
            replay.run_lean([], replay.LOCAL.parent, build=True)
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
