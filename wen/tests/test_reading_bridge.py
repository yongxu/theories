"""Focused checks at the boundary between Mirror's handoff and the Lean reader."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from mirror.reading import evaluate, project  # noqa: E402
from wen.bridges import replay_reading as replay  # noqa: E402


def table(*cases):
    return {"question": "能通行吗？", "observer": "入口", "scope": "当日",
            "columns": [{"id": "lamp", "label": "绿灯"}], "visible": ["lamp"],
            "rows": [{"id": key, "label": key, "values": {"lamp": lamp}, "answer": answer}
                     for key, lamp, answer in cases]}


def mirror(snapshot):
    return evaluate({"schema": "dao-reading-v1", "before": snapshot, "current": snapshot})["current"]


class ReadingBridgeTests(unittest.TestCase):
    def test_handoff_passes_only_projections_and_old_column_queries_as_json(self):
        old = table(("first", True, True))
        new = table(("first", True, True), ("lost", None, False), ("second", True, False))
        new["question"] = '新问题 "\n#eval 5"'
        bundle = {"schema": "dao-reading-v1", "before": old, "current": new}
        first = {"id": "first", "seen": [True], "answer": True}
        second = {"id": "second", "seen": [True], "answer": False}

        def lean(*args, run_args):
            src, dest = run_args
            queries = [{"id": "first", "seen": [True]}, {"id": "lost", "seen": [None]},
                       {"id": "second", "seen": [True]}]
            self.assertEqual(json.loads(src.read_text()), [
                {"rows": [first], "queries": queries}, {"rows": [first, second], "queries": []}])
            dest.write_text(json.dumps([
                {"rows": [first], "answers": [True], "witness": None,
                 "replay": [{**q, "output": q["seen"][0]} for q in queries]},
                {"rows": [first, second], "answers": None, "witness": ["first", "second"], "replay": []},
            ]))

        with (patch.object(replay, "check_dao"), patch.object(replay, "check_bridge", return_value={}),
              patch.object(replay.bridges, "check_reading_example", side_effect=lean)):
            result = replay.replay(bundle, replay.bridges.REPO / "formal")
        self.assertEqual(result["current"]["question"], new["question"])
        self.assertEqual(result["current"]["unresolved"], ["lost"])
        self.assertEqual(result["current"]["kind"], "split")
        self.assertEqual(result["before"]["kind"], "rule")
        self.assertEqual([r["status"] for r in result["replay"]], ["changed"] * 3)

    def test_projection_is_checked_independently_from_the_original_columns(self):
        snapshot = table(("a", True, False), ("b", False, True))
        snapshot["columns"].append({"id": "gate", "label": "门"})
        snapshot["visible"] = ["gate", "lamp"]
        for row in snapshot["rows"]:
            row["values"]["gate"] = not row["values"]["lamp"]
        bad = project(snapshot)
        bad[0]["seen"].reverse()
        wire = {"rows": bad, "answers": [False, True], "witness": None}
        with patch.object(replay, "project", return_value=bad), self.assertRaisesRegex(ValueError, "projected"):
            replay.check_table(snapshot, wire, mirror(snapshot))

    def test_mirror_rule_must_preserve_answers_and_first_seen_order(self):
        snapshot = table(("a", True, True), ("b", False, False), ("c", True, True))
        wire = {"rows": project(snapshot), "answers": [True, False, True], "witness": None}
        audit = mirror(snapshot)
        replay.check_table(snapshot, wire, audit)
        a, b = audit["rule"]
        for wrong in ([b, a], [a], [a, b, a], [{**a, "answer": False}, b], [a, {**b, "answer": 0}]):
            with self.subTest(rule=wrong), self.assertRaisesRegex(ValueError, "Mirror rule"):
                replay.check_table(snapshot, wire, {**audit, "rule": wrong})

    def test_old_reader_runs_on_old_columns_even_after_visibility_changes(self):
        old = table(("start", True, True))
        new = table(("ok", True, True), ("wrong", True, False), ("missing", None, None),
                    ("new", False, None), ("unsure", True, None))
        new["visible"] = []
        bundle = {"schema": "dao-reading-v1", "before": old, "current": new}
        lean = [{"id": row["id"], "seen": [row["values"]["lamp"]], "output": answer}
                for row, answer in zip(new["rows"], (True, True, None, None, True), strict=True)]
        audit = evaluate(bundle)["replay"]
        checked = {"kind": "rule", "rows": project(old), "answers": [True]}
        result = replay.check_replay(bundle, checked, lean, audit)
        self.assertEqual([r["status"] for r in result], ["correct", "wrong", "unknown", "unseen", "unknown"])
        for side in (lean, audit):
            for change in ({"id": "bad"}, {"output": False}, {"output": 1}):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    changed = [{**side[0], **change}, *side[1:]]
                    replay.check_replay(bundle, checked, changed if side is lean else lean,
                                        changed if side is audit else audit)
        with self.assertRaises(ValueError):
            replay.check_replay(bundle, checked, lean, [{**audit[0], "status": "wrong"}, *audit[1:]])
        with self.assertRaises(ValueError):
            replay.check_replay(bundle, checked, lean[:-1], audit)
        with self.assertRaises(ValueError):
            replay.check_replay(bundle, {"kind": "pending"}, lean, audit)
        self.assertEqual(replay.check_replay(bundle, {"kind": "split"}, [], []), [])

    def test_answers_must_be_actual_booleans_and_cover_every_known_row_in_order(self):
        snapshot = table(("stop", False, False), ("open", True, True))
        wire = {"rows": project(snapshot), "answers": [False, True], "witness": None}
        result = replay.check_table(snapshot, wire, mirror(snapshot))
        self.assertEqual(result["kind"], "rule")
        self.assertEqual(result["answers"], [False, True])
        self.assertIsNone(result["refuted_by"])
        for wrong in ([0, True], [False, 1], [True, False], [False], [False, None]):
            with self.subTest(answers=wrong), self.assertRaises(ValueError):
                replay.check_table(snapshot, {**wire, "answers": wrong}, mirror(snapshot))
        wrong = deepcopy(wire)
        wrong["rows"][0]["seen"] = [0]
        with self.assertRaises(ValueError):
            replay.check_table(snapshot, wrong, mirror(snapshot))

    def test_two_valid_splits_need_not_pick_the_same_pair(self):
        snapshot = table(("yes", True, True), ("no", True, False), ("other", True, False),
                         ("away", False, False), ("missing", None, False))
        wire = {"rows": project(snapshot), "answers": None, "witness": ["yes", "other"]}
        audit = mirror(snapshot)
        self.assertEqual(audit["witness"], ["yes", "no"])
        result = replay.check_table(snapshot, wire, audit)
        self.assertEqual(result["witness"], ["yes", "other"])
        self.assertEqual(result["unresolved"], ["missing"])
        self.assertEqual(result["refuted_by"], "WenBridges.ReadsOffIffFibers.daoFromWen")
        for pair in (["yes", "missing"], ["yes", "away"], ["no", "yes"], ["yes", "yes"], []):
            with self.subTest(witness=pair), self.assertRaises(ValueError):
                replay.check_table(snapshot, {**wire, "witness": pair}, audit)
            with self.subTest(mirror=pair), self.assertRaises(ValueError):
                replay.check_table(snapshot, wire, {**audit, "witness": pair})
        with self.assertRaises(ValueError):
            replay.check_table(snapshot, {**wire, "rows": wire["rows"][:-1]}, audit)
        with self.assertRaises(ValueError):
            replay.check_table(snapshot, wire, {**audit, "kind": "rule"})

    def test_no_reader_claim_for_incomplete_or_empty_projection(self):
        for snapshot in (table(("unknown", True, None)),
                         table(("unknown", None, True), ("known", True, False))):
            known = project(snapshot)
            wire = {"rows": known, "witness": None, "answers": [row["answer"] for row in known]}
            result = replay.check_table(snapshot, wire, mirror(snapshot))
            self.assertEqual(result["kind"], "pending")
            self.assertEqual(result["unresolved"], ["unknown"])
            self.assertIsNone(result["answers"])
            self.assertIsNone(result["refuted_by"])

    def test_mismatched_export_fails_before_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            changed = root / "stale.lean"
            changed.write_text("changed", encoding="utf-8")
            with patch.object(replay.bridges, "EXPORT", changed), patch.object(replay.bridges, "lean") as lean:
                with self.assertRaisesRegex(ValueError, "export"):
                    replay.check_bridge(None, None, root, None)
                lean.assert_not_called()

    def test_build_is_opt_in_and_rechecks_the_exact_import_targets(self):
        local = replay.bridges.REPO / "formal"
        with (patch.object(replay.bridges, "check_lake_packages"),
              patch.object(replay.subprocess, "run") as run):
            run.return_value.returncode = 0
            replay.check_dao(local, "lean")
            readonly = run.call_args.args[0]
            self.assertEqual(run.call_count, 1)
            self.assertIn("--no-build", readonly)
            self.assertIn("--rehash", readonly)
            targets = readonly[readonly.index("build") + 1:]
            self.assertIn("Dao.Core.Kernel.FiniteReading", targets)
            run.reset_mock()
            replay.check_dao(local, "lean", build=True)
            self.assertEqual([c.args[0] for c in run.call_args_list], [["./lakew", "build", *targets], readonly])
            run.reset_mock()
            with self.assertRaisesRegex(ValueError, "worktree"):
                replay.check_dao(local.parent, "lean", build=True)
            run.assert_not_called()

    def test_build_never_follows_an_external_formal_fallback(self):
        with (patch.object(sys, "argv", ["replay_reading.py", "--build", "--input-json", "sample.json"]),
              patch.object(replay.bridges, "find_formal") as find, patch.object(replay, "load_bundle"),
              patch.object(replay, "replay", return_value={}) as run, redirect_stdout(io.StringIO())):
            replay.main()
            find.assert_not_called()
            self.assertEqual(run.call_args.args[1], replay.bridges.REPO / "formal")
            self.assertTrue(run.call_args.kwargs["build"])
            sys.argv.extend(["--formal-dir", str(replay.bridges.REPO)])
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                replay.main()
            run.assert_called_once()

    def test_missing_dependency_guard_fails_even_with_both_axiom_reports(self):
        clean = "\n".join(f"'WenBridges.ReadingFromWen.{name}' does not depend on any axioms"
                          for name in ("blocked", "certified"))
        with tempfile.TemporaryDirectory() as tmp, redirect_stderr(io.StringIO()):
            root = Path(tmp)
            (root / "WenBridges").mkdir()
            for incomplete in (clean, "reading guard passed", "reading guard passed\n" + clean
                               + "\n'other' depends on axioms: [sorryAx]"):
                with patch.object(replay.bridges, "lean", return_value=incomplete), self.assertRaises(SystemExit):
                    replay.bridges.check_reading_example(None, None, root, None, run_args=("src", "dest"))

    def test_invalid_input_produces_no_success_json_or_lean_call(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "handoff.json"
            bad = table(("zero", 0, False))
            path.write_text(json.dumps({"schema": "dao-reading-v1", "before": bad, "current": bad}))
            out = io.StringIO()
            with (patch.object(sys, "argv", ["replay_reading.py", "--input-json", str(path)]),
                  redirect_stdout(out), redirect_stderr(io.StringIO()),
                  patch.object(replay, "check_dao") as check, self.assertRaises(SystemExit)):
                replay.main()
            check.assert_not_called()
            self.assertEqual(out.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
