"""Finite handoffs must preserve both the old reader and the limits of its evidence."""

from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from mirror import cli, reading, thermometer


def case(key, east, west, ramp, answer):
    return {"id": key, "label": f"情形 {key}", "answer": answer,
            "values": {"east": east, "west": west, "ramp": ramp}}


def doors():
    old = {
        "question": "推车可进吗？", "observer": "门牌", "scope": "西门不可单开",
        "columns": [{"id": "east", "label": "东门开"}, {"id": "west", "label": "西门开"},
                    {"id": "ramp", "label": "坡道可用"}],
        "visible": ["east", "west"],
        "rows": [case("closed", False, False, True, False),
                 case("east", True, False, True, False),
                 case("both", True, True, True, True)],
    }
    current = deepcopy(old)
    current["scope"] = "西门可单开，坡道可封修"
    current["rows"].extend([case("west", False, True, True, True),
                            case("repair", True, True, False, False)])
    return {"schema": "dao-reading-v1", "before": old, "current": current}


class ReadingTests(unittest.TestCase):
    def test_familiar_record_can_fail_after_an_unseen_one(self):
        bundle = doors()
        original = deepcopy(bundle)
        with patch.object(thermometer, "probe_observation_split",
                          wraps=thermometer.probe_observation_split) as probe:
            result = reading.evaluate(bundle)
        self.assertEqual(probe.call_count, 2)
        self.assertEqual(bundle, original)
        self.assertEqual(result["before"], {
            "kind": "rule", "probe": "UNMAPPED_YET", "witness": None, "unresolved": [],
            "rule": [{"seen": [False, False], "answer": False},
                     {"seen": [True, False], "answer": False},
                     {"seen": [True, True], "answer": True}],
        })
        self.assertEqual(result["current"], {
            "kind": "split", "probe": "SPLIT", "witness": ["both", "repair"],
            "unresolved": [], "rule": [],
        })
        self.assertEqual(result["replay"], [
            {"id": "closed", "output": False, "status": "correct"},
            {"id": "east", "output": False, "status": "correct"},
            {"id": "both", "output": True, "status": "correct"},
            {"id": "west", "output": None, "status": "unseen"},
            {"id": "repair", "output": True, "status": "wrong"},
        ])

    def test_new_reader_preserves_old_mistake_and_deduplicates_in_input_order(self):
        bundle = doors()
        replay = reading.evaluate(bundle)["replay"]
        current = bundle["current"]
        current["visible"] = ["ramp", "west"]
        current["columns"].reverse()
        current["rows"][0]["values"]["east"] = None
        result = reading.evaluate(bundle)
        self.assertEqual(result["current"]["rule"], [
            {"seen": [True, False], "answer": False},
            {"seen": [True, True], "answer": True},
            {"seen": [False, True], "answer": False},
        ])
        self.assertEqual(result["replay"][0], {"id": "closed", "output": None, "status": "unknown"})
        self.assertEqual(result["replay"][1:], replay[1:])

    def test_unknowns_do_not_supply_evidence_or_hide_another_split(self):
        bundle = doors()
        current = bundle["current"]
        current["visible"] = ["west", "east"]
        current["rows"][2]["answer"] = None
        current["rows"][3]["values"]["west"] = None
        result = reading.evaluate(bundle)
        self.assertEqual(reading.project(current), [
            {"id": "closed", "seen": [False, False], "answer": False},
            {"id": "east", "seen": [False, True], "answer": False},
            {"id": "repair", "seen": [True, True], "answer": False},
        ])
        self.assertEqual(result["current"], {
            "kind": "pending", "probe": "UNMAPPED_YET", "rule": [],
            "witness": None, "unresolved": ["both", "west"],
        })
        self.assertEqual(result["replay"][2], {"id": "both", "output": True, "status": "unknown"})
        current["rows"].extend([case("open", True, True, None, True),
                                case("later", None, False, False, True)])
        updated = reading.evaluate(bundle)["current"]
        self.assertEqual(updated["kind"], "split")
        self.assertEqual(updated["unresolved"], ["both", "west", "later"])
        self.assertEqual(updated["witness"], ["open", "repair"])
        self.assertEqual(updated["rule"], [])

    def test_first_conflicting_yes_then_its_first_no_matches_lean(self):
        bundle = doors()
        rows = bundle["current"]["rows"]
        rows.insert(3, case("other", False, False, True, True))
        rows.append(case("again", True, True, True, False))
        self.assertEqual(reading.evaluate(bundle)["current"]["witness"], ["both", "repair"])

    def test_empty_visibility_does_not_add_a_secret_answer_column(self):
        bundle = doors()
        bundle["before"]["visible"] = []
        bundle["before"]["rows"] = bundle["before"]["rows"][:2]
        bundle["current"]["visible"] = []
        result = reading.evaluate(bundle)
        self.assertEqual(result["before"]["rule"], [{"seen": [], "answer": False}])
        self.assertEqual(result["current"]["witness"], ["both", "closed"])
        self.assertEqual(result["replay"][2], {"id": "both", "output": False, "status": "wrong"})

    def test_column_ids_can_coincide_with_metadata_names(self):
        bundle = doors()
        current = bundle["current"]
        current["columns"] = [{"id": "id", "label": "东"}, {"id": "answer", "label": "西"}]
        current["visible"] = ["id", "answer"]
        for row in current["rows"]:
            row["values"] = {"id": row["values"]["east"], "answer": row["values"]["west"]}
        result = reading.evaluate(bundle)
        self.assertEqual(result["current"]["witness"], ["both", "repair"])
        self.assertTrue(all(r["status"] == "unknown" and r["output"] is None for r in result["replay"]))

    def test_changed_meaning_retains_outputs_but_suspends_scoring(self):
        for key in ("question", "observer", "column"):
            with self.subTest(key=key):
                bundle = doors()
                current = bundle["current"]
                if key == "column":
                    current["columns"][1]["label"] = "另一扇门"
                else:
                    current[key] += "改"
                current["rows"][1]["answer"] = None
                replay = reading.evaluate(bundle)["replay"]
                self.assertEqual([r["output"] for r in replay], [False, False, True, None, True])
                self.assertEqual({r["status"] for r in replay}, {"changed"})
        bundle = doors()
        bundle["current"]["columns"][2]["label"] = "不在旧读数里的列"
        self.assertEqual(reading.evaluate(bundle)["replay"][-1]["status"], "wrong")

    def test_missing_old_column_is_unknown_even_if_a_host_has_a_builtin_of_that_name(self):
        bundle = doors()
        before = bundle["before"]
        before["columns"][1]["id"] = "constructor"
        before["visible"] = ["constructor"]
        for row in before["rows"]:
            row["values"]["constructor"] = row["values"].pop("west")
        result = reading.evaluate(bundle)
        self.assertEqual(len(result["replay"]), 5)
        self.assertEqual({r["status"] for r in result["replay"]}, {"unknown"})

    def test_no_known_answers_yields_no_reader_and_no_scores(self):
        bundle = doors()
        current = bundle["current"]
        for row in current["rows"]:
            row["answer"] = None
        result = reading.evaluate(bundle)
        self.assertEqual(reading.project(current), [])
        self.assertEqual(result["current"]["kind"], "pending")
        self.assertEqual(result["current"]["rule"], [])
        # Even without a reference answer we can observe the old program abstain.
        self.assertEqual([r["status"] for r in result["replay"]],
                         ["unknown", "unknown", "unknown", "unseen", "unknown"])
        self.assertIn("待补 本题答案", reading.format_report(bundle, result))

    def test_no_replay_from_partial_or_conflicting_old_table(self):
        bundle = doors()
        bundle["before"]["rows"][0]["answer"] = None
        self.assertEqual(reading.evaluate(bundle)["replay"], [])
        bundle["before"] = deepcopy(bundle["current"])
        self.assertEqual(reading.evaluate(bundle)["replay"], [])


class ReadingFileTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "reading.json"

    def test_cli_json_text_and_errors(self):
        self.path.write_text(json.dumps(doors()), encoding="utf-8")
        command = ["reading", "--input-json", str(self.path)]
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.main(command + ["--json"]), 0)
        self.assertEqual(json.loads(out.getvalue()), reading.evaluate(doors()))
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.main(command), 0)
        for phrase in ("推车可进吗？", "UNMAPPED_YET", "同读异答", "未见读数", "答错"):
            self.assertIn(phrase, out.getvalue())
        self.path.write_text("{}", encoding="utf-8")
        with redirect_stderr(StringIO()) as err, redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.main(command + ["--json"]), 2)
        self.assertEqual(out.getvalue(), "")
        self.assertIn("bundle", err.getvalue())

    def test_exact_file_text_and_table_limits(self):
        bundle = doors()
        current = bundle["current"]
        current["question"] = "🚪" * 500
        keys = ["a" * 32] + [f"c{n}" for n in range(11)]
        current["columns"] = [{"id": c, "label": c} for c in keys]
        current["visible"] = keys
        current["rows"] = [{"id": f"r{n}", "label": "情形", "answer": True,
                            "values": dict.fromkeys(keys, False)} for n in range(128)]
        raw = json.dumps(bundle, ensure_ascii=False).encode("utf-8").ljust(1 << 20)
        self.path.write_bytes(raw)
        self.assertEqual(reading.load_bundle(self.path), bundle)
        self.path.write_bytes(raw + b" ")
        with self.assertRaisesRegex(ValueError, "1 MiB"):
            reading.load_bundle(self.path)

    def test_rejects_invalid_bytes_nested_duplicates_and_bad_json(self):
        raw = json.dumps(doors()).encode("utf-8")
        for invalid in (b"\xff", raw + raw, b"[" * 2000,
                        raw.replace(b'"east": false', b'"east": true, "east": false', 1)):
            with self.assertRaises(ValueError):
                self.path.write_bytes(invalid)
                reading.load_bundle(self.path)

    def test_rejects_bad_fields_types_and_bounds_before_projection(self):
        current = doors()["current"]
        invalid = [
            ("", "schema", "dao-reading-v2"), ("", "replay", []), ("", "before", []),
            ("current", "extra", True), ("current", "question", " \u3000\u0085"),
            ("current", "observer", "\ud800"), ("current", "scope", "乐" * 501),
            ("current", "columns", []), ("current", "columns", current["columns"] * 5),
            ("current", "rows", []), ("current", "rows", current["rows"] * 26),
            ("current", "visible", ["east", "east"]), ("current", "visible", ["other"]),
            ("current", "visible", [[]]), ("current", "visible", "east"),
            ("columns", "id", "west"), ("columns", "id", "X"), ("columns", "label", ""),
            ("columns", "extra", False), ("rows", "label", None), ("rows", "extra", False),
            ("rows", "id", "east"), ("rows", "id", "a" * 33), ("rows", "id", "x\n"),
            ("rows", "id", "门"), ("rows", "values", {}), ("rows", "answer", 0),
            ("values", "extra", None), ("values", "east", 1), ("values", "ramp", "true"),
        ]
        for where, key, value in invalid:
            with self.subTest(where=where, key=key, value=str(value)[:20]):
                bundle = doors()
                snap = bundle["current"]
                parts = {"": bundle, "current": snap, "columns": snap["columns"][0],
                         "rows": snap["rows"][0], "values": snap["rows"][0]["values"]}
                parts[where][key] = value
                self.path.write_text(json.dumps(bundle), encoding="utf-8")
                with self.assertRaises(ValueError):
                    reading.load_bundle(self.path)
