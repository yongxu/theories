"""AI-written runner tests using only synthetic policies and journal development jobs."""

import itertools
import json
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import run
from workloads import jobs


DEV = run.Case("journal", "fifo_pair", "b", "preserve", True, 2, "standard", "lean")


def public(witness=True, grant=True, budget=2):
    return {"witness": witness, "grant_b": grant, "budget": budget}


def profile_rows():
    return [
        {"witness": w, "grant_b": g, "omit_b": omit, "value": 2, "cost": 2,
         "policy": run.inspect_then(("a", "b", "both")) if omit else run.stop("a")}
        for w, g, omit in itertools.product((False, True), repeat=3)
    ]


def profiles():
    return {(p["witness"], p["grant_b"], p["omit_b"]): p for p in profile_rows()}


class RunnerTests(unittest.TestCase):
    def test_scopes_and_marker_sensitivity(self):
        policies = list(run.cases("all", "policies"))
        paths = list(run.cases("all", "paths"))
        self.assertEqual((len(set(policies)), len(set(paths))), (768, 1152))
        self.assertEqual(set(c.arm for c in paths if c.backend == "journal"), set(run.PATH_ARMS))
        self.assertEqual(len(list(run.cases("journal", "policies"))), 256)
        self.assertEqual(run.controller("native", {}, public())["branches"]["b"], run.stop("b"))
        self.assertEqual(run.controller("native", {}, public(False, True, 3)), run.stop("both"))
        self.assertEqual(run.controller("native", {}, public(False, True, 2)), run.stop("a"))
        self.assertEqual(run.controller("native", {}, public(True, False, 3)), run.stop("a"))

    def test_lean_follows_actual_receipt_even_on_unpriced_branch(self):
        row = run.run_one(replace(DEV, variant="omit_b"), profiles(), jobs)
        self.assertNotEqual(row["old_pid"], row["new_pid"])
        self.assertTrue(row["retired_before_new"])
        self.assertEqual((row["old_exit"], row["new_exit"]), (0, 0))
        self.assertEqual(row["old"], {"repaired": True, "credits_left": 1, "completed": 1,
                                      "ordinary_delivered": 0, "blocked_before": 1})
        self.assertEqual(row["query"], {"tick": 1, "receipt": "b"})
        self.assertEqual(row["choice"], "b")
        self.assertEqual(row["certificate"], 2)
        self.assertEqual(row["effects"][0]["worker"], row["old_pid"])
        self.assertEqual([e["id"] for e in row["effects"][1:]],
                         [job["id"] for job in row["pending"] + row["fresh"]])
        self.assertTrue(all(e["worker"] == row["new_pid"] for e in row["effects"][1:]))

    def test_unknown_receipt_and_forced_action_with_substitution(self):
        unknown = run.run_one(replace(DEV, variant="omit_b", repair="spend"), profiles(), jobs)
        self.assertEqual(unknown["query"]["receipt"], "unknown")
        self.assertEqual(unknown["choice"], "both")
        row = run.run_one(replace(DEV, variant="substitute", arm="direct-b"), profiles(), jobs)
        self.assertIsNone(row["query"])
        self.assertEqual(row["choice"], "b")
        self.assertEqual(row["applied"]["executed"], ["a"])
        self.assertEqual(row["certificate"], 2)
        self.assertEqual(len(row["effects"]), 1)

    def test_profile_file_must_contain_every_flag_and_receipt(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "fixture.json"
            rows = profile_rows()
            path.write_text(json.dumps({"profiles": rows}))
            self.assertEqual(run.load_profiles(path), profiles())
            path.write_text(json.dumps({"profiles": rows[:-1]}))
            with self.assertRaises(ValueError):
                run.load_profiles(path)
            del rows[-1]["policy"]["branches"]["b"]
            path.write_text(json.dumps({"profiles": rows}))
            with self.assertRaises(ValueError):
                run.load_profiles(path)

    def test_bad_worker_cannot_publish_partial_rows_or_replace_existing_file(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            script = directory / "bad.py"
            script.write_text("print('malformed')\n")
            path = directory / "runs.jsonl"

            def broken_rows():
                yield {"prior": 3}
                yield run.run_one(DEV, profiles(), jobs, script=script)

            with self.assertRaises(RuntimeError):
                run.write_rows(path, broken_rows())
            self.assertFalse(path.exists())
            self.assertEqual(list(directory.iterdir()), [script])
            run.write_rows(path, [{"prior": 5}, {"prior": 2}])
            with self.assertRaises(FileExistsError):
                run.write_rows(path, [])
            self.assertEqual([json.loads(s) for s in path.read_text().splitlines()], [{"prior": 5}, {"prior": 2}])

    def test_unframed_replies_duplicate_fields_and_extra_output_fail(self):
        for malformed in (b"{}", b"{}\n{}\n", b'{"k":1,"k":2}\n', b'{"k":NaN}\n'):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                run.one_reply(malformed)


if __name__ == "__main__":
    unittest.main()
