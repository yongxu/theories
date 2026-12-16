"""Adversarial checks of the two-stage proof and of the evidence changing a rule."""

from copy import deepcopy
from io import StringIO
import json
import unittest
from unittest.mock import patch

import carry
import crossing
import decisions
import halves
from handover import Inquiry
import powers
import receipts
from report import records
import second
from two_cases import two_bits, visitor


class TwoStages(unittest.TestCase):
    def test_quantifier_order(self):
        for titles in [["0"], ["1"]]:
            self.assertTrue(Inquiry(two_bits(titles)).solve()["possible"])
        task = Inquiry(two_bits(["0", "1"]))
        submission = json.loads(json.dumps(task.solve()))
        self.assertFalse(submission["possible"])
        with patch("handover.result", side_effect=AssertionError("auditor searched")):
            self.assertFalse(task.check(submission)["possible"])

    def test_all_omissions_are_required(self):
        task = Inquiry(visitor())
        bad = task.solve()
        self.assertFalse(bad["possible"])
        reason = bad["certificate"]
        self.assertEqual(len(reason["clash"]["via"]), 3)
        self.assertEqual(len(reason["omit"]), 3)
        for field, value in (("word", "other"), ("via", []), ("question", "unasked")):
            changed = deepcopy(bad)
            changed["certificate"]["clash"][field] = value
            with self.assertRaises(ValueError):
                task.check(changed)
        reason["omit"].pop()
        with self.assertRaises(ValueError):
            task.check(bad)

    def test_only_actual_histories_but_all_of_them(self):
        task = Inquiry(visitor(2))
        good = task.solve()
        self.assertTrue(good["possible"])
        self.assertFalse(Inquiry(visitor(2, identify=True)).solve()["possible"])
        self.assertFalse(Inquiry(visitor(3, informed=False)).solve()["possible"])
        for altered in ("word", "question", "now", "opposite", "different"):
            test = deepcopy(good)
            cert = test["certificate"]
            if altered == "word":
                cert["then"]["visit"].popitem()
            if altered == "question":
                cert["then"].clear()
            if altered == "now":
                cert["today"]["then"].popitem()
            if altered == "opposite":
                test["possible"] = False
            if altered == "different":
                cert["today"]["then"] = {x: {"reply": "0"} for x in ("0", "1", "2")}
            with self.assertRaises(ValueError):
                task.check(test)

    def test_missing_successor_is_not_delivery(self):
        v = visitor(2)
        for k in v["now"]["replies"]:
            v["now"]["rows"][2]["give"][k] = []
        self.assertTrue(decisions.result(v["now"])["possible"])
        self.assertFalse(Inquiry(v).solve()["possible"])
        v["now"]["rows"][2]["give"].pop("0")
        with self.assertRaises(ValueError):
            Inquiry(v)

    def test_no_confused_fields(self):
        with self.assertRaises(ValueError):
            decisions.read_unique(StringIO('{"a":true,"a":false}'))
        v = visitor(2)
        v["later"]["rows"][0]["accept"]["visit"] = "12"
        with self.assertRaises(ValueError):
            Inquiry(v)
        v = visitor(2)
        v["now"]["rows"][1]["give"]["0"] = [True]
        with self.assertRaises(ValueError):
            Inquiry(v)

    def test_amounts_and_conventions(self):
        for mode in ("first", "last", "short", "uncertain"):
            free = mode in ("first", "last")
            minimum = 97 if free else 129
            self.assertEqual(crossing.minimum(mode), minimum)
            self.assertEqual(crossing.minimum(mode, allow=False), 97 if free else None)
            self.assertEqual(crossing.minimum(mode, "shelter"), 97)
            for amount in (96, 97, 124, 128, 129, 252):
                case = Inquiry(crossing.question(amount, mode))
                self.assertEqual(case.solve()["possible"], amount >= minimum)
        a, b = crossing.receipt()
        self.assertLess(a["half"]["whole"], b["half"]["whole"])


class Practice(unittest.TestCase):
    def test_old_window_missed_reverse_order(self):
        _, early = powers.previous()
        counts = early["counts"]
        self.assertEqual([counts[k] for k in ("keep/flip", "flip/keep", "deliver")], [54, 26, 80])

    def test_hidden_agreement(self):
        rows = records("turn")["trials"]
        note, swapped = carry.issue()
        for t in rows:
            self.assertEqual(t["answers"], powers.inspect(t))
            z = carry.question(t, (note, swapped))
            self.assertEqual(json.loads(json.dumps(z)), t["reader"])
        self.assertEqual(carry.scores(rows)["lost"], [8, 36, 67, 83, 103, 122])
        old = rows[8]
        self.assertTrue(old["answers"]["tell"])
        self.assertEqual(old["reader"]["clashing"], [[2, 3]])
        self.assertFalse(old["reader"]["allFour"])
        # Two errors of diagnosis. Three harmful actions. One underlying sample.
        cluster = [rows[i]["children"][2] for i in (32, 33, 35)]
        self.assertEqual(len({c["attempt"]["receipt"][0] for c in cluster}), 1)
        self.assertTrue(all(c["uses"]["review"]["quality"] < 0 for c in cluster))
        self.assertTrue(rows[33]["reader"]["proposed"][2]["cautious"])

    def test_no_authorization_or_funds(self):
        def forbidden():
            self.fail("unpaid observations")

        self.assertEqual(second.classes([]), dict(word=[], use=[]))
        z = second.decide(second.classes([]), "keep", 33, 252, b"", forbidden)
        self.assertTrue(z["issued"]["again"])
        z = second.decide(dict(word=[], use=[("flip", 33)]), "flip", 33, 95, b"", forbidden)
        self.assertFalse(z["issued"]["again"])
        self.assertTrue(z["issued"]["word"])
        for b in (64, 96, 124, 128):
            self.assertFalse(halves.rule("disagree", [False, True], b, forbidden))
        self.assertTrue(halves.rule("disagree", [True, True], 64, forbidden))
        self.assertTrue(halves.rule("disagree", [False, True], 129, lambda: "keep"))
        self.assertFalse(halves.rule("disagree", [True, False], 129, lambda: "unresolved"))

    def test_protect_older_failures(self):
        old = records("second")
        self.assertFalse(old["summary"]["verdicts"]["S2a"])
        self.assertEqual(old["summary"]["events"]["rescued"], 3)
        entry = old["trials"][19]["children"][2]
        z = entry["revision"]
        self.assertFalse(z["issued"]["again"])
        self.assertTrue(second.passes(z["next"]["original"]))
        self.assertFalse(second.passes(z["next"]["reduced"]))
        z["next"]["reduced"][0]["end"] += 32
        with self.assertRaisesRegex(ValueError, "unpaid"):
            receipts.verify(old, "second")

    def test_same_price_different_use(self):
        new = records("halves")
        data = new["summary"]
        self.assertTrue(data["verdicts"]["L3"])
        self.assertFalse(data["verdicts"]["L2b"])
        self.assertEqual(len(data["comparisons"]["again-disagree"]["good"]), 12)
        self.assertEqual(len(data["comparisons"]["disagree-again"]["good"]), 48)
        old, a, b = [data["results"][k] for k in ("old", "again", "disagree")]
        self.assertEqual((old["bad"], a["bad"], b["bad"]), (2, 2, 2))
        self.assertEqual((old["loss"], a["loss"], b["loss"]), (0, 48, 28))
        # No released item in the targeted class was harmful, even before the intervention.
        self.assertEqual(old["unsafe"], 0)


if __name__ == "__main__":
    unittest.main()
