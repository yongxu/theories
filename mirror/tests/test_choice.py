"""Compare whole row policies, including the ones never chosen for replay."""

from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from itertools import combinations, product
import json
from pathlib import Path
import unittest

from mirror import choice, cli, response


REHEARSAL = Path(__file__).resolve().parents[2] / "wen/web/response-rehearsal.json"


def tiny_tables():
    """Enumerate each completion and every assignment to the two rows directly."""
    actions = ("am", "pm")
    for split, flags in product((True, False), product((True, False, None), repeat=4)):
        table = {
            "observer": "订场人", "question": "订哪场？", "scope": "只能订一次",
            "columns": [{"id": "lamp", "label": "灯亮"}], "visible": ["lamp"] if split else [],
            "actions": [{"id": a, "label": a} for a in actions],
            "rows": [{"id": r, "label": r, "values": {"lamp": r == "a"},
                      "ok": dict(zip(actions, pair, strict=True))}
                     for r, pair in (("a", flags[:2]), ("b", flags[2:]))],
        }
        fillings = [(True, False) if f is None else (f,) for f in flags]
        policies = [
            {(actions[i], actions[j]) for i, j in product(range(2), repeat=2)
             if ok[i] and ok[j + 2] and (split or i == j)}
            for ok in product(*fillings)
        ]
        yield table, set.intersection(*policies), set.union(*policies)


class ChoiceTests(unittest.TestCase):
    def test_all_pairs_of_two_row_two_action_tables(self):
        kinds = {(False, False): "same", (True, False): "lost",
                 (False, True): "gained", (True, True): "mixed"}
        for old, new in product(tiny_tables(), repeat=2):
            bundle = {"schema": "dao-response-v1", "before": old[0], "current": new[0]}
            result = choice.compare(bundle)
            for direction, source, target in (("lost", old, new), ("gained", new, old)):
                _, certain, possible = source
                table, other_certain, other_possible = target
                witnesses = certain - other_possible
                expected = True if witnesses else False if possible <= other_certain else None
                report = result[direction]
                self.assertIs(report["exists"], expected, bundle)
                if witnesses:
                    policy = report["policy"]
                    self.assertEqual(policy.keys(), {"a", "b"})
                    self.assertIn((policy["a"], policy["b"]), witnesses, bundle)
                    rows = report["rows"]
                    if len(rows) == 1:
                        rejected = next(r for r in table["rows"] if r["id"] == rows[0])
                        self.assertIs(rejected["ok"][policy[rows[0]]], False, bundle)
                    else:
                        self.assertCountEqual(rows, ("a", "b"))
                        self.assertFalse(table["visible"])
                        self.assertNotEqual(policy["a"], policy["b"])
                else:
                    self.assertFalse(report["policy"], bundle)
            flags = result["lost"]["exists"], result["gained"]["exists"]
            self.assertEqual(result["kind"], kinds.get(flags, "pending"), bundle)

    def test_noon_replays_correctly_but_three_other_policies_disappear(self):
        bundle = response.load_bundle(REHEARSAL)
        old = bundle["before"]
        old["actions"].insert(0, old["actions"].pop(1))
        bundle["current"] = deepcopy(old)
        old["visible"] = ["early"]
        replay = response.evaluate(bundle)
        for side in ("before", "current"):
            self.assertEqual(replay[side]["kind"], "rule")
        self.assertEqual(replay["replay"], [
            {"id": r, "output": "noon", "status": "correct"} for r in ("a", "b")
        ])
        result = choice.compare(bundle)
        self.assertEqual(result["kind"], "lost")
        self.assertEqual(result["restore"], {"kind": "try", "sets": [["early"]]})
        self.assertIn(result["lost"]["policy"], [
            {"a": "morning", "b": "noon"}, {"a": "noon", "b": "evening"},
            {"a": "morning", "b": "evening"},
        ])

    def test_repairs_preserve_every_old_policy_not_just_one_witness(self):
        path = REHEARSAL.with_name("response-adapter.json")
        bundle = response.load_bundle(path)
        bundle["before"], bundle["current"] = bundle["current"], bundle["before"]
        table = bundle["current"]
        table["visible"] = []
        for key in ("same", "either", "incomplete"):
            table["columns"].append({"id": key, "label": key})
        for r in table["rows"]:
            v = r["values"]
            v.update(same=v["usb_c"], either=v["usb_c"] != v["hdmi"], incomplete=None)
        found = choice.compare(bundle)["restore"]["sets"]
        # Enumerate all subsets and independently check the resulting policies.
        minimal = []
        for size in range(5):
            for subset in combinations(["usb_c", "hdmi", "same", "either"], size):
                table["visible"] = list(subset)
                if response.evaluate(bundle)["current"]["kind"] == "rule":
                    if not any(set(s) <= set(subset) for s in minimal):
                        minimal.append(list(subset))
        self.assertCountEqual(found, minimal)
        table["visible"] = []
        first = table["rows"][0]
        readings = first["values"]
        table["rows"][0]["values"] = dict(table["rows"][1]["values"])
        first["ok"]["c_hdmi"] = None
        self.assertEqual(choice.compare(bundle)["restore"]["kind"], "indistinguishable")
        first["values"] = readings
        table["rows"][1]["ok"]["c_vga"] = False
        for _ in range(2):
            self.assertEqual(choice.compare(bundle)["restore"]["kind"], "unavailable")
            table["rows"].reverse()
        table["rows"][1]["ok"]["c_vga"] = True
        for value, kind in ((None, "unknown"), (False, "unavailable")):
            first["ok"]["c_hdmi"] = value
            self.assertEqual(choice.compare(bundle)["restore"]["kind"], kind)

    def test_inverted_signal_needs_a_new_rule_for_the_same_choices(self):
        bundle = response.load_bundle(REHEARSAL)
        old = bundle["before"]
        old["visible"] = ["early"]
        for r in old["rows"]:
            r["ok"]["noon"] = False
        bundle["current"] = deepcopy(old)
        for r in bundle["current"]["rows"]:
            r["values"]["early"] = not r["values"]["early"]
        self.assertTrue(all(x["status"] == "wrong" for x in response.evaluate(bundle)["replay"]))
        self.assertEqual(choice.compare(bundle)["kind"], "same")

    def test_cli_keeps_the_response_wire_and_returns_a_checked_policy(self):
        path = REHEARSAL.with_name("response-adapter.json")
        args = ["response", "--choices", "--input-json", str(path)]
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.main(args + ["--json"]), 0)
        result = json.loads(out.getvalue())
        self.assertEqual(result["kind"], "gained")
        self.assertEqual(result, choice.compare(response.load_bundle(path)))
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.main(args), 0)
        self.assertIn("可见读数相同", out.getvalue())

    def test_crossing_groups_with_identical_menus(self):
        bundle = response.load_bundle(REHEARSAL)
        current = bundle["current"]
        current["visible"] = ["early"]
        for row in current["rows"]:
            row["ok"] = dict.fromkeys(row["ok"], True)
        bundle["before"] = deepcopy(current)
        current["rows"].reverse()
        current["actions"].reverse()
        self.assertEqual(choice.compare(bundle)["kind"], "same")
        current["rows"][0]["values"]["early"] = False  # {a,c}|{b} becomes {a}|{b,c}
        result = choice.compare(bundle)
        self.assertEqual(result["kind"], "mixed")
        lost, gained = result["lost"]["policy"], result["gained"]["policy"]
        self.assertEqual(lost["a"], lost["c"])
        self.assertNotEqual(lost["b"], lost["c"])
        self.assertEqual(gained["b"], gained["c"])
        self.assertNotEqual(gained["a"], gained["c"])

    def test_unaligned_or_missing_visible_reading_withholds_both_directions(self):
        for field in ("observer", "question", "scope", "rows", "actions", "extra", "missing"):
            with self.subTest(field=field):
                bundle = response.load_bundle(REHEARSAL)
                current = bundle["current"]
                if field != "extra":
                    current["rows"].pop()
                if field in ("rows", "actions"):
                    current[field][0]["label"] += "改"
                elif field == "missing":
                    current["rows"][0]["values"]["early"] = None
                    self.assertEqual(choice.compare(bundle)["kind"], "same")
                    current["visible"] = ["early"]
                elif field != "extra":
                    current[field] += "改"
                result = choice.compare(bundle)
                self.assertEqual(result["kind"], "pending")
                self.assertIsNone(result["lost"]["exists"])
                self.assertIsNone(result["gained"]["exists"])
