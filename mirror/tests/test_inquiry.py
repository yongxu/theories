"""Can one adaptive inquiry recover the initial bit without a reset?"""

from itertools import combinations, product
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from mirror import cli
from mirror.inquiry import evaluate, format_report


def packet(initial, states):
    return {"schema": "dao-inquiry-v1", "question": "Was anything missing?",
            "initial": initial, "states": states}


def subsets(items):
    for size in range(1, len(items) + 1):
        yield from combinations(items, size)


class InquiryTests(unittest.TestCase):
    def check(self, initial, states, depth, first, pairwise):
        result = evaluate(packet(initial, states))
        self.assertEqual(result["kind"], "blocked" if depth is None else "possible")
        self.assertEqual(result["depth"], depth)
        self.assertEqual(result["first"], first)
        self.assertIs(result["pairwise"], pairwise)
        # Check the certificate by going forward, independently of the search.
        nodes = result["nodes"]
        groups = [{tuple(p) for p in node["possible"]} for node in nodes]
        self.assertEqual(groups[0], set(initial.items()))
        for b, node in zip(groups, nodes, strict=True):
            values = {truth for _, truth in b}
            if "answer" in node:
                self.assertEqual(values, {node["answer"]})
                self.assertEqual(node["depth"], 0)
                continue
            self.assertEqual(values, {True, False})
            if node["depth"] is None:
                self.assertEqual(node["trap"].keys(), next(iter(states.values())).keys())
                cases = [(a, r, j) for a, (r, j) in node["trap"].items()]
            else:
                action = node["ask"]
                self.assertEqual(node["follow"].keys(),
                                 {reply for s, _ in b for reply, _ in states[s][action]})
                cases = [(action, r, j) for r, j in node["follow"].items()]
            for action, reply, index in cases:
                successor = {(after, v) for s, v in b for r, after in states[s][action] if r == reply}
                self.assertTrue(successor)
                self.assertEqual(successor, groups[index])
                if node["depth"] is None:
                    self.assertIsNone(nodes[index]["depth"])
                else:
                    self.assertLess(nodes[index]["depth"], node["depth"])

    def test_sometimes_clear_is_different_from_never_clear(self):
        states = {x: {"read": [["?", x]]} for x in "ab"}
        task = packet({"a": False, "b": True}, states)
        result = evaluate(task)
        self.assertEqual(result["evidence"], {})
        self.assertIn("没有任何可达", format_report(task, result))
        for x in "ab":
            states[x]["read"].append([x, "a"])
        result = evaluate(task)
        self.assertEqual(result["kind"], "blocked")
        self.assertEqual(result["evidence"], {"yes": [["read", "b"]], "no": [["read", "a"]]})
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "inquiry.json"
            path.write_text(json.dumps(task), encoding="utf8")
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(cli.main(["inquiry", "--input-json", str(path), "--json"]), 0)
            self.assertEqual(json.loads(out.getvalue()), result)

    def test_incomplete_models_cannot_certify(self):
        for bad in ({}, {"ask": []}, {"read": [["ok", "absent"]]}, {"read": []}):
            with self.assertRaises(ValueError):
                evaluate(packet({"a": False, "b": True}, {"a": {"read": [["?", "b"]]}, "b": bad}))

    def test_erasing_question_needs_all_candidates_to_exhibit_failure(self):
        for n in range(2, 6):
            sites = [f"s{i}" for i in range(n)]
            initial = {"clear": False, **dict.fromkeys(sites, True)}
            # Inspect all but i. Every inspection consumes every original.
            states = {
                s: {i: [["yes" if s in sites and s != i else "no", "spent"]] for i in sites}
                for s in (*initial, "spent")
            }
            for group in subsets(initial):
                with self.subTest(n=n, group=group):
                    before = {s: initial[s] for s in group}
                    if len(set(before.values())) == 1:
                        self.check(before, states, 0, {}, True)
                    else:
                        first = {i: None if i in group else 1 for i in sites}
                        self.check(before, states, None if len(group) == n + 1 else 1, first, True)

    def test_all_two_step_policies_against_225_tables(self):
        # After the first reply, a always says no. Its rivals can say yes
        # only to the question named by their hidden successor. Then all merge.
        tables = [list(t) for t in subsets([[r, q] for r, q in product("lr", "xy")])]
        policies = [dict(zip("lr", qs)) for qs in product("xy", repeat=2)]
        for b, c in product(tables, repeat=2):
            states = {
                "a": {"x": [["l", "spent"], ["r", "spent"]], "y": [["l", "spent"]]},
                "b": {"x": b, "y": b},
                "c": {"x": c, "y": [[r, "y" if q == "x" else "x"] for r, q in c]},
            }
            for s in ("x", "y", "spent"):
                states[s] = {q: [["yes" if s == q else "no", "spent"]] for q in "xy"}

            def forced_depth(action, rivals):
                neutral = {r for r, _ in states["a"][action]}
                tied = [(r, q) for s in rivals for r, q in states[s][action] if r in neutral]
                if not tied:
                    return 1
                if any(all(policy[r] == q for r, q in tied) for policy in policies):
                    return 2
                return None

            with self.subTest(b=b, c=c):
                first = {q: forced_depth(q, "bc") for q in "xy"}
                depth = min((d for d in first.values() if d is not None), default=None)
                pairs = all(any(forced_depth(q, s) for q in "xy") for s in "bc")
                self.check({"a": False, "b": True, "c": True}, states, depth, first, pairs)

    def test_reading_has_one_window_and_must_arrive_in_bounded_time(self):
        initial = {"a": False, "b": True}
        lost = [["closed", "spent"]]
        states = {"spent": {"wait": lost, "read": lost}}
        for s in initial:
            states[s] = {"wait": [["now", s + "0"], ["later", s + "2"]], "read": lost}
            states[s + "2"] = {"wait": [["tick", s + "1"]], "read": lost}
            states[s + "1"] = {"wait": [["tick", s + "0"]], "read": lost}
            states[s + "0"] = {"wait": lost, "read": [[s, "spent"]]}
        self.check(initial, states, 4, {"wait": 4, "read": None}, True)
        limited = evaluate(packet(initial, states), limit=1)
        self.assertEqual(limited["kind"], "unknown")
        self.assertIsNone(limited["depth"])
        self.assertIsNone(limited["pairwise"])

        # A visible delay preserves the chance to read, but can repeat forever.
        for s in initial:
            states[s + "2"]["wait"].append(["delay", s + "2"])
        self.check(initial, states, None, {"wait": None, "read": None}, False)
