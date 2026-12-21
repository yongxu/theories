"""Compare yes/no inquiries with direct enumeration of both tables."""

from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from mirror import cli
from mirror.replies import evaluate, inquire
from mirror.tests.test_examples import PARTITIONS, bundle_for, coverage


def binary_tables():
    # A Boolean reply cannot distinguish two tables permitting the same policies.
    tables = {}
    for readings, flags in product(PARTITIONS, product((True, False), repeat=6)):
        before = bundle_for(readings, "ab")["before"]
        rows = before["rows"]
        for i, row in enumerate(rows):
            row["ok"] = {"a": flags[2 * i], "b": flags[2 * i + 1]}
        feasible = frozenset(
            p for p in product("ab", repeat=3)
            if all(row["ok"][a] for row, a in zip(rows, p, strict=True))
            and all(readings[i] != readings[j] or p[i] == p[j]
                    for i, j in combinations(range(3), 2))
        )
        if feasible:
            tables.setdefault(feasible, before)
    return tables


class ReplyTests(unittest.TestCase):
    def test_every_prefix_has_two_realizable_continuations(self):
        # With three independent ternary rows, follow BOTH answers at every fork.
        before = bundle_for(range(3), "abc")["before"]
        base = {r["id"]: "a" for r in before["rows"]}
        policies = [dict(zip(base, p, strict=True)) for p in product("abc", repeat=3)]
        initial = {"schema": "dao-replies-v1", "before": before, "base": base,
                   "replies": [{"policy": base, "accepted": True}]}
        todo = [initial]
        while todo:
            packet = todo.pop()
            result = evaluate(packet)
            if result["kind"] == "ready":
                continue
            self.assertEqual(result["kind"], "pending")
            facts = coverage(r["policy"] for r in packet["replies"] if r["accepted"])
            guaranteed = [p for p in policies if coverage([p]) <= facts]
            self.assertEqual(len(guaranteed), result["guaranteed"])
            for key, verdict in (("ifYes", True), ("ifNo", False)):
                table = result["alternatives"][key]
                self.assertCountEqual([r for g in table for r in g["rows"]], base.keys())

                def admitted(p):
                    return all(any(all(p[r] == a for r in g["rows"]) for a in g["allowed"])
                               for g in table)

                if not verdict:
                    self.assertEqual([p for p in policies if admitted(p)], guaranteed)
                answers = packet["replies"] + [{"policy": result["next"], "accepted": verdict}]
                for answer in answers:
                    self.assertEqual(admitted(answer["policy"]), answer["accepted"])
                todo.append({**packet, "replies": answers})

    def test_cli_requires_the_actual_fallback_and_matching_replies(self):
        before = bundle_for([0, 1], "ab")["before"]
        base = {"r0": "a", "r1": "a"}
        packet = {"schema": "dao-replies-v1", "before": before, "base": base, "replies": []}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "handoff.json"
            for expected, ok in (("aa", True), ("ba", False), ("ab", False), ("bb", True)):
                path.write_text(json.dumps(packet), encoding="utf-8")
                with redirect_stdout(StringIO()) as out:
                    self.assertEqual(cli.main(["replies", "--input-json", str(path), "--json"]), 0)
                proposal = json.loads(out.getvalue())["next"]
                self.assertEqual(proposal, dict(zip(base, expected, strict=True)))
                packet["replies"].append({"policy": proposal, "accepted": ok})
            self.assertEqual(evaluate(packet)["total"], 2)
        replies = packet["replies"]
        self.assertEqual(evaluate({**packet, "replies": [{"policy": base, "accepted": False}]})["kind"],
                         "no_base")
        for invalid in (replies + [None], replies[::-1], [{"policy": base, "accepted": 1}],
                        [{"policy": base, "accepted": None}]):
            with self.assertRaises(ValueError):
                evaluate({**packet, "replies": invalid})
        with self.assertRaises(ValueError):
            evaluate({**packet, "current": before})
        with self.assertRaises(ValueError):
            inquire(before, base, lambda _: "no")
        with self.assertRaises(ValueError):
            inquire(bundle_for([0, 0], "ab")["before"], {"r0": "a", "r1": "b"}, lambda _: True)
        before["rows"][0]["ok"]["b"] = None
        with self.assertRaises(ValueError):
            evaluate(packet)

    def check_intersection(self, before, old, new, base):
        keys = [row["id"] for row in before["rows"]]
        seen = set()

        def policy(p):
            return dict(zip(keys, p, strict=True))

        def ask(proposal):
            self.assertEqual(proposal.keys(), set(keys))
            p = tuple(proposal[r] for r in keys)
            self.assertIn(p, old)
            self.assertNotEqual(p, base)
            self.assertNotIn(p, seen)
            seen.add(p)
            return p in new

        result = inquire(before, policy(base), ask)
        changes = {
            p for p in old
            if len({(a, c) for a, c in zip(base, p, strict=True) if a != c}) == 1
        }
        self.assertEqual(result["kind"], "ready")
        self.assertEqual(result["asked"], len(seen))
        self.assertEqual(result["worstExtra"], len(changes))
        self.assertLessEqual(len(seen), len(changes))
        if new == {base}:
            self.assertEqual(seen, changes)

        common = [policy(p) for p in old & new]
        required = coverage(common)
        minimum = next(k for k in range(1, len(common) + 1)
                       if any(coverage(g) == required for g in combinations(common, k)))
        self.assertEqual(result["total"], len(common))
        self.assertEqual(len(result["examples"]), minimum)
        for example in result["examples"]:
            self.assertIn(example, common)
        facts = coverage(result["examples"])
        actions = [a["id"] for a in before["actions"]]
        decoded = {p for p in product(actions, repeat=len(keys)) if coverage([policy(p)]) <= facts}
        self.assertEqual(decoded, old & new)
        return result

    def test_every_shared_base_on_three_binary_rows(self):
        tables = binary_tables()
        # Choose the rows with both actions, partition those, fix the rest.
        self.assertEqual(len(tables), 8 + 3 * 4 + 3 * 2 * 2 + 5)
        for old, new in product(tables, repeat=2):
            for base in old & new:
                with self.subTest(old=old, new=new, base=base):
                    self.check_intersection(tables[old], old, new, base)

    def test_overlapping_menus_require_five_questions_in_the_worst_case(self):
        before = bundle_for([0, 1], "abcd")["before"]
        before["rows"][0]["ok"]["c"] = False
        before["rows"][1]["ok"]["a"] = False
        old = set(product("abd", "bcd"))
        base = ("d", "d")
        # A single reading at the recipient still allows the joint switch to bb.
        for new in ({base}, {base, ("b", "b")}, old):
            with self.subTest(new=new):
                result = self.check_intersection(before, old, new, base)
                self.assertEqual(result["worstExtra"], 5)

    def test_stop_at_first_missing_reply_even_with_exponentially_many_proposals(self):
        for n, answered in ((3, 1), (128, 0)):
            before = bundle_for(range(n), "ab")["before"]
            base = {f"r{i}": "a" for i in range(n)}
            calls = []

            def ask(proposal):
                self.assertEqual(proposal.keys(), base.keys())
                self.assertLessEqual(set(proposal.values()), {"a", "b"})
                self.assertNotEqual(proposal, base)
                self.assertNotIn(proposal, calls)
                self.assertLessEqual(len(calls), answered)
                calls.append(proposal.copy())
                return False if len(calls) <= answered else None

            result = inquire(before, base, ask)
            self.assertEqual(result["kind"], "pending")
            self.assertEqual(len(calls), answered + 1)
            self.assertEqual(result["next"], calls[-1])
            self.assertEqual(result["asked"], answered)
            self.assertEqual(result["worstExtra"], 2 ** n - 1)
            self.assertNotIn("examples", result)
