"""Check the shortest complete demonstrations against direct policy enumeration."""

from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from itertools import combinations, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from mirror import choice, cli, response
from mirror.choice_examples import exercise, learn_common, plan, recombine, revise


PARTITIONS = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2)]


def bundle_for(readings, actions):
    bits = [f"bit{i}" for i in range(max(1, max(readings).bit_length()))]
    before = {
        "question": "选哪项？", "observer": "来客", "scope": "按灯号选择",
        "columns": [{"id": b, "label": b} for b in bits], "visible": bits,
        "actions": [{"id": a, "label": a} for a in actions],
        "rows": [{"id": f"r{i}", "label": f"情形 {i}",
                  "values": {b: bool(code & (1 << j)) for j, b in enumerate(bits)},
                  "ok": dict.fromkeys(actions, True)}
                 for i, code in enumerate(readings)],
    }
    return {"schema": "dao-response-v1", "before": before, "current": deepcopy(before)}


def coverage(policies):
    facts = set()
    for policy in policies:
        facts.update(("action", r, a) for r, a in policy.items())
        facts.update(("split", r, s) for r, s in combinations(sorted(policy), 2)
                     if policy[r] != policy[s])
    return facts


class ExampleTests(unittest.TestCase):
    def test_blind_plans_detect_the_same_losses_as_direct_comparison(self):
        tables = []
        for split, flags in product((True, False), product((True, False), repeat=4)):
            source = bundle_for([0, int(split)], "ab")["before"]
            for i, row in enumerate(source["rows"]):
                row["ok"] = dict(zip("ab", flags[2 * i:2 * i + 2], strict=True))
            tables.append(source)
        for old, new in product(tables, repeat=2):
            bundle = {"schema": "dao-response-v1", "before": old, "current": new}
            checked = exercise(bundle, "a")
            if checked["kind"] != "ready":
                continue
            expected = choice.compare(bundle)["lost"]["exists"]
            self.assertEqual(checked["transfer"], "lost" if expected else "preserved")

    def test_never_use_unknown_as_a_distinguishing_signal(self):
        bundle = bundle_for([0, 1, 2], "ab")
        for i, row in enumerate(bundle["before"]["rows"]):
            row["ok"]["a" if i else "b"] = False
        target = bundle["current"]
        target["visible"] = ["bit0"]
        for row, x, y in zip(target["rows"], [False, False, None], [False, True, False], strict=True):
            row["values"] = {"bit0": x, "bit1": y}
        report = exercise(bundle, "a")
        self.assertEqual(report["transfer"], "lost")
        self.assertEqual(report["combined"]["trial"]["kind"], "conflict")
        self.assertNotIn("restore", report["combined"])
        target["rows"][0]["values"]["bit0"] = True
        self.assertEqual(exercise(bundle)["transfer"], "pending")
        target["scope"] += "另一个任务"
        self.assertNotIn("trials", exercise(bundle))

    def test_cli_inversion_requires_a_different_rule(self):
        bundle = bundle_for([0, 1], "ab")
        for side in ("before", "current"):
            a, b = bundle[side]["rows"]
            a["ok"]["b"] = b["ok"]["a"] = False
        a["values"]["bit0"], b["values"]["bit0"] = True, False
        self.assertTrue(all(r["status"] == "wrong" for r in response.evaluate(bundle)["replay"]))
        with TemporaryDirectory() as folder:
            path = Path(folder) / "case.json"
            path.write_text(json.dumps(bundle), encoding="utf-8")
            args = ["response", "--input-json", str(path), "--examples", "a"]
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(cli.main(args + ["--json"]), 0)
            result = json.loads(out.getvalue())
            self.assertEqual(result["transfer"], "preserved")
            self.assertEqual(result["combined"]["rule"]["cases"], [
                {"seen": [True], "action": "a"}, {"seen": [False], "action": "b"}])
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(cli.main(args), 0)
            self.assertIn("另拟规则", out.getvalue())
        with self.assertRaises(ValueError):
            exercise(bundle, "unlisted")

    def test_revision_stops_on_a_gap_or_inconsistent_report(self):
        policy = {"a": "yes"}
        result = revise(policy, {"a": "no"}, lambda p: {"kind": "pending", "rows": ["a"]})
        self.assertNotIn("policy", result)
        with self.assertRaises(ValueError):
            revise(policy, policy, lambda p: {"kind": "rejected", "rows": ["a"]})

    def test_every_three_row_three_action_table(self):
        keys = ("r0", "r1", "r2")
        for readings, flags in product(PARTITIONS, product((True, False), repeat=9)):
            with self.subTest(readings=readings, flags=flags):
                bundle = bundle_for(readings, "abc")
                rows = bundle["before"]["rows"]
                for i, row in enumerate(rows):
                    row["ok"] = dict(zip("abc", flags[3 * i : 3 * i + 3], strict=True))
                # Try all row assignments directly, including ones that conflict
                # on a shared reading. No cells or menu-size formula needed.
                feasible = [
                    dict(zip(keys, picks, strict=True))
                    for picks in product("abc", repeat=3)
                    if all(row["ok"][a] for row, a in zip(rows, picks, strict=True))
                    and all(readings[i] != readings[j] or picks[i] == picks[j]
                            for i, j in combinations(range(3), 2))
                ]
                self.assert_shortest(plan(bundle), feasible)

    def assert_shortest(self, result, feasible):
        if not feasible:
            self.assertEqual(result["kind"], "blocked")
            self.assertNotIn("examples", result)
            return
        required = coverage(feasible)
        minimum = next(k for k in range(1, len(feasible) + 1)
                       if any(coverage(group) == required for group in combinations(feasible, k)))
        self.assertEqual(result["kind"], "ready")
        self.assertEqual(result["total"], len(feasible))
        self.assertEqual(result["count"], minimum)
        self.assertEqual(len(result["examples"]), minimum)
        for example in result["examples"]:
            self.assertIn(example, feasible)
        self.assertEqual(coverage(result["examples"]), required)

    def test_learn_common_matches_direct_intersection_on_three_binary_rows(self):
        keys = ("r0", "r1", "r2")
        policies = [dict(zip(keys, p, strict=True)) for p in product("ab", repeat=3)]
        sources, targets = {}, []
        for readings, flags in product(PARTITIONS, product((True, False), repeat=6)):
            bundle = bundle_for(readings, "ab")
            seen = dict(zip(keys, readings, strict=True))
            allowed = {}
            for i, row in enumerate(bundle["before"]["rows"]):
                row["ok"] = dict(zip("ab", flags[2 * i : 2 * i + 2], strict=True))
                allowed[row["id"]] = row["ok"]
            feasible = frozenset(
                i for i, p in enumerate(policies)
                if all(allowed[r][p[r]] for r in keys)
                and len({(seen[r], p[r]) for r in keys}) == len(set(readings))
            )
            # One representative per nonempty source family. Keep every target
            # because even equivalent tables can supply different objections.
            if feasible and feasible not in sources:
                sources[feasible] = plan(bundle)["examples"]
            targets.append((feasible, seen, allowed))

        for (old, examples), (new, seen, allowed) in product(sources.items(), targets):
            with self.subTest(source=old, seen=seen, allowed=allowed):
                steps = []

                def check(p):
                    self.assertIn(p, [policies[i] for i in old])
                    for r in keys:
                        if not allowed[r][p[r]]:
                            steps.append(("rejected", [r], [p[r]]))
                            return {"kind": "rejected", "rows": [r]}
                    for r, s in combinations(keys, 2):
                        if seen[r] == seen[s] and p[r] != p[s]:
                            steps.append(("conflict", [r, s], [p[r], p[s]]))
                            return {"kind": "conflict", "rows": [r, s]}
                    return {"kind": "accepted"}

                result = learn_common(examples, check)
                self.assertEqual([(s["kind"], s["rows"], s["actions"]) for s in result["steps"]], steps)
                self.assert_shortest(result, [policies[i] for i in old & new])
                if old & new:
                    # Decode every policy permitted by the demonstrated actions
                    # and separations, including unseen recombinations.
                    facts = coverage(result["examples"])
                    decoded = {i for i, p in enumerate(policies) if coverage([p]) <= facts}
                    self.assertEqual(decoded, old & new)

    def test_learning_recovers_a_choice_that_reverting_to_a_base_cannot(self):
        # Independent menus {a,b,d} and {b,c,d}. The recipient sees one reading.
        examples = [{"x": x, "y": y} for x, y in ("ab", "bc", "dd")]
        ab, bc, dd = examples

        def check(p):
            if p["x"] != p["y"]:
                return {"kind": "conflict", "rows": ["x", "y"]}
            return {"kind": "accepted"}

        for request in (ab, bc):
            self.assertEqual(revise(dd, request, check)["policy"], dd)
        learned = learn_common(examples, check)
        self.assert_shortest(learned, [dd, {"x": "b", "y": "b"}])

    def test_pending_does_not_certify_the_common_examples(self):
        def check(p):
            if p["x"] == "b":
                return {"kind": "pending", "rows": ["x"]}
            return {"kind": "accepted"}

        result = learn_common([{"x": "a"}, {"x": "b"}], check)
        self.assertEqual(result["kind"], "pending")
        self.assertNotIn("examples", result)

    def test_unseparated_examples_cannot_reveal_an_old_freedom(self):
        # The receiver accepts only AB. AA and BB would fit both an
        # independent source and one forcing the two rows to agree.
        def check(p):
            for row, wanted in (("r0", "a"), ("r1", "b")):
                if p[row] != wanted:
                    return {"kind": "rejected", "rows": [row]}
            return {"kind": "accepted"}

        tied = plan(bundle_for([0, 0], "ab"))["examples"]
        free = plan(bundle_for([0, 1], "ab"))["examples"]
        self.assertEqual(learn_common(tied, check)["kind"], "blocked")
        self.assert_shortest(learn_common(free, check), [{"r0": "a", "r1": "b"}])

    def test_independent_readings_with_identical_menus(self):
        # Three columns of examples allow six distinct nonconstant binary
        # patterns, or six permutations of three actions. A seventh needs four.
        for actions, n, minimum in (
            ("a", 5, 1), ("ab", 6, 3), ("ab", 7, 4), ("abc", 6, 3), ("abc", 7, 4),
            ("abc", 36, 4), ("abc", 37, 5), ("ab", 128, 8), ("abcdefghijkl", 128, 12),
        ):
            with self.subTest(actions=actions, n=n):
                result = plan(bundle_for(range(n), actions))
                self.assertEqual(result["kind"], "ready")
                self.assertEqual(result["count"], minimum)
                examples = result["examples"]
                self.assertEqual(len(examples), minimum)
                keys = {f"r{i}" for i in range(n)}
                for example in examples:
                    self.assertEqual(example.keys(), keys)
                patterns = {tuple(p[r] for p in examples) for r in keys}
                self.assertEqual(len(patterns), n if len(actions) > 1 else 1)
                for pattern in patterns:
                    self.assertEqual(set(pattern), set(actions))

    def test_incomplete_before_even_if_some_actions_are_already_ruled_out(self):
        bundle = bundle_for([0, 1], "ab")
        before = bundle["before"]
        first, second = before["rows"]
        first["values"]["bit0"] = None
        self.assertEqual(plan(bundle)["kind"], "pending")
        before["visible"] = []
        second["ok"]["b"] = False
        self.assertEqual(plan(bundle)["examples"], [{"r0": "a", "r1": "a"}])
        first["ok"]["b"] = None
        self.assertEqual(plan(bundle)["kind"], "pending")
        second["ok"]["a"] = False
        self.assertEqual(plan(bundle)["kind"], "pending")
        first["ok"]["b"] = True
        self.assertEqual(plan(bundle)["kind"], "blocked")

    def test_target_cannot_steer_the_examples(self):
        bundle = bundle_for(range(4), "ab")
        original = deepcopy(bundle)
        baseline = plan(bundle)
        self.assertEqual(bundle, original)
        target = bundle["current"]
        target["visible"] = []
        target["actions"].reverse()
        target["rows"][0]["ok"]["a"] = False
        target["rows"][1]["ok"]["b"] = False
        self.assertEqual(plan(bundle), baseline)
        target["rows"][2]["ok"]["b"] = None
        self.assertEqual(plan(bundle), baseline)

    def test_shared_budget_can_reject_a_recombination_of_passing_examples(self):
        # Outside dao-response-v1, suppose both commitments draw on one token.
        examples = plan(bundle_for([0, 1], "ab"))["examples"]
        self.assertCountEqual(examples, [{"r0": "a", "r1": "b"}, {"r0": "b", "r1": "a"}])

        def affordable(policy):
            return sum(a == "b" for a in policy.values()) <= 1

        self.assertTrue(all(affordable(p) for p in examples))
        combined = recombine(examples, "b")
        self.assertEqual(combined, {"r0": "b", "r1": "b"})
        self.assertTrue(coverage([combined]) <= coverage(examples))
        self.assertFalse(affordable(combined))

    def test_revision_keeps_every_possible_change_in_either_feedback_order(self):
        keys = ("x", "y", "z")
        for readings in PARTITIONS:
            seen = dict(zip(keys, readings, strict=True))
            for picks in product("abc", repeat=len(set(readings))):
                base = {r: picks[seen[r]] for r in keys}
                # Only the base and requested actions can occur in a revision.
                # The base is allowed. Each other request may pass or fail.
                options = [[(a, ok) for a in "abc" for ok in (True, False)
                            if ok or a != base[r]] for r in keys]
                for states in product(*options):
                    request = dict(zip(keys, (a for a, _ in states), strict=True))
                    denied = {r for r, (_, ok) in zip(keys, states, strict=True) if not ok}
                    with self.subTest(seen=seen, base=base, request=request, denied=denied):
                        self.check_revision(seen, base, request, denied)

    def check_revision(self, seen, base, request, denied):
        changed = [r for r in base if request[r] != base[r]]
        candidates = [
            base | {r: request[r] for r in keep}
            for k in range(len(changed) + 1) for keep in combinations(changed, k)
        ]
        feasible = [
            p for p in candidates
            if all(p[r] == base[r] for r in denied)
            and len({(seen[r], p[r]) for r in p}) == len(set(seen.values()))
        ]
        best = {r: request[r] if any(p[r] == request[r] for p in feasible) else base[r]
                for r in base}
        self.assertIn(best, feasible)

        for reverse in (False, True):
            calls = 0

            def check(policy):
                nonlocal calls
                calls += 1
                self.assertLessEqual(calls, len(changed) + 1)
                self.assertIn(policy, candidates)
                errors = [{"kind": "rejected", "rows": [r]} for r in base
                          if r in denied and policy[r] != base[r]]
                errors.extend({"kind": "conflict", "rows": [s, r] if reverse else [r, s]}
                              for r, s in combinations(base, 2)
                              if seen[r] == seen[s] and policy[r] != policy[s])
                return errors[-1 if reverse else 0] if errors else {"kind": "accepted"}

            result = revise(base.copy(), request.copy(), check)
            self.assertEqual(result["kind"], "accepted")
            self.assertEqual(result["policy"], best)
