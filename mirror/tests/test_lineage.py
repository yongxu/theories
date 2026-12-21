"""Test the backward ancestor calculation by following whole populations forward."""

import unittest
from itertools import combinations_with_replacement, product

from mirror.lineage import evaluate


def packet(birth, shocks, prepare=0, gap=1):
    return {
        "schema": "dao-lineage-v1", "question": "哪些起点能接续？",
        "cost": {v: i + 1 for i, v in enumerate(birth)},
        "birth": {v: list(row) for v, row in birth.items()},
        "shocks": {s: list(row) for s, row in shocks.items()},
        "prepare": prepare, "gap": gap, "initial": list(birth),
    }


def grow(p, group, ticks):
    for _ in range(ticks):
        group = frozenset(child for v in group for child in p["birth"][v])
    return group


def replay(p, seed, sequence):
    group = grow(p, frozenset(seed), p["prepare"])
    for shock in sequence:
        gap = p["gap"] if type(p["gap"]) is int else p["gap"][shock]
        group = grow(p, group.difference(p["shocks"][shock]), gap)
    return group


def first_empty(p, seed):
    # Follow every shock from each newly observed population, stopping at
    # extinction or once all possible future populations have been checked.
    start = replay(p, seed, [])
    queue = [(start, 0)]
    seen = {start}
    for group, depth in queue:
        if not group:
            return depth
        for cuts in p["shocks"].values():
            child = grow(p, group.difference(cuts), p["gap"])
            if child not in seen:
                queue.append((child, depth + 1))
                seen.add(child)
    return None


class LineageTests(unittest.TestCase):
    def test_all_two_type_birth_tables(self):
        rows = ("", "a", "b", "ab")
        for a, b, (x, y), prep, gap in product(
            rows, rows, combinations_with_replacement(rows, 2), range(2), range(3)
        ):
            p = packet({"a": a, "b": b}, {"x": x, "y": y}, prep, gap)
            depths = {seed: first_empty(p, seed) for seed in rows}
            costs = {s: sum(p["cost"][v] for v in s) for s in rows if depths[s] is None}
            for seed, depth in depths.items():
                p["initial"] = list(seed)
                with self.subTest(packet=p):
                    result = evaluate(p)
                    self.assertEqual(result["kind"], "exact")
                    best = min(costs.values(), default=None)
                    self.assertEqual(result["cost"], best)
                    if best is None:
                        self.assertIsNone(result["founders"])
                    else:
                        self.assertEqual(costs["".join(result["founders"])], best)
                    failure = result["failure"]
                    if depth is None:
                        self.assertIsNone(failure)
                    else:
                        self.assertEqual(len(failure), depth)
                        self.assertFalse(replay(p, seed, failure))
                    if seed:
                        continue
                    needs = []
                    for row in result["requirements"]:
                        live = {v for v in p["birth"] if replay(p, [v], row["shocks"])}
                        self.assertCountEqual(live, row["ancestors"])
                        self.assertFalse(any(live <= old or old <= live for old in needs))
                        needs.append(live)
                    for s in rows:
                        self.assertEqual(all(r.intersection(s) for r in needs), s in costs)

    def test_greater_interval_can_cost_the_only_surviving_type(self):
        p = packet({"a": "b", "b": "a"}, {"hit": "a"}, gap=2)
        self.assertIsNone(evaluate(p)["failure"])
        p["gap"] = 3
        self.assertEqual(evaluate(p)["failure"], ["hit", "hit"])
        p["birth"]["b"].append("b")
        for gap in (1, 2, 3, 100):
            p["gap"] = gap
            self.assertIsNone(evaluate(p)["failure"])

    def test_four_types_with_one_distinct_child_each(self):
        versions = "abcd"
        two_pairs, rings = [], []
        for row in product(*(versions.replace(v, "") for v in versions)):
            other = dict(zip(versions, row))

            def experiment(available, gap, isolate):
                birth = {v: [w for w in (v, other[v]) if w in available] for v in available}
                cuts = {v: available.replace(v, "") if isolate else v for v in available}
                return evaluate(packet(birth, cuts, gap=gap))["failure"]

            with self.subTest(children=row):
                self.assertIsNone(experiment(versions, 1, False))
                losses = [experiment(versions.replace(v, ""), 1, False) for v in versions]
                if all(word is None for word in losses):
                    two_pairs.append(row)
                    self.assertTrue(all(other[other[v]] == v for v in versions))
                if experiment(versions, 3, True) is None:
                    rings.append(row)
                    self.assertEqual(len(set(row)), 4)
                    self.assertTrue(all(other[other[v]] != v for v in versions))
                    self.assertIsNotNone(experiment(versions, 2, True))
                if len(set(row)) == 4:
                    for hit in versions:
                        self.assertEqual({w for v in versions if v != hit for w in (v, other[v])},
                                         set(versions))
        self.assertEqual((len(two_pairs), len(rings)), (3, 6))
        self.assertTrue(set(two_pairs).isdisjoint(rings))

    def test_minimum_two_extra_links_for_both_demands(self):
        versions = "abcd"
        cycle = dict(zip(versions, ("ab", "bc", "cd", "da")))
        solos = {v: versions.replace(v, "") for v in versions}

        def passes_both(birth):
            recovery = packet(birth, solos, gap=3)
            if evaluate(recovery)["failure"] is not None:
                return False
            for lost in versions:
                residual = {v: row.replace(lost, "") for v, row in birth.items() if v != lost}
                if evaluate(packet(residual, {v: v for v in residual}))["failure"] is not None:
                    return False
            return True

        # Every version needs another child to reach all four. Try all 324
        # labelled five-edge graphs of this kind (648 orders of insertion).
        graphs = set()
        for row in product(*(versions.replace(v, "") for v in versions)):
            for i, v in enumerate(versions):
                for w in versions.replace(v, "").replace(row[i], ""):
                    graphs.add(tuple("".join(sorted({x, y, w} if x == v else {x, y}))
                                     for x, y in zip(versions, row)))
        self.assertEqual(len(graphs), 324)
        self.assertFalse(any(passes_both(dict(zip(versions, row))) for row in graphs))
        self.assertTrue(passes_both({**cycle, "b": "bca", "d": "dac"}))

    def test_short_preparation_and_late_recovery_are_separate(self):
        p = packet({"a": "ab", "b": "bc", "c": "cd", "d": "da"},
                   {v: "abcd".replace(v, "") for v in "abcd"}, prepare=3, gap=3)
        p["initial"] = ["a"]
        self.assertIsNone(evaluate(p)["failure"])
        self.assertEqual(len(evaluate({**p, "prepare": 2})["failure"]), 1)
        self.assertEqual(len(evaluate({**p, "gap": 2})["failure"]), 2)

    def test_two_fixed_periods_do_not_cover_their_mixtures(self):
        cycle = {str(i): str((i + 1) % 6) for i in range(6)}
        p = packet(cycle, {"short": "0", "long": "0"})
        for k in (2, 3):
            self.assertIsNone(evaluate({**p, "initial": ["1"], "gap": k})["failure"])
        p["gap"] = {"short": 2, "long": 3}
        verdict = evaluate(p)
        self.assertIsNone(verdict["cost"])
        self.assertFalse(replay(p, cycle, verdict["failure"]))
        self.assertFalse(replay(p, cycle, ["short", "long"] * 3 + ["short"]))
        with self.assertRaises(ValueError):
            evaluate({**p, "gap": {"short": 2}})

    def test_cost_can_favor_one_sheltered_type_or_two_exposed_types(self):
        p = packet({"a": "ab", "b": "ab", "c": "c"}, {"x": "a", "y": "b"})
        p["cost"]["c"] = 4
        self.assertEqual(evaluate(p)["founders"], ["a", "b"])
        p["cost"]["c"] = 1
        self.assertEqual(evaluate(p)["founders"], ["c"])
        self.assertEqual(evaluate(p, limit=1)["kind"], "unknown")
        p["shocks"]["common"] = list("abc")
        self.assertIsNone(evaluate(p)["cost"])

    def test_incomplete_or_ill_typed_rows_do_not_silently_change_the_model(self):
        p = packet({"a": "a"}, {"x": ""})
        for change in ({"birth": {}}, {"birth": {"a": ["a", "a"]}}, {"shocks": {"x": ["b"]}},
                       {"cost": {"a": True}}, {"initial": ["a", "a"]}, {"gap": 101},
                       {"prepare": -1}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                evaluate({**p, **change})
