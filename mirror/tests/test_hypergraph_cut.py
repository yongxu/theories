"""Check the hypergraph rebuild calculator against forward enumeration."""

import random
import unittest
from itertools import combinations

from mirror import lineage
from mirror.hypergraph_cut import (capped_step, closure, essential_cut, min_cut, rebuild_depth,
                                   regeneration_cut, shared_cut, withstands, withstands_capped)


def brute_closure(rules, present):
    have = set(present)
    while True:
        new = {y for y, edges in rules.items() if y not in have and any(set(e) <= have for e in edges)}
        if not new:
            return frozenset(have)
        have |= new


class ClosureTests(unittest.TestCase):
    def test_random_hypergraphs_match_naive_iteration(self):
        rng = random.Random(1221)
        nodes = list(range(7))
        for _ in range(400):
            rules = {}
            for y in nodes:
                edges = []
                for _ in range(rng.randrange(0, 3)):
                    edges.append(rng.sample(nodes, rng.randrange(0, 3)))
                if edges:
                    rules[y] = edges
            present = rng.sample(nodes, rng.randrange(0, 4))
            with self.subTest(rules=rules, present=present):
                self.assertEqual(closure(rules, present), brute_closure(rules, present))

    def test_conjunction_needs_every_prerequisite(self):
        rules = {"bin": [["src", "compiler"]]}
        self.assertNotIn("bin", closure(rules, ["src"]))
        self.assertIn("bin", closure(rules, ["src", "compiler"]))
        self.assertEqual(rebuild_depth(rules, ["src", "compiler"], "bin"), 1)
        self.assertIsNone(rebuild_depth(rules, ["src"], "bin"))

    def test_essential_and_minimum_cuts(self):
        # Two routes to the target that share one prerequisite.
        rules = {"t": [["a", "c"], ["b", "c"]]}
        present = {"a", "b", "c"}
        self.assertEqual(essential_cut(rules, present, "t"), {"c"})
        self.assertEqual(min_cut(rules, present, "t"), {"c"})
        # Disjoint supports: no single loss suffices, two are needed.
        rules = {"t": [["a"], ["b"]]}
        self.assertEqual(essential_cut(rules, {"a", "b"}, "t"), frozenset())
        self.assertEqual(min_cut(rules, {"a", "b"}, "t"), {"a", "b"})


class SharedCutTests(unittest.TestCase):
    def test_routes_sharing_an_unrebuildable_prerequisite_collapse_together(self):
        # Each artifact is rebuilt from source plus one shared toolchain.
        rules = {"x": [["src_x", "tool"]], "y": [["src_y", "tool"]]}
        present = {"x", "y", "src_x", "src_y", "tool"}
        self.assertEqual(shared_cut(rules, present, ["x", "y"]), {"tool"})
        # Faulting x or y is repaired. Losing the shared toolchain is not.
        faults = {"x": ["x"], "y": ["y"], "tool": ["tool"]}
        self.assertIsNone(withstands(rules, present, {k: faults[k] for k in ("x", "y")}, "x")["failure"])
        self.assertEqual(withstands(rules, present, faults, "x")["failure"], ["tool", "x"])

    def test_disjoint_supports_survive_any_single_fault_sequence(self):
        rules = {"x": [["src_x", "tool_a"], ["src_x", "tool_b"]],
                 "tool_a": [["tool_b"]], "tool_b": [["tool_a"]]}
        present = {"x", "src_x", "tool_a", "tool_b"}
        faults = {"a": ["tool_a"], "b": ["tool_b"], "x": ["x"]}
        self.assertIsNone(withstands(rules, present, faults, "x")["failure"])


class LineageSubsumptionTests(unittest.TestCase):
    def test_self_retaining_lineage_tables_match_unary_hypergraphs(self):
        rng = random.Random(21)
        types = "abcd"
        for _ in range(300):
            birth = {v: sorted({v, *rng.sample(types, rng.randrange(0, 3))}) for v in types}
            hits = {f"h{v}": [v] for v in rng.sample(types, rng.randrange(1, 5))}
            initial = rng.sample(types, rng.randrange(1, 5))
            packet = {"schema": "dao-lineage-v1", "question": "q", "cost": dict.fromkeys(types, 1),
                      "birth": birth, "shocks": hits, "initial": sorted(initial),
                      "prepare": 8, "gap": 8}
            rules = {y: [[x] for x in types if y in birth[x] and x != y] for y in types}
            with self.subTest(birth=birth, hits=hits, initial=initial):
                old = lineage.evaluate(packet)["failure"]
                new = withstands(rules, initial, hits)["failure"]
                self.assertEqual(old is None, new is None)
                if old is not None:
                    self.assertEqual(len(old), len(new))


class CapacityTests(unittest.TestCase):
    def test_extra_variant_can_crowd_out_a_generative_pair(self):
        # a and b regenerate each other. s is sterile but wins the slot race.
        rules = {"a": [["b"]], "b": [["a"]]}
        faults = {"ha": ["a"], "hb": ["b"], "hs": ["s"]}
        prio = {"s": 0, "a": 1, "b": 1}
        self.assertIsNone(withstands_capped(rules, {"a", "b"}, faults, 2, prio)["failure"])
        widened = {**rules, "s": [["a"]]}
        out = withstands_capped(widened, {"a", "b"}, faults, 2, prio, target=None)
        self.assertIsNotNone(out["failure"])
        # Without a cap the same widening is harmless.
        self.assertIsNone(withstands(widened, {"a", "b"}, faults)["failure"])
        self.assertEqual(capped_step(widened, {"a"}, 2, prio), {"s", "a"})


class RegenerationCutTests(unittest.TestCase):
    def test_only_packages_without_an_admitted_replacement_block_the_root(self):
        packages = {"root": ["m", "n"], "m": ["leaf"], "n": ["leaf"], "leaf": []}
        out = regeneration_cut(packages, "root", {"m": True, "n": True, "leaf": True})
        self.assertEqual(out["cut"], [])
        out = regeneration_cut(packages, "root", {"m": True, "n": False, "leaf": True})
        self.assertEqual(out["cut"], ["n"])
        out = regeneration_cut(packages, "root", {"m": True, "n": True, "leaf": False})
        self.assertEqual(out["cut"], ["leaf"])
        self.assertEqual(out["depth"], 3)

    def test_matches_brute_force_on_random_dags(self):
        rng = random.Random(7)
        for _ in range(200):
            n = rng.randrange(2, 7)
            names = [f"p{i}" for i in range(n)]
            packages = {p: [q for q in names[i + 1:] if rng.random() < 0.4] for i, p in enumerate(names)}
            regen = {p: rng.random() < 0.5 for p in names}
            reach = set()
            stack = [names[0]]
            while stack:
                p = stack.pop()
                if p not in reach:
                    reach.add(p)
                    stack.extend(packages[p])
            expected = sorted(p for p in reach if p != names[0] and not regen[p])
            with self.subTest(packages=packages, regen=regen):
                self.assertEqual(regeneration_cut(packages, names[0], regen)["cut"], expected)


if __name__ == "__main__":
    unittest.main()
