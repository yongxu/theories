"""Focused tests for the Q14 prospective-QOld open-substrate pilot.

Run:  python3 -B -m unittest discover -s empirical/synthetic/q14-prospective-qold-open-substrate-v1 -p "test_*.py"

All simulation here uses tiny configurations and seeds >= unit_test_seed_base, so
the tests never generate a frozen held-out trajectory.
"""

import ast
import copy
import inspect
import json
import os
import sys
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import prospective_eval as pe  # noqa: E402
import substrate  # noqa: E402


def read_src(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        return fh.read()


def tiny_spec():
    spec = copy.deepcopy(pe.load_freeze()["spec"])
    base = spec["seeds"]["unit_test_seed_base"]
    spec["n_cells"] = 16
    spec["gray_scott"]["worlds"] = spec["gray_scott"]["worlds"][:2]
    spec["schedule"] = {"baseline_times": [0, 10, 20], "profile_times": [0, 20, 60],
                        "t_obs": 60, "t_end": 120, "h3_time": 0,
                        "nc_false_alarm_times": [20, 60]}
    spec["seeds"].update({"n_train": 6, "n_heldout": 6,
                          "gs_train_base": base, "gs_heldout_base": base + 100000,
                          "nc_train_base": base + 200000, "nc_heldout_base": base + 300000})
    return spec


class TestDeterminism(unittest.TestCase):
    def test_gray_scott_deterministic(self):
        a = substrate.gray_scott_run(0.03, 0.06, 7000001, 16, 80, 1.0, 0.2, 0.1, 0.02, 10, 4, 0.01, [0, 40, 80])
        b = substrate.gray_scott_run(0.03, 0.06, 7000001, 16, 80, 1.0, 0.2, 0.1, 0.02, 10, 4, 0.01, [0, 40, 80])
        self.assertEqual(a, b)
        c = substrate.gray_scott_run(0.03, 0.06, 7000002, 16, 80, 1.0, 0.2, 0.1, 0.02, 10, 4, 0.01, [80])
        self.assertNotEqual(a[80], c[80])

    def test_allee_deterministic(self):
        a = substrate.allee_run(7000003, 16, 50, 1.0, 0.2, 0.45, 6, (0.25, 0.55), (0.05, 0.35), [0, 50])
        b = substrate.allee_run(7000003, 16, 50, 1.0, 0.2, 0.45, 6, (0.25, 0.55), (0.05, 0.35), [0, 50])
        self.assertEqual(a, b)

    def test_mini_pipeline_deterministic(self):
        spec = tiny_spec()
        r1 = pe.jsonable(pe.run_experiment(spec))
        r2 = pe.jsonable(pe.run_experiment(spec))
        r1.pop("elapsed_seconds")
        r2.pop("elapsed_seconds")
        self.assertEqual(pe.canonical(r1), pe.canonical(r2))
        self.assertIn(r1["verdict"], {"PASS", "MIXED", "DEFEATED", "SUPPLY_LIMITED"})


class TestNoHiddenSwitch(unittest.TestCase):
    def test_no_time_indexed_comparison_in_substrate(self):
        """Only two comparisons may involve the step counter t:
        `t in snapset` (snapshot recording) and the periodic noise schedule
        `t % noise_every == 0` (a fixed period, not a one-off switch).
        Any other comparison touching t, at any nesting depth, fails."""
        tree = ast.parse(read_src("substrate.py"))

        def is_periodic_noise(node):
            return (len(node.ops) == 1 and isinstance(node.ops[0], ast.Eq)
                    and isinstance(node.left, ast.BinOp) and isinstance(node.left.op, ast.Mod)
                    and isinstance(node.left.left, ast.Name) and node.left.left.id == "t"
                    and isinstance(node.left.right, ast.Name) and node.left.right.id == "noise_every"
                    and isinstance(node.comparators[0], ast.Constant) and node.comparators[0].value == 0)

        def is_snapshot_membership(node):
            return (len(node.ops) == 1 and isinstance(node.ops[0], (ast.In, ast.NotIn))
                    and isinstance(node.left, ast.Name) and node.left.id == "t"
                    and isinstance(node.comparators[0], ast.Name) and node.comparators[0].id == "snapset")

        periodic_seen = 0
        for node in ast.walk(tree):
            if not isinstance(node, ast.Compare):
                continue
            touches_t = any(isinstance(n, ast.Name) and n.id == "t" for n in ast.walk(node))
            if not touches_t:
                continue
            if is_periodic_noise(node):
                periodic_seen += 1
                continue
            self.assertTrue(is_snapshot_membership(node),
                            "time-indexed comparison at line %d" % node.lineno)
        self.assertLessEqual(periodic_seen, 1)

    def test_parameters_never_reassigned_inside_loops(self):
        tree = ast.parse(read_src("substrate.py"))
        frozen = {"F", "k", "Du", "Dv", "D", "a", "dt", "fk", "noise_sigma"}
        for loop in [n for n in ast.walk(tree) if isinstance(n, (ast.For, ast.While))]:
            for node in ast.walk(loop):
                if isinstance(node, (ast.Assign, ast.AugAssign)):
                    targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                    for tg in targets:
                        if isinstance(tg, ast.Name):
                            self.assertNotIn(tg.id, frozen, "parameter %s changed in loop" % tg.id)

    def test_substrate_signatures_have_no_label_or_observation_time(self):
        for fn in (substrate.gray_scott_run, substrate.allee_run):
            params = set(inspect.signature(fn).parameters)
            self.assertFalse(params & {"label", "y", "t_obs", "world", "outcome", "viable"})


class TestZeroLeakage(unittest.TestCase):
    def _fake_runs(self, n, offset):
        runs = []
        for i in range(n):
            feats = {}
            for t in (0, 10, 20, 60):
                x = float((i * 7 + t + offset) % 11)
                feats[t] = {name: [x, x * 0.5 + t, (i % 3) * 1.0, 1.0 + i] for name in pe.KNN_OBSERVERS}
                feats[t]["SPEC_FULL"] = feats[t]["SPEC_FULL"] + [x]
            runs.append({"seed": offset + i, "y": i % 2, "feats": feats})
        return runs

    def test_predictions_do_not_depend_on_heldout_labels(self):
        spec = tiny_spec()
        train = self._fake_runs(8, 0)
        held = self._fake_runs(6, 100)
        ev1 = pe.evaluate_condition(train, held, spec)
        for r in held:
            r["y"] = 1 - r["y"]
        ev2 = pe.evaluate_condition(train, held, spec)
        for r in held:
            del r["y"]
        ev3 = pe.evaluate_condition(train, held, spec)
        self.assertEqual(pe.canonical(pe.jsonable(ev1)), pe.canonical(pe.jsonable(ev2)))
        self.assertEqual(pe.canonical(pe.jsonable(ev1)), pe.canonical(pe.jsonable(ev3)))

    def test_quotient_uses_training_baseline_only(self):
        spec = tiny_spec()
        train = self._fake_runs(8, 0)
        held = self._fake_runs(6, 100)
        e1 = pe.evaluate_condition(train, held, spec)["edges"]
        for r in train:
            r["feats"][60]["QOLD4"] = [999.0, 999.0, 999.0, 999.0]
            r["y"] = 1
        held2 = self._fake_runs(6, 555)
        e2 = pe.evaluate_condition(train, held2, spec)["edges"]
        self.assertEqual(e1, e2)

    def test_seed_ranges_disjoint(self):
        s = pe.load_freeze()["spec"]["seeds"]
        nw = len(pe.load_freeze()["spec"]["gray_scott"]["worlds"])
        ranges = [set(s["gs_train_base"] + 1000 * w + i for w in range(nw) for i in range(s["n_train"])),
                  set(s["gs_heldout_base"] + 1000 * w + i for w in range(nw) for i in range(s["n_heldout"])),
                  set(s["nc_train_base"] + i for i in range(s["n_train"])),
                  set(s["nc_heldout_base"] + i for i in range(s["n_heldout"])),
                  {s["engineering_seed_timing_only"]}]
        for i in range(len(ranges)):
            for j in range(i + 1, len(ranges)):
                self.assertFalse(ranges[i] & ranges[j])
        self.assertTrue(all(x < s["unit_test_seed_base"] for r in ranges for x in r))

    def test_no_history_import(self):
        for name in ("substrate.py", "prospective_eval.py"):
            tree = ast.parse(read_src(name))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    self.assertFalse(any(a.name.startswith("history") for a in node.names))
                if isinstance(node, ast.ImportFrom):
                    self.assertFalse((node.module or "").startswith("history"))


class TestExactScoring(unittest.TestCase):
    def test_binomial_tail(self):
        self.assertEqual(pe.binom_upper_tail(5, 5), Fraction(1, 32))
        self.assertEqual(pe.binom_upper_tail(0, 4), Fraction(1))
        self.assertEqual(pe.binom_upper_tail(0, 0), Fraction(1))
        self.assertEqual(pe.binom_upper_tail(9, 11), Fraction(67, 2048))

    def test_accuracy_and_splits_exact(self):
        acc = pe.accuracy([1, 0, 1, 1], [1, 1, 1, 0])
        self.assertIsInstance(acc, Fraction)
        self.assertEqual(acc, Fraction(1, 2))
        coll, spl = pe.split_pairs([(0,), (0,), (0,), (1,)], [1, 0, 0, 1])
        self.assertEqual((coll, spl), (3, 2))

    def test_dyadic_bands(self):
        self.assertEqual(pe.dyadic_bands(24), [(1, 1), (2, 3), (4, 7), (8, 24)])

    def test_parseval(self):
        v = [((i * 37) % 13) / 13.0 for i in range(16)]
        ps = pe.power_spectrum(v)
        mean = sum(v) / 16
        var = sum((x - mean) ** 2 for x in v) / 16
        self.assertAlmostEqual(var, 2 * sum(ps[:-1]) + ps[-1], places=12)

    def test_verdict_rule(self):
        base = {"gs_primary": {"H1_supply": True, "H2_raw_beats_fixed": True},
                "gs_H3": {"pass": True}, "nc_full_criterion_pass": False}
        self.assertEqual(pe.decide_verdict(base, True), "PASS")
        self.assertEqual(pe.decide_verdict(base, False), "MIXED")
        b2 = copy.deepcopy(base)
        b2["nc_full_criterion_pass"] = True
        self.assertEqual(pe.decide_verdict(b2, True), "MIXED")
        b3 = copy.deepcopy(base)
        b3["gs_primary"]["H2_raw_beats_fixed"] = False
        self.assertEqual(pe.decide_verdict(b3, True), "DEFEATED")
        b4 = copy.deepcopy(base)
        b4["gs_primary"]["H1_supply"] = False
        self.assertEqual(pe.decide_verdict(b4, True), "SUPPLY_LIMITED")
        self.assertEqual(pe.decide_verdict({}, True), "SUPPLY_LIMITED")


class TestFreeze(unittest.TestCase):
    def test_freeze_locks_hold(self):
        fr = pe.load_freeze()
        self.assertEqual(pe.verify_freeze(fr), [])
        self.assertEqual(fr["standing"], "author-built")

    def test_results_bound_to_freeze(self):
        path = os.path.join(HERE, "RESULTS.json")
        if not os.path.exists(path):
            self.skipTest("held-out run not yet performed")
        with open(path, encoding="utf-8") as fh:
            res = json.load(fh)
        self.assertEqual(res["spec_sha256"], pe.load_freeze()["spec_sha256"])
        self.assertTrue(res["git_at_run"].get("locked_files_clean_in_git"))
        self.assertIn(res["result"]["verdict"], {"PASS", "MIXED", "DEFEATED", "SUPPLY_LIMITED"})


if __name__ == "__main__":
    unittest.main()
