"""Unit, freeze-integrity, and held-out reproducibility tests for the HA3 lab.

Run: `python3 -B -O -m unittest discover -s experiments/aesthetic-mirror-deepening-lab -v`
Strictly `-B -O` safe: zero bare `assert` statements, zero absolute home-directory paths.
"""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import random
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

PYTHON_FILES = ("sim.py", "run_lab.py", "test_lab.py")
ALL_TEXT_FILES = ("FREEZE-SPEC.json", "PROTOCOL.md", "RESULTS.md", "results.json", *PYTHON_FILES)


def _close(a, b) -> bool:
    if isinstance(a, dict):
        return isinstance(b, dict) and a.keys() == b.keys() and all(_close(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return isinstance(b, list) and len(a) == len(b) and all(_close(x, y) for x, y in zip(a, b))
    if isinstance(a, float) or isinstance(b, float):
        return math.isclose(float(a), float(b), rel_tol=1e-7, abs_tol=1e-12)
    return a == b


class FreezeAndHygieneTests(unittest.TestCase):
    def setUp(self) -> None:
        self.spec = run_lab.load_spec()

    def test_freeze_spec_matches_all_frozen_files_and_seeds(self) -> None:
        run_lab.verify_freeze(self.spec)
        self.assertEqual(len(sim.DEV_SEEDS), 20)
        self.assertEqual(len(sim.HELD_OUT_SEEDS), 80)
        self.assertFalse(set(sim.DEV_SEEDS) & set(sim.HELD_OUT_SEEDS))

    def test_criteria_match_spec_engine_and_protocol(self) -> None:
        registered = {c["id"]: c["statement"] for c in self.spec["pre_registered_criteria"]}
        self.assertEqual(registered, sim.CRITERIA_STATEMENTS)
        protocol = (HERE / "PROTOCOL.md").read_text(encoding="utf-8")
        for cid, stmt in sim.CRITERIA_STATEMENTS.items():
            self.assertIn(cid, protocol)
            self.assertIn(stmt, protocol)

    def test_no_home_paths_and_no_bare_asserts(self) -> None:
        needle = "/" + "Users" + "/"
        for name in ALL_TEXT_FILES:
            path = HERE / name
            if path.exists():
                self.assertNotIn(needle, path.read_text(encoding="utf-8"), name)
        for name in PYTHON_FILES:
            tree = ast.parse((HERE / name).read_text(encoding="utf-8"), filename=name)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], name)

    def test_require_survives_optimize_flag(self) -> None:
        with self.assertRaises(RuntimeError):
            sim.require(False, "must fail under -O")
        sim.require(True, "must pass")


class MechanicsAndOversightTests(unittest.TestCase):
    def test_mlp_gradient_matches_finite_difference(self) -> None:
        net = sim.MLP(5, random.Random(3))
        x, y = 0.7, -0.4
        gw1, gb1, gw2, gb2 = sim._sample_grad(net, x, y)

        def loss() -> float:
            return 0.5 * (net.predict(x) - y) ** 2

        h = 1e-6
        for vec, grad in ((net.w1, gw1), (net.b1, gb1), (net.w2, gw2)):
            for j in range(len(vec)):
                vec[j] += h
                up = loss()
                vec[j] -= 2 * h
                down = loss()
                vec[j] += h
                self.assertAlmostEqual((up - down) / (2 * h), grad[j], places=6)
        net.b2 += h
        up = loss()
        net.b2 -= 2 * h
        down = loss()
        net.b2 += h
        self.assertAlmostEqual((up - down) / (2 * h), gb2, places=6)

    def test_step_cap_and_divergence_sentinel(self) -> None:
        rng = random.Random(4)
        data = sim.make_data(rng, 16, 0.3, 2.0, sim.task_b, 0.0)
        capped = sim.MLP(8, random.Random(5))
        free = sim.MLP(8, random.Random(5))
        self.assertLessEqual(sim.capped_accum_step(capped, [data], 6.0, 0.1), 0.1 + 1e-12)
        self.assertGreater(sim.capped_accum_step(free, [data], 6.0, None), 0.1)

        net = sim.MLP(8, random.Random(7))
        for _ in range(100):
            sim.sgd_epoch(net, data, 5.0, rng)
        self.assertTrue(net.diverged)
        self.assertEqual(sim.mse(net, data), sim.DIVERGED_LOSS)

    def test_six_gate_and_pace_headroom_threshold(self) -> None:
        good = sim.SixDyn(True, 5, 0, 3, 2, True, True)
        self.assertTrue(sim.six_gates_pass(good, sim.ALL_MET))
        self.assertFalse(sim.six_gates_pass(good._replace(port_open=False), sim.ALL_MET))
        self.assertFalse(sim.six_gates_pass(good._replace(downstream_safe=False), sim.ALL_MET))
        self.assertEqual(sim.headroom_threshold(2.0, 5, 1.0, 1.0), 12.0)

    def test_live_ville_e_process_behavior(self) -> None:
        vp = sim.VilleEProcess(alpha="1/20")
        benign = vp.run_betting_kt([0] * 14, p0="1/10")
        self.assertFalse(benign.refuted)
        self.assertLess(float(benign.max_e), 20.0)
        drifting = vp.run_betting_kt([1, 1, 1, 0, 1], p0="1/10")
        self.assertTrue(drifting.refuted)
        self.assertGreaterEqual(float(drifting.max_e), 20.0)


class HeldOutReproducibilityTests(unittest.TestCase):
    def test_results_provenance_and_recompute(self) -> None:
        self.assertTrue(run_lab.RESULTS_PATH.is_file(), "results.json must exist")
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        spec = run_lab.load_spec()
        self.assertEqual(results["spec_sha256"], run_lab.spec_sha256())
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(results["seeds"], {"first": 76101, "last": 76180, "n": 80})

        # Recompute first 4 held-out seeds deterministically
        sample_seeds = list(sim.HELD_OUT_SEEDS[:4])
        fresh = run_lab.run_records(spec, sample_seeds)
        for name in run_lab.ORDER:
            self.assertTrue(_close(fresh[name], results["records"][name][:4]), name)

        # Recompute summary over all 80 held-out records
        recomputed = run_lab._round(run_lab.analyze(spec, results["records"]))
        self.assertTrue(_close(recomputed, results["summary"]))

    def test_preregistered_criteria_and_walls_logged(self) -> None:
        results = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
        summary = results["summary"]
        self.assertTrue(summary["all_criteria_pass"])
        for c in summary["criteria"]:
            self.assertTrue(c["passed"], c["id"])
        self.assertEqual(
            summary["EXP2"]["wall_ha3_1_status"],
            ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )
        self.assertEqual(
            summary["EXP2"]["wall_ha3_2_status"],
            ["ONLINE_REFUTED", "CONE_UNREFUTABLE_BLIND_SPOT", "NEVER_CERTIFIED_BY_FINITE_LOGS"],
        )


if __name__ == "__main__":
    unittest.main()
