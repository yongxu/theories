"""Tests for the HA2-T5 tiny-MLP lab (stdlib `unittest`, safe under `python3 -B -O`)."""
from __future__ import annotations

import json
import math
from pathlib import Path
import random
import re
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

RESULTS = json.loads(run_lab.RESULTS_PATH.read_text(encoding="utf-8"))
SPEC = run_lab.load_spec()
LEAN_THEOREMS = (
    "memoryless_loss_confuses_flat_start_and_compression_progress",
    "final_loss_certifier_misses_acquisition",
    "plasticity_gain_sharp_sandwich",
    "plasticity_slack_sandwich_vs_collapse_and_forgetting",
    "synthetic_prefix_monitor_passes_closed_echo",
    "closed_synthetic_recursion_drifts_into_huan_illusion",
    "rhythmic_interleaved_consolidation_beats_single_shot_update",
    "learning_persistence_leaves_value_open",
    "aesthetic_cognitive_master_synthesis",
)


def _close(a, b) -> bool:
    if isinstance(a, dict):
        return isinstance(b, dict) and a.keys() == b.keys() and all(_close(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return isinstance(b, list) and len(a) == len(b) and all(_close(x, y) for x, y in zip(a, b))
    if isinstance(a, float) or isinstance(b, float):
        return math.isclose(float(a), float(b), rel_tol=1e-7, abs_tol=1e-12)
    return a == b


class SpecAndProvenance(unittest.TestCase):
    def test_heldout_seeds_are_80_and_disjoint_from_calibration(self) -> None:
        held = run_lab.heldout_seeds(SPEC)
        s = SPEC["seeds"]
        calib = set(range(s["calibration_first"], s["calibration_last"] + 1))
        self.assertEqual(held[0], 75501)
        self.assertEqual(held[-1], 75580)
        self.assertEqual(len(held), 80)
        self.assertFalse(calib & set(held))

    def test_results_were_produced_by_this_frozen_spec_on_all_heldout_seeds(self) -> None:
        self.assertEqual(RESULTS["spec_sha256"], run_lab.spec_sha256())
        self.assertEqual(RESULTS["seeds"], {"first": 75501, "last": 75580, "n": 80})
        for name in run_lab.ORDER:
            self.assertEqual([r["seed"] for r in RESULTS["records"][name]], run_lab.heldout_seeds(SPEC))

    def test_every_lean_anchor_names_a_theorem_in_the_bridge_module(self) -> None:
        lean = (REPO / SPEC["lean_module"]).read_text(encoding="utf-8")
        for name in LEAN_THEOREMS:
            self.assertRegex(lean, rf"(?m)^theorem {re.escape(name)}\b")
        for name in run_lab.ORDER[:4]:
            first = SPEC["experiments"][name]["lean_anchor"].split(" / ")[0]
            self.assertIn(first, LEAN_THEOREMS)


class NetworkMechanics(unittest.TestCase):
    def test_gradient_matches_finite_difference(self) -> None:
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

    def test_sgd_reduces_loss_on_the_concept(self) -> None:
        rng = random.Random(9)
        data = sim.make_data(rng, 16, -2.0, 2.0, sim.concept, 0.0)
        net = sim.MLP(8, random.Random(10))
        before = sim.mse(net, data)
        for _ in range(100):
            sim.sgd_epoch(net, data, 0.05, rng)
        self.assertLess(sim.mse(net, data), 0.5 * before)

    def test_cap_is_respected_and_uncapped_step_exceeds_it(self) -> None:
        rng = random.Random(4)
        data = sim.make_data(rng, 16, 0.3, 2.0, sim.task_b, 0.0)
        capped, free = sim.MLP(8, random.Random(5)), sim.MLP(8, random.Random(5))
        self.assertLessEqual(sim.capped_batch_step(capped, data, 6.0, 0.1), 0.1 + 1e-12)
        self.assertGreater(sim.capped_batch_step(free, data, 6.0, None), 0.1)

    def test_runaway_learning_rate_is_flagged_as_diverged(self) -> None:
        rng = random.Random(6)
        data = sim.make_data(rng, 16, -2.0, 2.0, sim.concept, 0.0)
        net = sim.MLP(8, random.Random(7))
        for _ in range(100):
            sim.sgd_epoch(net, data, 5.0, rng)
        self.assertTrue(net.diverged)
        self.assertEqual(sim.mse(net, data), sim.DIVERGED_LOSS)

    def test_zero_learning_rate_leaves_weights_untouched(self) -> None:
        net = sim.MLP(4, random.Random(8))
        before = net.params()
        sim.sgd_epoch(net, [(0.1, 1.0), (0.5, -1.0)], 0.0, random.Random(1))
        self.assertEqual(net.params(), before)


class ReproducibilityAndVerdicts(unittest.TestCase):
    def test_first_heldout_seeds_recompute_to_the_stored_records(self) -> None:
        seeds = run_lab.heldout_seeds(SPEC)[:4]
        fresh = run_lab.run_records(SPEC, seeds)
        for name in run_lab.ORDER:
            stored = RESULTS["records"][name][:4]
            self.assertTrue(_close(fresh[name], stored), name)

    def test_summary_recomputes_from_stored_records(self) -> None:
        summary = run_lab._round(run_lab.analyze(SPEC, RESULTS["records"]))
        self.assertTrue(_close(summary, RESULTS["summary"]))

    def test_preregistered_hypotheses_supported_on_heldout_seeds(self) -> None:
        for name in ("H-T5-1", "H-T5-2", "H-T5-3", "H-T5-4"):
            res = RESULTS["summary"][name]
            failed = [c["id"] for c in res["checks"] if not c["pass"]]
            self.assertEqual(failed, [], name)
            self.assertEqual(res["verdict"], "SUPPORTED")

    def test_wall_shows_itself_online_and_is_never_certified_by_finite_logs(self) -> None:
        res = RESULTS["summary"]["WALL-T5"]
        self.assertEqual(res["verdict"], "SUPPORTED")
        self.assertEqual(res["status"], ["ONLINE_REFUTED", "NEVER_CERTIFIED_BY_FINITE_LOGS"])


class Hygiene(unittest.TestCase):
    def test_no_absolute_home_paths_and_no_bare_asserts(self) -> None:
        home = "/" + "Users/"
        bare = re.compile(r"(?m)^\s*" + "as" + r"sert\b")
        for path in sorted(HERE.iterdir()):
            if path.suffix not in {".py", ".md", ".json"}:
                continue
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(home, text, path.name)
            if path.suffix == ".py":
                self.assertIsNone(bare.search(text), path.name)


if __name__ == "__main__":
    unittest.main()
