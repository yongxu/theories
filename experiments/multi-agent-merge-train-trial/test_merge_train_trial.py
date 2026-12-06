#!/usr/bin/env python3
"""Pure-stdlib unit test suite for BO9 multi-agent merge-train boundary trial.

Strictly `-B -O -W error` clean with ZERO `assert` statements.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import sim  # noqa: E402


class MergeTrainBoundaryTrialTests(unittest.TestCase):
    def test_determinism_and_saved_results_match(self) -> None:
        r1 = sim.run_all()
        r2 = sim.run_all()
        self.assertEqual(r1, r2)
        self.assertTrue(r1["all_checks_passed"], r1["pre_registered_checks"])

        expected_sha = hashlib.sha256((HERE / "sim.py").read_bytes()).hexdigest()
        self.assertEqual(r1["sim_py_sha256"], expected_sha)

        results_path = HERE / "RESULTS.json"
        self.assertTrue(results_path.is_file(), "Missing RESULTS.json")
        saved = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(saved, r1)

    def test_overall_certification_locked_rule2(self) -> None:
        r = sim.run_all()
        self.assertEqual(r["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIs(r["never_certified_by_finite_logs"], True)
        self.assertEqual(
            r["part_b_historical_telemetry"]["evidence_status"],
            "retrospective_historical",
        )

    def test_r3_dominates_r1_and_r2(self) -> None:
        r = sim.run_all()
        regimes = r["regimes"]
        r1 = regimes["R1_serial_naive_hotfiles"]
        r2 = regimes["R2_batch_collective_rollback"]
        r3 = regimes["R3_mapreduce_drop_on_red_guarded"]

        self.assertEqual(r3["seeds"], 40)
        self.assertEqual(r3["healthy_landed"], r3["healthy_branches"])
        self.assertEqual(r3["healthy_landing_rate"], 1.0)
        self.assertEqual(r3["lost_work_events"], 0)
        self.assertEqual(r3["thrashing_collapse_seeds"], 0)
        self.assertEqual(r3["faulty_leaked"], 0)
        self.assertEqual(r3["false_green_skips"], 0)

        self.assertGreater(r3["mean_throughput"], r1["mean_throughput"])
        self.assertGreater(r3["mean_throughput"], r2["mean_throughput"])
        self.assertGreater(r3["healthy_landing_rate"], r1["healthy_landing_rate"])
        self.assertGreater(r3["healthy_landing_rate"], r2["healthy_landing_rate"])
        self.assertLess(r3["wasted_work_ratio"], r1["wasted_work_ratio"])
        self.assertLess(r3["wasted_work_ratio"], r2["wasted_work_ratio"])

    def test_all_four_failure_walls_confirmed(self) -> None:
        r = sim.run_all()
        regimes = r["regimes"]
        r3 = regimes["R3_mapreduce_drop_on_red_guarded"]
        w1 = regimes["W1_swap_thrashing_cliff"]
        w2 = regimes["W2_pairwise_interaction_fault"]
        w3 = regimes["W3_undeclared_env_cache_poisoning"]
        w4 = regimes["W4_unshardable_core_hub"]

        # Wall W1: RAM->Swap cliff collapse across all 40 seeds
        self.assertEqual(w1["thrashing_collapse_seeds"], 40)
        self.assertLess(w1["mean_throughput"], r3["mean_throughput"])
        self.assertLess(w1["healthy_landing_rate"], r3["healthy_landing_rate"])

        # Wall W2: solo-only Drop-on-Red clears 0/40 seeds (0/320 batches) of pairwise faults
        self.assertEqual(w2["pairwise_batches_total"], 320)
        self.assertEqual(w2["pairwise_batches_cleared"], 0)
        self.assertEqual(w2["pairwise_2ary_witnessed"], 320)
        self.assertEqual(w2["healthy_landed"], 0)

        # Wall W3: undeclared env cache poisoning triggers false-green leaks on all 40 seeds
        self.assertEqual(w3["false_green_seeds"], 40)
        self.assertGreater(w3["false_green_skips"], 0)
        self.assertGreater(w3["faulty_leaked"], 0)

        # Wall W4: unshardable core hub collapses back to serial bottleneck on all 40 seeds
        self.assertEqual(w4["hub_serialized_seeds"], 40)
        self.assertGreater(w4["conflict_retries"], 0)
        self.assertLess(w4["mean_throughput"], r3["mean_throughput"])

    def test_replay_git_readonly_safe(self) -> None:
        before = (HERE / "RESULTS.json").read_text(encoding="utf-8")
        info = sim.replay_git_readonly(limit=50)
        self.assertEqual(info["evidence_status"], "retrospective_historical_git_replay")
        after = (HERE / "RESULTS.json").read_text(encoding="utf-8")
        self.assertEqual(before, after)

    def test_hygiene_zero_assert_and_zero_users_path(self) -> None:
        user_prefix = "/" + "Users" + "/"
        for path in sorted(HERE.iterdir()):
            if not path.is_file():
                continue
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, text, f"Forbidden host path leak in {path.name}")
            if path.suffix == ".py":
                tree = ast.parse(text, filename=path.name)
                assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(assert_nodes, [], f"Found forbidden assert statement in {path.name}")


if __name__ == "__main__":
    unittest.main()
