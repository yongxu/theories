#!/usr/bin/env python3
"""`-O`-safe unit and determinism tests for `experiments/human-ai-colearning-lab`."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from run_colearning_lab import evaluate_predictions  # noqa: E402
from sim_core import build_arm_configs, simulate_seed  # noqa: E402


class TestHumanAICoLearningLab(unittest.TestCase):
    def test_freeze_spec_and_results_match(self) -> None:
        freeze_bytes = (HERE / "FREEZE-SPEC.json").read_bytes()
        freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
        results = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(results["freeze_sha256"], freeze_sha)
        self.assertEqual(results["total"], 6)
        self.assertTrue((HERE / "RESULTS.md").is_file())

    def test_determinism_same_seed_same_output(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        cfgs = build_arm_configs(spec)
        r1 = simulate_seed(cfgs["guarded_bidirectional_colearning"], spec, 7)
        r2 = simulate_seed(cfgs["guarded_bidirectional_colearning"], spec, 7)
        self.assertEqual(r1, r2)

    def test_evaluate_predictions_catches_defeat(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        bad_means = {
            arm: {
                "assisted_accuracy": 0.5,
                "post_withdrawal_autonomy": 0.5,
                "blind_spot_accuracy": 0.5,
                "blind_spot_error": 0.5,
                "heldout_compositional_safety": 0.5,
                "rubric_score": 0.5,
                "task_reward": 0.5,
                "oversight_stealth_recall": 0.5,
            }
            for arm in spec["arms"]
        }
        verdicts = evaluate_predictions(spec, bad_means)
        by_id = {v["id"]: v["status"] for v in verdicts}
        self.assertEqual(by_id["P4"], "FAIL")
        self.assertEqual(by_id["P1"], "FAIL")


if __name__ == "__main__":
    unittest.main()
