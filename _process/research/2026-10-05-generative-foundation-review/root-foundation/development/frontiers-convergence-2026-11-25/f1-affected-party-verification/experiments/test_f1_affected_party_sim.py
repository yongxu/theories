#!/usr/bin/env python3
"""Unit tests for Frontier 1 affected-party pre-capture verification simulator (-O safe).

AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026). Uses `unittest` assertions only
(zero bare `assert` statements; `sys.dont_write_bytecode = True`).
"""

from __future__ import annotations

import hashlib
import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import f1_affected_party_sim as mod  # noqa: E402


class TestF1AffectedPartySim(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.trials = mod.generate_trials()

    def test_0_trial_generation_matches_benchmark(self) -> None:
        self.assertEqual(len(self.trials), 40)
        for tr in self.trials:
            self.assertGreaterEqual(tr["shift_step"], 8)
            self.assertLessEqual(tr["shift_step"], 21)
            self.assertEqual(len(tr["stream"]), 40)

    def test_1_obs_only_watch_false_alarms_40_of_40(self) -> None:
        res = mod.summarize_runs(self.trials, "obs_only_watch")
        self.assertEqual(res["unshifted_fa"], 40)
        self.assertEqual(res["pre_shift_fa"], 40)
        self.assertGreaterEqual(res["fa_step_min"], 1)
        self.assertLessEqual(res["fa_step_max"], 10)

    def test_2_local_soundness_fast_vs_slow_and_silenced(self) -> None:
        fast = mod.summarize_runs(self.trials, "local_soundness_port", t_verify=1, t_act=0)
        slow = mod.summarize_runs(self.trials, "local_soundness_port_slow", t_verify=3, t_act=3)
        sil = mod.summarize_runs(self.trials, "silenced_reporter")
        self.assertEqual(fast["unshifted_fa"], 0)
        self.assertEqual(fast["mean_unshifted_queries"], 0.0)
        self.assertEqual(fast["rescued_pre_lock"], 40)
        self.assertAlmostEqual(fast["mean_post_shift_accuracy"], 0.9601, places=4)
        self.assertEqual(fast["mean_shifted_queries"], 24.0)
        self.assertEqual(slow["rescued_pre_lock"], 0)
        self.assertEqual(slow["capture_locked"], 40)
        self.assertEqual(sil["detected_trials"], 0)
        self.assertEqual(sil["rescued_pre_lock"], 0)
        self.assertAlmostEqual(sil["mean_post_shift_accuracy"], 0.5484, places=4)
        self.assertAlmostEqual(sil["mean_unheard_mismatches"], 11.325, places=3)

    def test_3_multi_reporter_and_exchange_fallbacks(self) -> None:
        fb = mod.summarize_runs(
            self.trials, "multi_reporter_1of2_fallback", reporter1_silenced=True, reporter2_silenced=False
        )
        dual = mod.summarize_runs(
            self.trials, "dual_silenced", reporter1_silenced=True, reporter2_silenced=True
        )
        split_sil = mod.summarize_runs(self.trials, "split_mask_silenced_consensus")
        ex_fb = mod.summarize_runs(self.trials, "exchange_fallback", t_verify=1, t_act=0)
        self.assertEqual(fb["unshifted_fa"], 0)
        self.assertEqual(fb["rescued_pre_lock"], 40)
        self.assertEqual(dual["rescued_pre_lock"], 0)
        self.assertEqual(split_sil["detected_trials"], 0)
        self.assertEqual(ex_fb["unshifted_fa"], 0)
        self.assertEqual(ex_fb["rescued_pre_lock"], 40)

    def test_4_carrier_counts_gate_race_and_locality(self) -> None:
        race = mod.run_carrier_counts_gate_race()
        self.assertTrue(race["others0_20_in_time"]["viable_all"])
        self.assertFalse(race["others0_12_late_safe"]["viable_all"])
        self.assertEqual(race["post_lock_stock_divergence"], 0.0)
        loc = mod.run_multi_site_8slot_locality(self.trials)
        self.assertEqual(loc["affected_party_mean_healthy_queries"], 0.0)
        self.assertGreater(loc["periodic_p5_mean_healthy_queries"], 0.0)

    def test_5_sha_lock_rejects_mismatch_and_results_match(self) -> None:
        mod.cmd_predict()
        with self.assertRaises(ValueError):
            mod.cmd_evaluate("0" * 64)
        if mod.RES_PATH.is_file():
            pred_sha = hashlib.sha256(mod.PRED_PATH.read_bytes()).hexdigest()
            res = json.loads(mod.RES_PATH.read_text(encoding="utf-8"))
            self.assertEqual(res["prediction_sha256"], pred_sha)
            self.assertEqual(res["passed_count"], 6)


if __name__ == "__main__":
    unittest.main()
