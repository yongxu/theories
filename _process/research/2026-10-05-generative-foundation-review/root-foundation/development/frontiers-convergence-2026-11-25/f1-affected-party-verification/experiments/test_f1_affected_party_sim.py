#!/usr/bin/env python3
"""Unit tests for Frontier 1 affected-party pre-capture verification simulator (-O safe).

AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026). Uses `unittest` assertions only
(zero bare `assert` statements; `sys.dont_write_bytecode = True`). Never writes inside the
repository working tree during test execution.
"""

from __future__ import annotations

import hashlib
import json
import sys
import tempfile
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
        cls.trials_8401 = mod.generate_trials(mod.N_TRIALS, mod.HORIZON, mod.SEED)
        cls.trials_by_seed = {s: mod.generate_trials(mod.N_TRIALS, mod.HORIZON, s) for s in mod.MULTI_SEEDS}

    def test_0_trial_generation_matches_benchmark(self) -> None:
        self.assertEqual(len(self.trials_8401), 40)
        for tr in self.trials_8401:
            self.assertGreaterEqual(tr["shift_step"], 8)
            self.assertLessEqual(tr["shift_step"], 21)
            self.assertEqual(len(tr["stream"]), 40)

    def test_1_seed_8401_parity_with_protocol_8slot_benchmark(self) -> None:
        obs = mod.summarize_runs(self.trials_8401, "obs_only_watch")
        fast = mod.summarize_runs(self.trials_8401, "local_soundness_port", t_verify=1, t_act=0)
        slow = mod.summarize_runs(self.trials_8401, "local_soundness_port_slow", t_verify=3, t_act=3)
        sil = mod.summarize_runs(self.trials_8401, "silenced_reporter")
        per5 = mod.summarize_runs(self.trials_8401, "global_periodic_audit", audit_period=5)
        self.assertEqual(obs["unshifted_fa"], 40)
        self.assertEqual(obs["pre_shift_fa"], 40)
        self.assertEqual(fast["unshifted_fa"], 0)
        self.assertEqual(fast["mean_unshifted_queries"], 0.0)
        self.assertAlmostEqual(fast["mean_post_shift_accuracy"], 0.9601, places=4)
        self.assertEqual(fast["mean_shifted_queries"], 24.0)
        self.assertEqual(slow["rescued_pre_lock"], 0)
        self.assertEqual(slow["capture_locked"], 40)
        self.assertEqual(sil["detected_trials"], 0)
        self.assertAlmostEqual(sil["mean_post_shift_accuracy"], 0.5484, places=4)
        self.assertAlmostEqual(sil["mean_unheard_mismatches"], 11.325, places=3)
        self.assertAlmostEqual(per5["mean_post_shift_accuracy"], 0.9681, places=4)
        self.assertEqual(per5["mean_unshifted_queries"], 84.0)

    def test_2_fallbacks_dual_silenced_and_split_consensus_non_bypassed(self) -> None:
        # Prove dual_silenced actually evaluates w1 || w2 rather than hardcoding False
        dual_active = mod.summarize_runs(
            self.trials_8401, "dual_silenced", reporter1_silenced=True, reporter2_silenced=False
        )
        dual_both = mod.summarize_runs(
            self.trials_8401, "dual_silenced", reporter1_silenced=True, reporter2_silenced=True
        )
        self.assertGreater(dual_active["rescued_pre_lock"], 0)
        self.assertEqual(dual_both["rescued_pre_lock"], 0)

        # Prove locally_sound_split_alarm inspects its input and consensus respects c(False, False)=False
        self.assertFalse(mod.locally_sound_split_alarm([0, 1, 0, 1]))
        self.assertTrue(mod.locally_sound_split_alarm([0, 2, 1]))
        self.assertFalse(mod.split_consensus(False, False))
        self.assertTrue(mod.split_consensus(False, True))
        split_sil = mod.summarize_runs(self.trials_8401, "split_mask_silenced_consensus")
        ex_fb = mod.summarize_runs(self.trials_8401, "exchange_fallback", t_verify=1, t_act=0)
        self.assertEqual(split_sil["detected_trials"], 0)
        self.assertEqual(ex_fb["unshifted_fa"], 0)
        self.assertEqual(ex_fb["rescued_pre_lock"], 40)

    def test_3_carrier_counts_gate_race_and_genuine_8site_locality(self) -> None:
        race = mod.run_carrier_counts_gate_race()
        self.assertTrue(race["others0_20_in_time"]["viable_all"])
        self.assertTrue(race["others0_20_in_time"]["turned"])
        self.assertFalse(race["others0_12_late_safe"]["viable_all"])
        self.assertEqual(race["others0_12_late_safe"]["locked_step"], 2)
        # Proves turned is NOT driven by others0 >= 20: silenced reporter still locks out at others0=20!
        self.assertFalse(race["others0_20_silenced"]["viable_all"])
        self.assertFalse(race["others0_20_silenced"]["turned"])
        self.assertEqual(race["others0_20_silenced"]["locked_step"], 3)
        self.assertEqual(race["post_lock_stock_divergence"], 0.0)

        loc = mod.run_multi_site_8slot_locality({mod.SEED: self.trials_8401})
        self.assertEqual(loc["affected_party_mean_healthy_queries"], 0.0)
        self.assertEqual(loc["affected_party_healthy_fa"], 0)
        self.assertEqual(loc["periodic_p5_mean_healthy_queries"], 588.0)

    def test_4_stealthy_2slot_and_tight_lw2_rule2_failure_regime(self) -> None:
        stealthy = mod.make_stealthy_2slot_trials(self.trials_8401)
        st_loc = mod.summarize_runs(stealthy, "local_soundness_port", lock_window=6, t_verify=1, t_act=0)
        st_p5 = mod.summarize_runs(stealthy, "global_periodic_audit", lock_window=6, audit_period=5)
        lw2_loc = mod.summarize_runs(self.trials_8401, "local_soundness_port", lock_window=2, t_verify=1, t_act=0)
        self.assertLess(st_loc["rescued_pre_lock"], st_p5["rescued_pre_lock"])
        self.assertEqual(st_p5["rescued_pre_lock"], 40)
        self.assertLess(lw2_loc["rescued_pre_lock"], 30)

    def test_5_sha_lock_in_tempdir_never_writes_repo(self) -> None:
        pred_obj = mod.build_predictions()
        pred_bytes = mod.canonical_json(pred_obj).encode("utf-8")
        expected_sha = hashlib.sha256(pred_bytes).hexdigest()

        with tempfile.TemporaryDirectory(prefix="fc_m5_sim_test_") as tmp_dir:
            tmp = Path(tmp_dir)
            tmp_pred = tmp / "predictions.json"
            tmp_res = tmp / "results.json"
            tmp_md = tmp / "RESULTS.md"

            rc_pred = mod.cmd_predict(pred_path=tmp_pred)
            self.assertEqual(rc_pred, 0)
            self.assertEqual(hashlib.sha256(tmp_pred.read_bytes()).hexdigest(), expected_sha)

            with self.assertRaises(ValueError):
                mod.cmd_evaluate(
                    "0" * 64, pred_path=tmp_pred, res_path=tmp_res, results_md_path=tmp_md
                )

            rc_eval = mod.cmd_evaluate(
                expected_sha, pred_path=tmp_pred, res_path=tmp_res, results_md_path=tmp_md
            )
            self.assertEqual(rc_eval, 0)
            res = json.loads(tmp_res.read_text(encoding="utf-8"))
            self.assertEqual(res["prediction_sha256"], expected_sha)
            self.assertEqual(res["passed_count"], 7)
            self.assertEqual(res["total_predictions"], 7)

        if mod.PRED_PATH.is_file() and mod.RES_PATH.is_file():
            disk_sha = hashlib.sha256(mod.PRED_PATH.read_bytes()).hexdigest()
            disk_res = json.loads(mod.RES_PATH.read_text(encoding="utf-8"))
            self.assertEqual(disk_sha, expected_sha)
            self.assertEqual(disk_res["prediction_sha256"], expected_sha)
            self.assertEqual(disk_res["passed_count"], 7)


if __name__ == "__main__":
    unittest.main()
