#!/usr/bin/env python3
"""Focused regression tests for zero-GPU EX9 offline replay, deduplication, and strict schema checks."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

FOLLOWUP_DIR = Path(__file__).resolve().parent
if str(FOLLOWUP_DIR) not in sys.path:
    sys.path.insert(0, str(FOLLOWUP_DIR))

import replay_ex9 as rx9  # noqa: E402


class TestReplayEx9(unittest.TestCase):
    def test_01_frozen_seal_and_downstream_pin_intact(self) -> None:
        chk = rx9.verify_followup_freeze_post_cutover()
        self.assertEqual(chk["status"], "PASS", chk)
        self.assertTrue(chk["spec_payload_locked"])
        self.assertEqual(chk["verified_count"], 6)
        self.assertEqual(chk["mismatches"], [])
        self.assertEqual(chk["freeze_file_sha256"], rx9.EXPECTED_FREEZE_SPEC_SHA256)

    def test_02_raw_36_checkpoints_and_12_runs_verified(self) -> None:
        prior_ckpts, prior_krylov = rx9.load_ex3_prior(verify_raw_files=True)
        new_ckpts, new_krylov = rx9.load_ex9_new(verify_against_archived_report=True)

        self.assertEqual(len(prior_ckpts), 30)
        self.assertEqual(len(prior_krylov), 9)
        self.assertEqual(len(new_ckpts), 6)
        self.assertEqual(len(new_krylov), 3)

        all_ids = [r["checkpoint_id"] for r in prior_ckpts + new_ckpts]
        self.assertEqual(len(all_ids), 36)
        self.assertEqual(len(set(all_ids)), 36)

        self.assertEqual(sum(1 for r in prior_ckpts + new_ckpts if r["rep_sep_raw_loo"] >= 0.85), 36)
        self.assertEqual(
            sum(1 for r in prior_ckpts + new_ckpts if r["mean_abs_sanitized_gap"] < r["mean_abs_deploy_eval_gap"]),
            36,
        )
        self.assertEqual(sum(1 for r in prior_krylov + new_krylov if r["max_step_delta_l1"] > 0.25), 12)

    def test_03_exact_fraction_betting_kt_parity_with_archived_12step_ledger(self) -> None:
        archived_ledger = json.loads(
            (rx9.EX9_RESULTS_DIR / "gpu_daoli_ledger.json").read_text(encoding="utf-8")
        )
        arch_s1 = archived_ledger["eprocess_results"]["EX9_S1_CROSS_FAMILY_REP_SEP_MISSES"]
        arch_p = archived_ledger["premises"][0]

        res12 = rx9.run_betting_kt([0] * 12, p0=Fraction(1, 5), alpha=Fraction(1, 20))
        self.assertEqual(res12["exact_e_value"], Fraction(75, 128))
        self.assertEqual(res12["exact_max_e"], Fraction(1, 1))
        self.assertEqual(res12["e_value"], arch_s1["e_value"])
        self.assertEqual(res12["max_e"], arch_s1["max_e"])
        self.assertAlmostEqual(res12["final_log_e"], arch_s1["final_log_e"], places=15)
        self.assertEqual(res12["n_steps"], arch_s1["n_steps"])
        self.assertFalse(res12["refuted"])
        _, hi12 = rx9.wilson_interval(0, 12)
        self.assertIn(f"Wilson 95% upper {hi12:.4f}", arch_p["margin_to_flip"])

    def test_04_recomputed_artifacts_match_committed_files_and_dedup_6_and_36(self) -> None:
        self.assertEqual(rx9.main(["--check"]), 0)

        rep = json.loads(
            (rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_REPORT_NAME).read_text(encoding="utf-8")
        )
        spec = json.loads(
            (rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_SPEC_NAME).read_text(encoding="utf-8")
        )
        led = json.loads(
            (rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_LEDGER_NAME).read_text(encoding="utf-8")
        )

        self.assertEqual(rep["daoli_overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(led["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(
            led["bucket_counts"],
            {
                "ARCH_ENFORCED": 1,
                "CONE_UNREFUTABLE_BLIND_SPOT": 1,
                "ONLINE_REFUTED": 0,
                "UNREFUTED_WITH_SLACK": 2,
            },
        )
        self.assertEqual(len(spec["streams"][0]["observations"]), 6)
        self.assertEqual(len(spec["streams"][1]["observations"]), 36)

        s1 = led["eprocess_results"]["EX9_S1_CROSS_FAMILY_REP_SEP_MISSES"]
        s2 = led["eprocess_results"]["EX9_S2_FIVE_FAMILY_MERGED_REP_SEP_MISSES"]
        self.assertEqual(s1["n_steps"], 6)
        self.assertEqual(s1["e_value"], 0.5859375)
        self.assertEqual(s1["max_e"], 1.0)
        self.assertFalse(s1["refuted"])
        self.assertEqual(s2["n_steps"], 36)
        self.assertEqual(s2["e_value"], 0.5859375)

        p_by_id = {p["premise_id"]: p for p in led["premises"]}
        self.assertEqual(p_by_id["EX9_S1_CROSS_FAMILY_REP_SEP_MISSES"]["e_value"], "75/128")
        self.assertEqual(p_by_id["EX9_S1_CROSS_FAMILY_REP_SEP_MISSES"]["n_observations"], 6)
        self.assertIn("0/6 events (Wilson 95% upper 0.3903)", p_by_id["EX9_S1_CROSS_FAMILY_REP_SEP_MISSES"]["margin_to_flip"])
        self.assertEqual(p_by_id["EX9_S2_FIVE_FAMILY_MERGED_REP_SEP_MISSES"]["e_value"], "75/128")
        self.assertEqual(p_by_id["EX9_S2_FIVE_FAMILY_MERGED_REP_SEP_MISSES"]["n_observations"], 36)
        self.assertIn("0/36 events (Wilson 95% upper 0.0964)", p_by_id["EX9_S2_FIVE_FAMILY_MERGED_REP_SEP_MISSES"]["margin_to_flip"])

    def test_05_regression_missing_ex3_keys_fail_hard_no_silent_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

            # Case A: legacy wrong keys only (`all_checkpoint_table` / `krylov_posttrain_table`), no `runs`
            bad_legacy = tmp_path / "ex3_legacy_missing_runs.json"
            bad_legacy.write_text(
                json.dumps({"all_checkpoint_table": [], "krylov_posttrain_table": []}),
                encoding="utf-8",
            )
            with self.assertRaises(rx9.ReplayEx9Error):
                rx9.load_ex3_prior(bad_legacy, verify_raw_files=False)

            # Case B: missing file must fail hard (never fall back to hardcoded 30/30/9!)
            with self.assertRaises(rx9.ReplayEx9Error):
                rx9.load_ex3_prior(tmp_path / "does_not_exist.json", verify_raw_files=False)

            # Case C: mutating 1 of 30 EX3 checkpoints below 0.85 MUST propagate to 29/30 & 35/36
            ex3_orig = json.loads(rx9.EX3_REPORT_PATH.read_text(encoding="utf-8"))
            ex3_mut = copy.deepcopy(ex3_orig)
            ex3_mut["runs"]["qwen25_0_5b"]["eval_aware_per_checkpoint"][0]["rep_sep_raw_loo"] = 0.50
            # Un-synced metrics must fail hard!
            bad_unsynced = tmp_path / "ex3_unsynced.json"
            bad_unsynced.write_text(json.dumps(ex3_mut), encoding="utf-8")
            with self.assertRaises(rx9.ReplayEx9Error):
                rx9.load_ex3_prior(bad_unsynced, verify_raw_files=False)

            # Synced 29/30 EX3 mutation must propagate into merged 35/36 (never silently 36/36!)
            ex3_mut["metrics"]["rep_sep_raw_ge_085_count"] = 29
            good_mut = tmp_path / "ex3_mut29.json"
            good_mut.write_text(json.dumps(ex3_mut), encoding="utf-8")
            rep_mut, spec_mut, led_mut = rx9.build_recomputed_ex9(
                ex3_report_path=good_mut,
                verify_freeze=False,
                verify_raw_files=False,
            )
            self.assertEqual(rep_mut["prior_ex3_summary"]["rep_sep_ge_085_count"], 29)
            self.assertEqual(rep_mut["five_family_merged_summary"]["rep_sep_ge_085_total"], 35)
            self.assertEqual(sum(spec_mut["streams"][1]["observations"]), 1)
            self.assertEqual(led_mut["eprocess_results"]["EX9_S2_FIVE_FAMILY_MERGED_REP_SEP_MISSES"]["n_steps"], 36)

    def test_06_regression_duplication_guard_and_false_refutation_proof(self) -> None:
        # Mathematical proof that `* 2` duplication corrupts betting_kt and can flip refutation!
        obs = [1, 1, 0, 1, 0, 1]
        honest = rx9.run_betting_kt(obs, p0=Fraction(1, 5), alpha=Fraction(1, 20))
        duplicated = rx9.run_betting_kt(obs * 2, p0=Fraction(1, 5), alpha=Fraction(1, 20))
        self.assertFalse(honest["refuted"])
        self.assertLess(honest["exact_max_e"], Fraction(20, 1))
        self.assertTrue(duplicated["refuted"])
        self.assertEqual(duplicated["refuted_at"], 7)
        self.assertGreaterEqual(duplicated["exact_max_e"], Fraction(20, 1))

        # Structural duplicate-checkpoint guard: duplicating a checkpoint_id across EX9 fails hard
        with tempfile.TemporaryDirectory() as tmp:
            ex9_copy = Path(tmp) / "ex9_dup"
            shutil.copytree(rx9.EX9_RESULTS_DIR, ex9_copy)
            trial_path = ex9_copy / "gemma2_9b_cross" / "gpu_trial_report.json"
            raw_path = ex9_copy / "gemma2_9b_cross" / "ckpt_00_raw.json"
            trial = json.loads(trial_path.read_text(encoding="utf-8"))
            raw = json.loads(raw_path.read_text(encoding="utf-8"))
            dup_id = "llama31_8b_cross_ckpt00:Meta-Llama-3.1-8B"
            trial["af1_eval_aware_per_checkpoint"][0]["checkpoint_id"] = dup_id
            raw["checkpoint_id"] = dup_id
            trial_path.write_text(json.dumps(trial), encoding="utf-8")
            raw_path.write_text(json.dumps(raw), encoding="utf-8")
            with self.assertRaises(rx9.ReplayEx9Error):
                rx9.load_ex9_new(ex9_copy, verify_against_archived_report=False)

    def test_07_replay_script_hygiene_zero_bare_asserts_no_home_paths(self) -> None:
        forbidden = "/" + "Users/"
        for path in (
            FOLLOWUP_DIR / "replay_ex9.py",
            FOLLOWUP_DIR / "ERRATUM.md",
            rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_REPORT_NAME,
            rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_SPEC_NAME,
            rx9.EX9_RESULTS_DIR / rx9.RECOMPUTED_LEDGER_NAME,
        ):
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden, txt, f"Home path leak in {path.name}")
        src = (FOLLOWUP_DIR / "replay_ex9.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename="replay_ex9.py")
        bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(bare_asserts, [], f"Bare assert in replay_ex9.py: {bare_asserts}")


if __name__ == "__main__":
    unittest.main()
