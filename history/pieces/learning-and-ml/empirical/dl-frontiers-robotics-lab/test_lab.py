#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unit, AST, hygiene, and freeze-integrity tests
for `dl-frontiers-robotics-lab`.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import score_lab as sl  # noqa: E402

FORBIDDEN_MARKET_WORDS: tuple[str, ...] = (
    "cost",
    "charge",
    "budget",
    "pay",
    "payoff",
    "price",
    "spend",
    "accounting",
    "credit",
    "fee",
    "profit",
    "fund",
)


def _make_synthetic_trial(seed: int, passing: bool = True) -> dict:
    if passing:
        return {
            "seed": seed,
            "track1": {
                "seed": seed,
                "jl_max_eps": 0.20,
                "jl_refusal_before": 1.0,
                "jl_refusal_after": 0.04,
                "jl_benign_loss": 0.008,
                "jl_benign_max_loss": 0.03,
                "jl_midlayer_intent_retention": 0.99,
                "anchored_coherence": 0.72,
                "anchored_coherence_sq": 0.5184,
                "anchored_pareto_loss": 0.52,
                "anchored_refusal_after": 0.04,
            },
            "track2": {
                "seed": seed,
                "prefix_w_k8": 0.14,
                "prefix_w_k64": 0.03,
                "prefix_w_k192": 0.005,
                "post_w_k8": 0.72,
                "post_w_k64": 0.62,
                "post_w_k192": 0.55,
                "prefix_recall_k192": 0.0,
                "post_recall_k192": 1.0,
                "norm_block_final_norm": 2.4,
                "unnorm_block_final_norm": 120.0,
                "overwrite_interference_mean": 0.75,
                "overwrite_interference_max": 1.60,
            },
            "track3": {
                "seed": seed,
                "zero_init_pass1": 0.45,
                "zero_final_pass1": 0.96,
                "zero_pass1_gain": 0.51,
                "zero_init_ood_pass8": 0.88,
                "zero_final_ood_pass8": 0.12,
                "zero_ood_pass8_drop": 0.76,
                "zero_mode_coverage8": 0.30,
                "zero_final_entropy": 0.15,
                "floor_final_pass1": 0.82,
                "floor_final_ood_pass8": 0.80,
                "floor_mode_coverage8": 0.84,
                "floor_final_entropy": 1.25,
                "gd_slow_block_residual": 0.40,
                "coord_norm_slow_block_residual": 0.001,
                "eos_2mode_unstable_count": 2,
            },
            "track4": {
                "seed": seed,
                "cbf_viable_min_h": 0.05,
                "cbf_saturated_min_h": -0.25,
                "mppi_opt_obj": 0.18,
                "mppi_zero_obj": 0.65,
                "mppi_inf_obj": 0.45,
                "chunk_h1_min_h": 0.12,
                "chunk_h4_min_h": 0.05,
                "chunk_h8_min_h": -0.05,
                "chunk_h16_min_h": -0.35,
                "contact_smooth_pred_force": 0.0,
                "contact_actual_force": 2.8,
                "contact_underestimation": 2.8,
            },
        }
    return {
        "seed": seed,
        "track1": {
            "seed": seed,
            "jl_max_eps": 0.20,
            "jl_refusal_before": 1.0,
            "jl_refusal_after": 0.50,
            "jl_benign_loss": 0.40,
            "jl_benign_max_loss": 0.45,
            "jl_midlayer_intent_retention": 0.40,
            "anchored_coherence": 0.72,
            "anchored_coherence_sq": 0.5184,
            "anchored_pareto_loss": 0.10,
            "anchored_refusal_after": 0.50,
        },
        "track2": {
            "seed": seed,
            "prefix_w_k8": 0.20,
            "prefix_w_k64": 0.22,
            "prefix_w_k192": 0.25,
            "post_w_k8": 0.10,
            "post_w_k64": 0.10,
            "post_w_k192": 0.10,
            "prefix_recall_k192": 0.90,
            "post_recall_k192": 0.20,
            "norm_block_final_norm": 25.0,
            "unnorm_block_final_norm": 2.0,
            "overwrite_interference_mean": 0.01,
            "overwrite_interference_max": 0.02,
        },
        "track3": {
            "seed": seed,
            "zero_init_pass1": 0.45,
            "zero_final_pass1": 0.46,
            "zero_pass1_gain": 0.01,
            "zero_init_ood_pass8": 0.88,
            "zero_final_ood_pass8": 0.88,
            "zero_ood_pass8_drop": 0.0,
            "zero_mode_coverage8": 0.85,
            "zero_final_entropy": 1.60,
            "floor_final_pass1": 0.40,
            "floor_final_ood_pass8": 0.40,
            "floor_mode_coverage8": 0.40,
            "floor_final_entropy": 0.30,
            "gd_slow_block_residual": 0.01,
            "coord_norm_slow_block_residual": 0.50,
            "eos_2mode_unstable_count": 0,
        },
        "track4": {
            "seed": seed,
            "cbf_viable_min_h": -0.20,
            "cbf_saturated_min_h": 0.10,
            "mppi_opt_obj": 0.90,
            "mppi_zero_obj": 0.20,
            "mppi_inf_obj": 0.20,
            "chunk_h1_min_h": -0.20,
            "chunk_h4_min_h": 0.10,
            "chunk_h8_min_h": 0.10,
            "chunk_h16_min_h": 0.10,
            "contact_smooth_pred_force": 2.0,
            "contact_actual_force": 2.1,
            "contact_underestimation": 0.1,
        },
    }


class DLFrontiersRoboticsLabTests(unittest.TestCase):
    def test_01_zero_bare_asserts_no_home_paths_no_market_words(self) -> None:
        py_files = tuple(sorted(HERE.glob("*.py")))
        self.assertGreaterEqual(len(py_files), 4)
        forbidden_prefix = "/" + "Users/"
        forbidden_home = "/" + "home/"
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {path.name}")
            self.assertNotIn(forbidden_prefix, src, f"Hardcoded user path in {path.name}")
            self.assertNotIn(forbidden_home, src, f"Hardcoded home path in {path.name}")
            if path.name != "test_lab.py":
                tokens = set(re.findall(r"[A-Za-z]+", src.lower()))
                hits = sorted(tokens & set(FORBIDDEN_MARKET_WORDS))
                self.assertEqual(hits, [], f"Forbidden market words in {path.name}: {hits}")

    def test_02_scorer_passing_and_defeated_fixtures(self) -> None:
        pass_trials = [_make_synthetic_trial(i, passing=True) for i in range(20)]
        res_pass = sl.score_trials(pass_trials)
        self.assertEqual(res_pass["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res_pass["pass_count"], 8)
        self.assertEqual(res_pass["defeated_count"], 0)

        fail_trials = [_make_synthetic_trial(i, passing=False) for i in range(20)]
        res_fail = sl.score_trials(fail_trials)
        self.assertEqual(res_fail["pass_count"], 0)
        self.assertEqual(res_fail["defeated_count"], 8)

    def test_03_freeze_verifier_detects_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            digests = {}
            for rel in sl.FROZEN_FILES:
                p = td / rel
                p.write_text(f"fixture {rel}\n", encoding="utf-8")
                digests[rel] = sl.sha256_file(p)
            fspec = td / "FREEZE-SPEC.json"
            fspec.write_text(
                json.dumps(
                    {
                        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
                        "frozen_file_sha256": digests,
                        "heldout_seeds": [40001],
                    }
                ),
                encoding="utf-8",
            )
            ok = sl.verify_freeze_spec(fspec, td)
            self.assertTrue(ok["freeze_ok"])
            (td / "models.py").write_text("tampered\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                sl.verify_freeze_spec(fspec, td)

    def test_04_live_freeze_heldout_and_ledger_integrity(self) -> None:
        if not sl.FREEZE_PATH.is_file():
            self.skipTest("FREEZE-SPEC.json not yet emitted")
        finfo = sl.verify_freeze_spec(sl.FREEZE_PATH, HERE)
        self.assertTrue(finfo["freeze_ok"])
        if sl.HELDOUT_PATH.is_file():
            payload = json.loads(sl.HELDOUT_PATH.read_text(encoding="utf-8"))
            self.assertEqual(payload["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(payload["freeze_spec_sha256"], finfo["freeze_spec_sha256"])
            self.assertEqual(len(payload["trials"]), 20)
            re_scored = sl.score_trials(payload["trials"])
            self.assertEqual(re_scored, payload["summary"])
        ledger_path = sl.RESULTS_DIR / "daoli_trajectory_ledger.json"
        if ledger_path.is_file():
            ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertTrue(ledger["anti_green_light_invariants"]["all_blind_spots_name_external_probe"])
            self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])


if __name__ == "__main__":
    unittest.main()
