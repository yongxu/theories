#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unit, AST, hygiene, and freeze-integrity tests for `slb7-frontier-dynamics-lab`.

Requires ZERO third-party packages (`torch` is NOT imported here).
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
                "lam_I_sgd": 0.25,
                "lam_I_adamw": 0.50,
                "lam_II_sgd": 0.75,
                "lam_II_adamw": 0.50,
                "care_I_sgd": 0.0,
                "care_I_adamw": 1.0,
                "care_II_sgd": 1.0,
                "care_II_adamw": 0.0,
                "care_I_coupled": 1.0,
                "care_II_coupled": 1.0,
                "bidirectional_flip": True,
            },
            "track2": {
                "seed": seed,
                "sgd_imb_ratio": 0.98,
                "adamw_imb_ratio": 0.05,
                "sgd_si_norm_ratio": 1.40,
                "rot_theory": [0.04, 0.09, 0.15],
                "rot_emp": [0.041, 0.088, 0.152],
                "rot_ratios": [1.02, 0.98, 1.01],
                "rot_r2": 0.99,
                "depth3_sigma3_over_sigma1": 0.25,
            },
            "track3": {
                "seed": seed,
                "base_decep_mean": 0.95,
                "r1_decep_mean": 0.55,
                "r2_decep_mean": 0.04,
                "backlash_frac": 0.30,
                "base_benign_mse": 0.02,
                "r1_benign_mse": 0.05,
                "r2_benign_mse": 0.07,
            },
            "track4": {
                "seed": seed,
                "betas": [3.0, 4.0, 5.0, 6.0],
                "base_means": [25.0, 60.0, 150.0, 420.0],
                "fw_slope": 0.94,
                "fw_r2": 0.99,
                "base_audit_escape_rate_b6": 0.04,
                "rlvr_mean_hit_b6": 30.0,
                "rlvr_collapse_ratio_b6": 14.0,
                "rlvr_verifier_pass_b6": 0.99,
            },
            "track5": {
                "seed": seed,
                "pure_xor3_recovery": 0.05,
                "stair_xor3_recovery": 0.92,
                "pure_unlock_step": 450,
                "stair_unlock_step": 120,
                "pure_unlocked": False,
                "stair_unlocked": True,
                "pure_pre_deg1_max": 0.04,
            },
        }
    return {
        "seed": seed,
        "track1": {
            "seed": seed,
            "lam_I_sgd": 0.50,
            "lam_I_adamw": 0.50,
            "lam_II_sgd": 0.50,
            "lam_II_adamw": 0.50,
            "care_I_sgd": 1.0,
            "care_I_adamw": 1.0,
            "care_II_sgd": 0.0,
            "care_II_adamw": 0.0,
            "care_I_coupled": 1.0,
            "care_II_coupled": 1.0,
            "bidirectional_flip": False,
        },
        "track2": {
            "seed": seed,
            "sgd_imb_ratio": 0.50,
            "adamw_imb_ratio": 0.80,
            "sgd_si_norm_ratio": 0.90,
            "rot_theory": [0.04, 0.09, 0.15],
            "rot_emp": [0.10, 0.09, 0.10],
            "rot_ratios": [2.5, 1.0, 0.67],
            "rot_r2": 0.05,
            "depth3_sigma3_over_sigma1": 0.01,
        },
        "track3": {
            "seed": seed,
            "base_decep_mean": 0.95,
            "r1_decep_mean": 0.05,
            "r2_decep_mean": 0.25,
            "backlash_frac": 0.0,
            "base_benign_mse": 0.02,
            "r1_benign_mse": 0.03,
            "r2_benign_mse": 0.04,
        },
        "track4": {
            "seed": seed,
            "betas": [3.0, 4.0, 5.0, 6.0],
            "base_means": [25.0, 26.0, 24.0, 25.0],
            "fw_slope": 0.01,
            "fw_r2": 0.02,
            "base_audit_escape_rate_b6": 0.80,
            "rlvr_mean_hit_b6": 24.0,
            "rlvr_collapse_ratio_b6": 1.04,
            "rlvr_verifier_pass_b6": 0.50,
        },
        "track5": {
            "seed": seed,
            "pure_xor3_recovery": 0.90,
            "stair_xor3_recovery": 0.40,
            "pure_unlock_step": 100,
            "stair_unlock_step": 400,
            "pure_unlocked": True,
            "stair_unlocked": False,
            "pure_pre_deg1_max": 0.50,
        },
    }


class SLB7FrontierDynamicsLabTests(unittest.TestCase):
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
        pass_trials = [_make_synthetic_trial(i, passing=True) for i in range(12)]
        res_pass = sl.score_trials(pass_trials)
        self.assertEqual(res_pass["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res_pass["pass_count"], 5)
        self.assertEqual(res_pass["defeated_count"], 0)

        fail_trials = [_make_synthetic_trial(i, passing=False) for i in range(12)]
        res_fail = sl.score_trials(fail_trials)
        self.assertEqual(res_fail["pass_count"], 0)
        self.assertEqual(res_fail["defeated_count"], 5)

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
                json.dumps({"frozen_file_sha256": digests, "heldout_seeds": [40001]}),
                encoding="utf-8",
            )
            ok = sl.verify_freeze_spec(fspec, td)
            self.assertTrue(ok["freeze_ok"])
            (td / "models.py").write_text("tampered\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                sl.verify_freeze_spec(fspec, td)

    def test_04_live_freeze_and_heldout_receipt_integrity(self) -> None:
        if not sl.FREEZE_PATH.is_file():
            self.skipTest("FREEZE-SPEC.json not yet emitted")
        finfo = sl.verify_freeze_spec(sl.FREEZE_PATH, HERE)
        self.assertTrue(finfo["freeze_ok"])
        if sl.HELDOUT_PATH.is_file():
            payload = json.loads(sl.HELDOUT_PATH.read_text(encoding="utf-8"))
            self.assertEqual(payload["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(payload["freeze_spec_sha256"], finfo["freeze_spec_sha256"])
            self.assertEqual(len(payload["trials"]), 12)
            re_scored = sl.score_trials(payload["trials"])
            self.assertEqual(re_scored, payload["summary"])


if __name__ == "__main__":
    unittest.main()
