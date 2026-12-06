#!/usr/bin/env python3
"""Unit and invariant tests for live repository operational oversight dogfooding (Row FC1).

Pure Python 3 standard library only, ``-B -O`` safe, zero hardcoded absolute home paths.
"""

from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

DOGFOOD_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = DOGFOOD_DIR.parents[1]
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"

if str(DOGFOOD_DIR) not in sys.path:
    sys.path.insert(0, str(DOGFOOD_DIR))

import extract_telemetry  # noqa: E402
import run_dogfood  # noqa: E402


class TestLiveRepoOversightDogfood(unittest.TestCase):
    """Verify freeze integrity, anti-green-light certification, causality, and repo hygiene."""

    def test_freeze_spec_hashes_and_scored_flag(self) -> None:
        spec = run_dogfood.verify_freeze_spec(run_dogfood.FREEZE_SPEC_PATH)
        self.assertTrue(spec["heldout_scored"])
        self.assertEqual(spec["overall_certification_policy"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["total_commits"], 500)
        self.assertEqual(spec["dev_count"], 300)
        self.assertEqual(spec["heldout_count"], 200)
        self.assertEqual(len(spec["frozen_hashes"]), 4)

    def test_results_json_matches_fresh_evaluation_and_certification(self) -> None:
        results_path = run_dogfood.DEFAULT_RESULTS_PATH
        self.assertTrue(results_path.is_file(), "results/dogfood_results.json must exist")
        on_disk = json.loads(results_path.read_text(encoding="utf-8"))
        fresh = run_dogfood.evaluate_dogfood(verify_freeze=True)
        self.assertEqual(on_disk, fresh)

        self.assertEqual(on_disk["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for split_key in ("dev_split", "held_out_split"):
            ledger = on_disk[split_key]["trajectory_ledger"]
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            inv = ledger["anti_green_light_invariants"]
            self.assertFalse(inv["finite_logs_certify_universal"])
            self.assertTrue(inv["all_unrefuted_carry_margin_to_flip"])
            self.assertTrue(inv["all_blind_spots_name_external_probe"])

    def test_determinism_across_hash_seeds(self) -> None:
        run_dogfood.verify_determinism()

    def test_causal_non_leakage_of_online_arms(self) -> None:
        dataset = extract_telemetry.extract_dataset()
        records = dataset["records"]
        baseline_outputs = run_dogfood.run_all_arms_causally(records)

        # Perturb future held-out records (t >= 300) and all downstream labels;
        # dev arm decisions (t < 300) must remain bit-for-bit identical.
        perturbed = [dict(r) for r in records]
        for idx, rec in enumerate(perturbed):
            rec["y_incident"] = 1 - int(rec["y_incident"])
            if idx >= extract_telemetry.DEV_COUNT:
                rec["self_remediation"] = 1
                rec["hot_count"] = 5
                rec["stress_score"] = 1.0
                rec["files"] = ["_process/BECOMING-WORKBOARD.md"]
        perturbed_outputs = run_dogfood.run_all_arms_causally(perturbed)

        for arm_name in run_dogfood.ARM_NAMES:
            self.assertEqual(
                baseline_outputs[arm_name][: extract_telemetry.DEV_COUNT],
                perturbed_outputs[arm_name][: extract_telemetry.DEV_COUNT],
                f"Causal leakage detected in {arm_name}",
            )

    def test_metrics_and_mcnemar_accounting_invariants(self) -> None:
        on_disk = json.loads(run_dogfood.DEFAULT_RESULTS_PATH.read_text(encoding="utf-8"))
        for split_key, expected_n in (("dev_split", 300), ("held_out_split", 200)):
            split_obj = on_disk[split_key]
            for arm_name, m in split_obj["arm_metrics"].items():
                self.assertEqual(m["n_commits"], expected_n, arm_name)
                self.assertEqual(m["tp"] + m["fp"] + m["fn"] + m["tn"], expected_n, arm_name)
                self.assertEqual(m["tp"] + m["fn"], m["positives"], arm_name)
                self.assertEqual(m["fp"] + m["tn"], m["negatives"], arm_name)
            for comp_name, c in split_obj["paired_comparisons"].items():
                mc = c["mcnemar_correctness"]
                self.assertEqual(
                    mc["wins_a_correct_b_wrong"]
                    + mc["losses_a_wrong_b_correct"]
                    + mc["ties_both_correct"]
                    + mc["ties_both_wrong"],
                    expected_n,
                    comp_name,
                )
                self.assertEqual(
                    mc["wins_a_correct_b_wrong"] + mc["losses_a_wrong_b_correct"],
                    mc["discordant_total"],
                    comp_name,
                )

    def test_no_bare_asserts_in_production_python(self) -> None:
        for fname in ("extract_telemetry.py", "run_dogfood.py"):
            src = (DOGFOOD_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {fname}")

    def test_no_pycache_and_no_hardcoded_home_paths(self) -> None:
        for root in (DOGFOOD_DIR, RUNTIME_DIR):
            pycaches = [p for p in root.rglob("__pycache__") if p.is_dir()]
            self.assertEqual(pycaches, [], f"Unexpected __pycache__ under {root}: {pycaches}")

        forbidden_prefix = chr(47) + "Users" + chr(47)
        owned_files = [
            DOGFOOD_DIR / "PROTOCOL.md",
            DOGFOOD_DIR / "FREEZE-SPEC.json",
            DOGFOOD_DIR / "extract_telemetry.py",
            DOGFOOD_DIR / "run_dogfood.py",
            DOGFOOD_DIR / "test_dogfood.py",
            DOGFOOD_DIR / "RESULTS.md",
            DOGFOOD_DIR / "results" / "dogfood_results.json",
        ]
        for path in owned_files:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(
                forbidden_prefix,
                text,
                f"Hardcoded home path prefix found in {path.name}",
            )


if __name__ == "__main__":
    unittest.main()
