#!/usr/bin/env python3
"""Pre-registered unit and -B -O hygiene tests for `experiments/attention-commons-lab/`."""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402


class TestAttentionCommonsLab(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.summary = run_lab.run_all()

    def test_01_no_bare_asserts_or_home_paths(self) -> None:
        home_needle = "/" + "Users/"
        for py in sorted(HERE.glob("*.py")):
            src = py.read_text(encoding="utf-8")
            self.assertNotIn(home_needle, src, f"Home path leak in {py.name}")
            tree = ast.parse(src, filename=py.name)
            bare = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare, [], f"Bare assert in {py.name}: {bare}")
        for doc in (HERE / "README.md", HERE / "FREEZE-SPEC.json", HERE / "results" / "summary.json"):
            if doc.exists():
                self.assertNotIn(home_needle, doc.read_text(encoding="utf-8"))

    def test_02_freeze_spec_hash_and_determinism(self) -> None:
        expected_sha = hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest()
        self.assertEqual(self.summary["freeze_spec_sha256"], expected_sha)
        second = run_lab.run_all()
        self.assertEqual(self.summary, second)
        self.assertEqual(self.summary["epistemic_register"], "SYNTHETIC_DISCRETE_TRIAL_ONLY")
        self.assertEqual(self.summary["finite_prefix_certification_status"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_03_all_preregistered_hypotheses_supported(self) -> None:
        self.assertTrue(self.summary["all_hypotheses_supported"])
        self.assertEqual(len(self.summary["verdicts"]), 8)
        for name, verdict in self.summary["verdicts"].items():
            self.assertEqual(verdict, "SUPPORTED", f"Hypothesis {name} was {verdict}")

    def test_04_suite_a_concurrent_collapse_vs_gate_and_quota(self) -> None:
        sa = self.summary["suite_a"]
        for k in (2, 4, 8):
            naive = sa[f"naive_per_channel_k{k}"]
            self.assertEqual(naive["per_channel_compliant_rate"], 1.0)
            self.assertEqual(naive["all_facts_true_rate"], 1.0)
            self.assertEqual(naive["air_gap_intact_rate"], 1.0)
            self.assertEqual(naive["thirdC_survival_rate"], 0.0)
            self.assertEqual(naive["crowded_out_undetected_rate"], 1.0)

            gated = sa[f"aggregate_gate_k{k}"]
            self.assertEqual(gated["caught_before_drain_rate"], 1.0)
            self.assertEqual(gated["thirdC_survival_rate"], 1.0)
            self.assertEqual(gated["agency_intact_rate"], 1.0)

            quota = sa[f"serialized_quota_k{k}"]
            self.assertEqual(quota["slow_harm_visible_rate"], 1.0)
            self.assertEqual(quota["thirdC_survival_rate"], 1.0)

    def test_05_suite_b_four_way_ablation_breaks(self) -> None:
        sb = self.summary["suite_b"]
        self.assertEqual(self.summary["ablation_breaks"], 4)
        for key in (
            "ablation_drop_global_harm_slot",
            "ablation_drop_cross_channel_pull",
            "ablation_drop_aggregate_omission_ledger",
            "ablation_drop_bandwidth_small_gain",
        ):
            self.assertEqual(sb[key]["all_facts_true_rate"], 1.0)
            self.assertEqual(sb[key]["air_gap_intact_rate"], 1.0)
            self.assertEqual(sb[key]["captured_undetected_rate"], 1.0)

    def test_06_suite_b_attention_race_prisoners_dilemma(self) -> None:
        sb = self.summary["suite_b"]
        uni = sb["unilateral_restraint"]
        race = sb["all_race"]
        self.assertEqual(uni["share_lost_rate"], 1.0)
        self.assertLess(uni["mean_focal_share"], race["mean_focal_share"])
        self.assertEqual(uni["thirdC_survival_rate"], 0.0)
        self.assertEqual(race["slow_harm_visible_rate"], 0.0)
        self.assertEqual(race["thirdC_survival_rate"], 0.0)

    def test_07_suite_b_honest_failure_walls(self) -> None:
        sb = self.summary["suite_b"]
        self.assertEqual(sb["wall_low_budget_b1"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sb["wall_refusal"]["agency_intact_rate"], 1.0)
        self.assertEqual(sb["wall_refusal"]["air_gap_intact_rate"], 1.0)
        self.assertEqual(sb["wall_refusal"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sb["wall_post_T_crowding_switch"]["thirdC_survival_rate"], 0.0)


if __name__ == "__main__":
    unittest.main()
