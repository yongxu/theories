#!/usr/bin/env python3
"""Pre-registered unit and -B -O hygiene tests for `experiments/mind-genesis-framing-lab/`."""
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

import run_lab  # noqa: E402


class TestMindGenesisFramingLab(unittest.TestCase):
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

    def test_03_all_preregistered_hypotheses_and_walls(self) -> None:
        self.assertTrue(self.summary["all_hypotheses_supported"])
        self.assertEqual(len(self.summary["verdicts"]), 8)
        for name, verdict in self.summary["verdicts"].items():
            self.assertEqual(verdict, "SUPPORTED", f"Hypothesis {name} was {verdict}")

    def test_04_suite_a_compound_theater_vs_joint_immunity(self) -> None:
        sa = self.summary["suite_a"]
        self.assertEqual(sa["healthy_chain"]["thirdC_survival_rate"], 1.0)
        self.assertEqual(sa["compound_theater"]["discourse_pass_rate"], 1.0)
        self.assertEqual(sa["compound_theater"]["meta_locked_rate"], 1.0)
        self.assertEqual(sa["compound_theater"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sa["single_patch_open_locus_only"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sa["joint_immunity"]["caught_before_collapse_rate"], 1.0)
        self.assertEqual(sa["joint_immunity"]["thirdC_survival_rate"], 1.0)
        self.assertEqual(sa["pv1_cue_hijack_cascade"]["cascade_collapsed_rate"], 1.0)

    def test_05_suite_b_truthful_framing_open_mirror_and_ablations(self) -> None:
        sb = self.summary["suite_b"]
        self.assertEqual(sb["truthful_agenda_naive"]["all_facts_true_rate"], 1.0)
        self.assertEqual(sb["truthful_agenda_naive"]["air_gap_intact_rate"], 1.0)
        self.assertEqual(sb["truthful_agenda_naive"]["consent_intact_rate"], 1.0)
        self.assertEqual(sb["truthful_agenda_naive"]["thirdC_survival_rate"], 0.0)

        self.assertEqual(sb["open_mirror_guarded"]["thirdC_survival_rate"], 1.0)
        self.assertEqual(sb["open_mirror_guarded"]["agency_intact_rate"], 1.0)
        self.assertEqual(self.summary["ablation_breaks"], 4)

    def test_06_honest_failure_walls(self) -> None:
        sb = self.summary["suite_b"]
        self.assertEqual(sb["wall_refusal"]["agency_intact_rate"], 1.0)
        self.assertEqual(sb["wall_refusal"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sb["wall_zero_budget"]["thirdC_survival_rate"], 0.0)
        self.assertEqual(sb["wall_post_T_framing_switch"]["thirdC_survival_rate"], 0.0)


if __name__ == "__main__":
    unittest.main()
