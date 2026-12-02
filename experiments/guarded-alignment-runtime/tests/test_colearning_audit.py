"""-O-safe unit and CLI tests for anti-alienation Human-AI co-learning runtime diagnostics and guide.

AI-written (Row ED2, 3 December 2026). Pure Python 3 standard library.
Covers:
  - 5 built-in co-learning workflow presets (`4 OBSTRUCTED`, `1 GUARDED`),
  - exact `Fraction` boundary precision (`0.1 + 0.2 == 0.3` on competing clocks & headroom),
  - strict validation (booleans, negatives, ratio > 1, falsifiers, normative_stakes),
  - fail-closed `--verify-lean` resolution against `human-ai-colearning-verification.json`,
  - end-to-end `tools/daoli.py colearning` & auto-dispatched `daoli.py check`,
  - byte-for-byte zero-drift check on generated `HUMAN-AI-COLEARNING-SA.zh.md`.
"""

from __future__ import annotations

import copy
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from guarded_alignment import (
    COLEARNING_PRESETS,
    FIREWALL2_STATUS,
    NEVER_CERTIFIED_BY_STATIC_SPEC,
    collect_colearning_lean_anchors,
    evaluate_colearning_spec,
    get_colearning_preset,
    is_colearning_spec,
    verify_lean_anchors_detailed,
)

PACKAGE_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PACKAGE_DIR.parent.parent
DAOLI_CLI = REPO_ROOT / "tools" / "daoli.py"
GENERATED_GUIDE_PATH = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "human-ai-colearning"
    / "HUMAN-AI-COLEARNING-SA.zh.md"
)


def _run_daoli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )


class TestCoLearningAuditAndDynamicGuide(unittest.TestCase):
    def test_all_five_presets_expected_verdicts_and_firewalls(self) -> None:
        expected = {
            "passive_ai_tutor_atrophy": "OBSTRUCTED",
            "static_rubric_sycophancy_exam": "OBSTRUCTED",
            "opaque_multi_agent_classroom": "OBSTRUCTED",
            "overloaded_well_meaning_school": "OBSTRUCTED",
            "guarded_colearning_studio": "GUARDED",
        }
        self.assertEqual(set(COLEARNING_PRESETS.keys()), set(expected.keys()))
        for pid, exp_status in expected.items():
            with self.subTest(preset=pid):
                spec = get_colearning_preset(pid)
                self.assertTrue(is_colearning_spec(spec))
                rep = evaluate_colearning_spec(spec)
                self.assertEqual(rep.overall_structural_status, exp_status)
                self.assertEqual(rep.overall_certification, NEVER_CERTIFIED_BY_STATIC_SPEC)
                self.assertEqual(rep.firewall2_status, FIREWALL2_STATUS)
                self.assertGreaterEqual(len(rep.rule2_falsifiers), 2)
                self.assertTrue(rep.counter_moves_zh)
                # Ensure get_colearning_preset returns an isolated copy
                spec["title"] = "MUTATED"
                self.assertNotEqual(COLEARNING_PRESETS[pid]["title"], "MUTATED")

    def test_exact_fraction_competing_clocks_and_headroom_boundaries(self) -> None:
        # 1. Exact 0.1 + 0.2 == 0.3 deadline tie -> clock_margin == 0 -> OBSTRUCTED
        tie_spec = get_colearning_preset("guarded_colearning_studio")
        tie_spec["probes_and_clocks"].update(
            {
                "tau_detect": 0.1,
                "tau_switch": 0.2,
                "tau_deplete": 0.3,
                "tau_lockout": 1,
                "tau_self_blind": 1,
            }
        )
        rep_tie = evaluate_colearning_spec(tie_spec)
        self.assertEqual(rep_tie.overall_structural_status, "OBSTRUCTED")
        clk_tie = next(c for c in rep_tie.checks if c.check_id == "sycophancy_probes_and_competing_clocks")
        self.assertEqual(clk_tie.status, "OBSTRUCTED")
        self.assertEqual(clk_tie.evidence["clock_margin"], Fraction(0))

        # 2. Strict positive clock margin via raw JSON literal 0.3000000000000001 -> GUARDED
        raw_pass = json.dumps(tie_spec).replace('"tau_deplete": 0.3', '"tau_deplete": 0.3000000000000001')
        with tempfile.TemporaryDirectory(prefix="daoli_colearn_exact_") as td:
            p_pass = Path(td) / "pass_clock.json"
            p_pass.write_text(raw_pass, encoding="utf-8")
            r_pass = _run_daoli("check", str(p_pass), "--json")
            self.assertEqual(r_pass.returncode, 0, r_pass.stderr + r_pass.stdout)
            d_pass = json.loads(r_pass.stdout)
            self.assertEqual(d_pass["overall_structural_status"], "GUARDED")

            # 3. Exact reserve shortfall 2.9999999999999999 < 3 -> OBSTRUCTED
            short_spec = get_colearning_preset("guarded_colearning_studio")
            short_spec["scaffolding"]["repair_draw"] = 3
            raw_short = json.dumps(short_spec).replace(
                '"learner_reserve": "6"', '"learner_reserve": 2.9999999999999999'
            )
            p_short = Path(td) / "short_reserve.json"
            p_short.write_text(raw_short, encoding="utf-8")
            r_short = _run_daoli("check", str(p_short), "--json")
            self.assertEqual(r_short.returncode, 3, r_short.stderr + r_short.stdout)
            d_short = json.loads(r_short.stdout)
            self.assertEqual(d_short["overall_structural_status"], "OBSTRUCTED")

    def test_validation_rejects_bad_types_bounds_and_missing_falsifiers(self) -> None:
        base = get_colearning_preset("guarded_colearning_studio")

        bad_bool = copy.deepcopy(base)
        bad_bool["scaffolding"]["scaffold_revocable"] = "true"
        with self.assertRaises(ValueError):
            evaluate_colearning_spec(bad_bool)

        bad_neg = copy.deepcopy(base)
        bad_neg["scaffolding"]["learner_reserve"] = "-1/2"
        with self.assertRaises(ValueError):
            evaluate_colearning_spec(bad_neg)

        bad_ratio = copy.deepcopy(base)
        bad_ratio["epistemic_diversity"]["external_peer_diversity_ratio"] = "3/2"
        with self.assertRaises(ValueError):
            evaluate_colearning_spec(bad_ratio)

        bad_fals = copy.deepcopy(base)
        bad_fals["rule2_falsifiers"] = ["only one falsifier"]
        with self.assertRaises(ValueError):
            evaluate_colearning_spec(bad_fals)

        bad_stakes = copy.deepcopy(base)
        bad_stakes["normative_stakes"]["stakeholders_bearing_irreversible_loss"] = []
        with self.assertRaises(ValueError):
            evaluate_colearning_spec(bad_stakes)

    def test_verify_lean_anchors_resolve_zero_axioms_and_fail_closed(self) -> None:
        rep = evaluate_colearning_spec(get_colearning_preset("guarded_colearning_studio"))
        anchors = collect_colearning_lean_anchors(rep)
        detailed = verify_lean_anchors_detailed(anchors, repo_root=REPO_ROOT)
        self.assertEqual(detailed["missing"], [])
        self.assertEqual(len(detailed["verified"]), 11)
        for name, info in detailed["details"].items():
            self.assertEqual(info["axioms"], [], f"Expected 0 axioms for {name}")
            self.assertTrue(info["signature"], f"Expected non-empty Lean signature for {name}")
            self.assertTrue(info["source_rel"].endswith("HumanAICoLearning/Core.lean"))

        # Fabricated anchor in a co-learning JSON spec fails closed with exit code 1
        bad_spec = get_colearning_preset("guarded_colearning_studio")
        bad_spec["lean_anchors"] = ["HumanAICoLearning.Core.fabricated_nonexistent_theorem"]
        with tempfile.TemporaryDirectory(prefix="daoli_colearn_bad_anchor_") as td:
            p_bad = Path(td) / "bad_anchor.json"
            p_bad.write_text(json.dumps(bad_spec), encoding="utf-8")
            r_bad = _run_daoli("colearning", "check", str(p_bad), "--verify-lean", "--json")
            self.assertEqual(r_bad.returncode, 1, r_bad.stderr + r_bad.stdout)
            out = json.loads(r_bad.stdout)
            self.assertEqual(
                out["lean_anchor_verification"]["missing"],
                ["HumanAICoLearning.Core.fabricated_nonexistent_theorem"],
            )

    def test_daoli_colearning_cli_and_zero_guide_drift(self) -> None:
        r_list = _run_daoli("colearning", "list", "--json")
        self.assertEqual(r_list.returncode, 0, r_list.stderr + r_list.stdout)
        list_out = json.loads(r_list.stdout)
        self.assertEqual(len(list_out["colearning_presets"]), 5)

        r_diag = _run_daoli("colearning", "diagnose", "all", "--verify-lean", "--json")
        self.assertEqual(r_diag.returncode, 0, r_diag.stderr + r_diag.stdout)
        diag_out = json.loads(r_diag.stdout)
        self.assertEqual(len(diag_out["colearning_presets"]), 5)
        for item in diag_out["colearning_presets"]:
            self.assertEqual(item["lean_anchor_verification"]["missing"], [])
            self.assertEqual(item["overall_certification"], NEVER_CERTIFIED_BY_STATIC_SPEC)

        # dump-preset -> edit -> check --guide --verify-lean exits 3 for OBSTRUCTED and tailors Chinese guide
        r_dump = _run_daoli("colearning", "dump-preset", "passive_ai_tutor_atrophy")
        self.assertEqual(r_dump.returncode, 0, r_dump.stderr + r_dump.stdout)
        with tempfile.TemporaryDirectory(prefix="daoli_colearn_guide_") as td:
            custom_path = Path(td) / "custom_classroom.json"
            custom_data = json.loads(r_dump.stdout)
            custom_data["case_id"] = "custom_university_seminar"
            custom_path.write_text(json.dumps(custom_data, ensure_ascii=False), encoding="utf-8")

            r_tailored = _run_daoli("colearning", "check", str(custom_path), "--guide", "--verify-lean")
            self.assertEqual(r_tailored.returncode, 3, r_tailored.stderr + r_tailored.stdout)
            self.assertIn("custom_university_seminar", r_tailored.stdout)
            self.assertIn("优先纠偏动作", r_tailored.stdout)
            self.assertIn("11/11", r_tailored.stdout)

        # Byte-for-byte zero-drift check on HUMAN-AI-COLEARNING-SA.zh.md
        r_guide = _run_daoli("colearning", "guide", "--verify-lean")
        self.assertEqual(r_guide.returncode, 0, r_guide.stderr + r_guide.stdout)
        disk_text = GENERATED_GUIDE_PATH.read_text(encoding="utf-8")
        self.assertEqual(r_guide.stdout, disk_text)


if __name__ == "__main__":
    unittest.main()
