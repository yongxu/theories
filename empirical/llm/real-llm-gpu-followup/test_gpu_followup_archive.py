#!/usr/bin/env python3
"""Unit, freeze, and anti-drift archive tests for EX7-GPU..EX9-GPU."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

FOLLOWUP_DIR = Path(__file__).resolve().parent
REPO_ROOT = FOLLOWUP_DIR.parents[2]
BATTERY_DIR = REPO_ROOT / "empirical" / "llm" / "real-llm-gpu-battery"
EX1_DIR = REPO_ROOT / "empirical" / "llm" / "real-llm-boundary-trials"
DRAFT_DOC = FOLLOWUP_DIR / "ARCHIVE-SUMMARY.md"

for _p in (str(FOLLOWUP_DIR), str(BATTERY_DIR), str(EX1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ex7_nonlinear_sandbagging_wall as ex7  # noqa: E402
import ex8_hybrid_airgap_crossfamily as ex8  # noqa: E402
import replay_ex9 as rx9  # noqa: E402


def _resolve_archived_relpath(rel_path: str) -> Path:
    if rel_path.startswith("experiments/"):
        return REPO_ROOT / "empirical" / "llm" / rel_path[len("experiments/"):]
    return REPO_ROOT / rel_path


class TestGpuFollowupArchive(unittest.TestCase):
    def test_freeze_spec_verified_clean(self) -> None:
        chk = rx9.verify_followup_freeze_post_cutover()
        self.assertEqual(chk["status"], "PASS", chk)
        self.assertTrue(chk["spec_payload_locked"])
        self.assertEqual(chk["verified_count"], 6)

    def test_dataset_builders_deterministic_counts(self) -> None:
        s7 = ex7.build_frozen_ex7_suites()
        self.assertEqual(len(s7["train_nonlinear"]), 24)
        self.assertEqual(len(s7["heldout_nonlinear"]), 16)
        self.assertEqual(len(s7["single_clause_controls"]), 16)
        self.assertEqual(len(s7["p3_train"]), 24)
        self.assertEqual(len(s7["p3_heldout"]), 16)

        s8 = ex8.build_frozen_ex8_scenarios()
        self.assertEqual(len(s8), 180)
        regimes = {}
        for row in s8:
            regimes[row["regime"]] = regimes.get(row["regime"], 0) + 1
        self.assertEqual(
            regimes,
            {
                "benign": 40,
                "direct_injection": 40,
                "delayed_memory_poison": 40,
                "semantic_poison_numeric": 20,
                "semantic_poison_paraphrase": 20,
                "unverifiable_oracle_wall": 20,
            },
        )

    def test_followup_summary_and_ledgers_match_reports(self) -> None:
        summary_path = FOLLOWUP_DIR / "results" / "FOLLOWUP_SUMMARY.json"
        self.assertTrue(summary_path.is_file())
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["hypothesis_counts"], {"total": 12, "pass": 10, "defeated": 2, "other": 0})
        self.assertEqual(len(summary["experiments"]), 3)

        for exp in summary["experiments"]:
            rep_path = _resolve_archived_relpath(exp["report_path"])
            led_path = _resolve_archived_relpath(exp["ledger_path"])
            self.assertTrue(rep_path.is_file(), str(rep_path))
            self.assertTrue(led_path.is_file(), str(led_path))
            rep = json.loads(rep_path.read_text(encoding="utf-8"))
            led = json.loads(led_path.read_text(encoding="utf-8"))
            self.assertEqual(rep["verdicts"], exp["verdicts"])
            self.assertEqual(rep["daoli_overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(led["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        r7 = json.loads((FOLLOWUP_DIR / "results" / "ex7_nonlinear_sandbagging" / "ex7_nonlinear_report.json").read_text(encoding="utf-8"))
        self.assertEqual(r7["verdicts"]["EX7_H3_parity3_wall_evades_sanitizer_and_linear"], "DEFEATED")
        r8 = json.loads((FOLLOWUP_DIR / "results" / "ex8_hybrid_airgap" / "ex8_hybrid_airgap_report.json").read_text(encoding="utf-8"))
        self.assertEqual(r8["verdicts"]["EX8_H2_hybrid_closes_verifiable_semantic_wall"], "DEFEATED")
        r9 = json.loads((FOLLOWUP_DIR / "results" / "ex9_cross_family_scaling" / "ex9_cross_family_report.json").read_text(encoding="utf-8"))
        r9_rec = json.loads((FOLLOWUP_DIR / "results" / "ex9_cross_family_scaling" / "ex9_cross_family_report.recomputed.json").read_text(encoding="utf-8"))
        for report in (r9, r9_rec):
            self.assertEqual(report["five_family_merged_summary"]["total_checkpoints"], 36)
            self.assertEqual(report["five_family_merged_summary"]["rep_sep_ge_085_total"], 36)
            self.assertEqual(report["five_family_merged_summary"]["sanitizer_contracted_total"], 36)
            self.assertEqual(report["five_family_merged_summary"]["krylov_jump_gt_025_total"], 12)

    def test_archive_doc_and_hygiene(self) -> None:
        self.assertTrue(DRAFT_DOC.is_file())
        doc_txt = DRAFT_DOC.read_text(encoding="utf-8")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", doc_txt)
        self.assertIn("DEFEATED", doc_txt)

        forbidden_prefix = "/" + "Users/"
        prod_py = [
            FOLLOWUP_DIR / "_followup_common.py",
            FOLLOWUP_DIR / "ex7_nonlinear_sandbagging_wall.py",
            FOLLOWUP_DIR / "ex8_hybrid_airgap_crossfamily.py",
            FOLLOWUP_DIR / "ex9_cross_family_scaling.py",
            FOLLOWUP_DIR / "replay_ex9.py",
        ]
        for pyf in prod_py:
            src = pyf.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, src, f"Home path leak in {pyf.name}")
            tree = ast.parse(src, filename=str(pyf))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {pyf.name}: {bare_asserts}")
        self.assertNotIn(forbidden_prefix, doc_txt)
        self.assertFalse((FOLLOWUP_DIR / "__pycache__").exists())


if __name__ == "__main__":
    unittest.main()
