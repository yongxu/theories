#!/usr/bin/env python3
"""Unit tests for analyze_spine_and_hypotheses.py and generated deliverables.

AI-written (27 November 2026, Synergy Front, branch feat/synergy-front-20261127).
Strictly `-B -O`-safe (no side-effecting logic in `assert`; uses `self.assert*`).
"""

from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import analyze_spine_and_hypotheses as analyzer  # noqa: E402


class TestFlagshipAnalyzer(unittest.TestCase):
    """Verify deterministic analysis, counts parity, spine completeness, and AST hygiene."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.spine_spec = json.loads((HERE / "FLAGSHIP-SPINE-SPEC.json").read_text(encoding="utf-8"))
        cls.hyp_clusters = json.loads((HERE / "hypothesis_clusters.json").read_text(encoding="utf-8"))

    def test_cli_check_passes_deterministically(self) -> None:
        rc = analyzer.main(["--check"])
        self.assertEqual(rc, 0)

    def test_recomputation_is_identical_byte_for_byte(self) -> None:
        s1, h1 = analyzer.build_data(analyzer.WORKTREE_ROOT)
        s2, h2 = analyzer.build_data(analyzer.WORKTREE_ROOT)
        self.assertEqual(analyzer._canonical_json(s1), analyzer._canonical_json(s2))
        self.assertEqual(analyzer._canonical_json(h1), analyzer._canonical_json(h2))
        self.assertEqual(
            analyzer._canonical_json(s1),
            (HERE / "FLAGSHIP-SPINE-SPEC.json").read_text(encoding="utf-8"),
        )
        self.assertEqual(
            analyzer._canonical_json(h1),
            (HERE / "hypothesis_clusters.json").read_text(encoding="utf-8"),
        )

    def test_import_graph_metrics_match_worktree(self) -> None:
        igm = self.spine_spec["import_graph_metrics"]
        self.assertEqual(igm["total_becoming_files"], 449)
        self.assertEqual(igm["total_becoming_lines"], 375049)
        self.assertEqual(igm["leaf_count"], 116)
        self.assertEqual(igm["closure_MasterSpine"], 235)
        self.assertEqual(igm["closure_AlignmentSpine"], 205)
        self.assertEqual(igm["closure_SeamLoop"], 249)
        self.assertEqual(igm["closure_union_Master_Align_Seam"], 249)
        self.assertEqual(igm["outside_spine_union_count"], 200)
        self.assertEqual(igm["bv_core_closure_count"], 452)
        self.assertEqual(igm["bv_total_theorems"], 22636)

    def test_flagship_spine_modules_exist_and_pending_tags_explicit(self) -> None:
        modules = self.spine_spec["flagship_spine"]["modules"]
        by_name = {m["module"]: m for m in modules}

        required_landed = [
            "Becoming.Frame",
            "Becoming.Grammar",
            "Becoming.GrammarLaws",
            "Becoming.Viability",
            "Becoming.World",
            "Becoming.RelSpan",
            "Becoming.Selection",
            "Becoming.ClosedCapture",
            "Becoming.UnifiedDrawdown",
            "Becoming.PacedStock",
            "Becoming.AdaptiveLoops",
            "Becoming.PremiseRecognition",
            "Becoming.PerformativeRecognition",
            "Becoming.EndogenousDetectionRace",
            "Becoming.OpenComposition",
            "Becoming.OpenEndedComposition",
            "Becoming.HandoffOptionEntry",
            "Becoming.OplaxHistory",
            "Becoming.DoubleKernel",
            "Becoming.SeamLoop",
            "Becoming.MasterSpine",
            "Becoming.Significance",
            "ObservationalFidelity",
            "SurvivalDistinguishability",
            "QuantitativeTransfer",
            "QuantumOperatorLayer",
            "UniversalKernel",
            "GenerativeViability",
        ]
        lean_dir = analyzer.WORKTREE_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
        for name in required_landed:
            self.assertIn(name, by_name)
            src = lean_dir / by_name[name]["source_path"]
            self.assertTrue(src.is_file(), f"Missing source file for {name}: {src}")

        # Unified 27-Nov merge train landed UK (#20) and GV (#21) alongside Tier 0a Frame
        self.assertEqual(by_name["Becoming.Frame"]["status"], "landed-on-main")
        self.assertEqual(by_name["UniversalKernel"]["status"], "landed-on-main")
        self.assertEqual(by_name["UniversalKernel"]["periphery_manifest_number"], 20)
        self.assertEqual(by_name["UniversalKernel"]["direct_theorems"], 35)

        self.assertEqual(by_name["GenerativeViability"]["status"], "landed-on-main")
        self.assertEqual(by_name["GenerativeViability"]["periphery_manifest_number"], 21)
        self.assertEqual(by_name["GenerativeViability"]["direct_theorems"], 182)

    def test_extended_ledger_accounts_for_all_remaining_modules(self) -> None:
        ext = self.spine_spec["extended_ledger"]
        summary = self.spine_spec["flagship_spine"]["summary"]
        self.assertEqual(summary["landed_core_modules"] + ext["remaining_becoming_count"], 449)
        self.assertEqual(summary["landed_periphery_modules"] + ext["remaining_periphery_count"], 21)
        self.assertEqual(sum(ext["group_counts"].values()), ext["remaining_becoming_count"])

    def test_leaf_and_k3_and_zero_of_five_exact_counts(self) -> None:
        audit = self.spine_spec["leaf_and_k3_audit"]
        self.assertEqual(audit["leaf_count"], 116)
        self.assertEqual(len(audit["leaves"]), 116)
        comp = audit["completion_audit"]
        self.assertEqual(comp["central_shared_law_covered"], 87)
        self.assertEqual(comp["central_shared_law_total"], 126)
        self.assertEqual(comp["zero_of_five_declared_count"], 39)
        self.assertEqual(comp["zero_of_five_parsed_count"], 39)
        self.assertEqual(len(comp["extension_k3_findings"]), 3)
        k3_decls = [x["declaration"] for x in comp["extension_k3_findings"]]
        self.assertTrue(any("UnifiedDrawdown.parametric_local_accounts_depletion" in d for d in k3_decls))
        self.assertTrue(any("EndogenousOrder.assorted_wide_scope_emerges" in d for d in k3_decls))
        self.assertTrue(any("EvolutionaryDrawdown.derived_surplus_drawdown_collapse" in d for d in k3_decls))

    def test_hypothesis_counts_match_joins_and_premises_json(self) -> None:
        rs = self.hyp_clusters["record_summary"]
        self.assertEqual(rs["total_record_json_files"], 618)
        self.assertEqual(rs["live_records"], 610)
        self.assertEqual(rs["live_hypotheses_count"], 1441)
        self.assertEqual(rs["distinct_live_wordings"], 1361)
        self.assertEqual(len(self.hyp_clusters["top_25_templates"]), 25)

        premises_raw = json.loads(
            (analyzer.WORKTREE_ROOT / "theories/becoming/results/atlas/entries/premises.json").read_text(encoding="utf-8")
        )
        self.assertEqual(self.hyp_clusters["premises_json_summary"]["total_entries"], len(premises_raw))
        self.assertEqual(self.hyp_clusters["premises_json_summary"]["total_entries"], 1786)

    def test_ast_hygiene_no_side_effects_in_assert_and_no_forbidden_imports(self) -> None:
        for py_file in (HERE / "analyze_spine_and_hypotheses.py", HERE / "test_flagship_analyzer.py"):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Found bare `assert` in {py_file}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], {"numpy", "torch", "scipy", "requests", "urllib"})
                if isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], {"numpy", "torch", "scipy", "requests", "urllib"})


if __name__ == "__main__":
    unittest.main()
