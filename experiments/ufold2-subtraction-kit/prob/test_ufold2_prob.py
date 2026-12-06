#!/usr/bin/env python3
"""Unit tests for UFOLD2 Wave A1 (`ufold2-prob`) static verifier.

Pure Python 3 stdlib (`unittest`), `-O`-safe (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error`).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_ufold2_prob as vup  # noqa: E402


class TestUFOLD2ProbVerifier(unittest.TestCase):
    def test_verify_script_has_zero_bare_asserts_and_no_host_home_literal(self) -> None:
        src_path = HERE / "verify_ufold2_prob.py"
        src = src_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(src_path))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(assert_nodes, [], "verify_ufold2_prob.py must have zero bare assert statements")
        forbidden = "/" + "Users/"
        self.assertNotIn(forbidden, src)

    def test_full_verification_passes_and_reduces_all_overlaps_to_zero(self) -> None:
        repo_root = vup.repo_root_from_script()
        report = vup.verify_ufold2_prob(repo_root)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["audit_mode"], "EXACT_LEAN=0_static_stdlib")
        self.assertEqual(report["lean_build_status"], "pending_slot10_solo_j1_lean_build")

        ov = report["overlap_reduction"]
        self.assertEqual(ov["ObservationalChannels_vs_ProbabilityCore"]["after_non_abbrev_shared"], 0)
        self.assertEqual(ov["ConstructiveSynthesis_vs_ProbabilityCore"]["after_non_abbrev_shared"], 0)
        self.assertEqual(ov["ConstructiveSynthesis_vs_OperationalSpace"]["after_non_abbrev_shared"], 0)
        self.assertEqual(ov["ObservationalChannels_vs_ConstructiveSynthesis"]["after_non_abbrev_shared"], 0)
        self.assertEqual(ov["total_folded_non_abbrev_decls"], 18)

        dag = report["dag_verification"]
        self.assertEqual(dag["package_cycles"], [])
        self.assertEqual(dag["file_cycles"], [])
        self.assertTrue(dag["zero_axiom_reflective_capture_isolated"])

        dg = report["dual_gluing_disjointness"]
        self.assertEqual(dg["lakefile_src_dir"], "consequence-duality")
        self.assertFalse(dg["dual_gluing_dir_exists"])

    def test_detect_cycles_catches_synthetic_cycle(self) -> None:
        cyc_graph = {"A": {"B"}, "B": {"C"}, "C": {"A"}}
        cycles = vup.detect_cycles(cyc_graph)
        self.assertTrue(len(cycles) >= 1)
        dag_graph = {"A": {"B"}, "B": {"C"}, "C": set()}
        self.assertEqual(vup.detect_cycles(dag_graph), [])

    def test_host_home_literal_guard_rejects_leak(self) -> None:
        sample = "path: " + "/" + "Users/" + "someone/file.lean"
        with self.assertRaises(ValueError):
            vup.check_no_host_home_literal(sample, "synthetic")

    def test_cli_writes_clean_json_report(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_file = Path(tmpdir) / "prob_fold_report.json"
            rc = vup.main(["--output", str(out_file)])
            self.assertEqual(rc, 0)
            payload = out_file.read_text(encoding="utf-8")
            vup.check_no_host_home_literal(payload, "temp_report")
            parsed = json.loads(payload)
            self.assertEqual(parsed["status"], "passed")
            self.assertEqual(parsed["overlap_reduction"]["total_folded_non_abbrev_decls"], 18)

    def test_committed_report_matches_live_verification(self) -> None:
        repo_root = vup.repo_root_from_script()
        report_path = repo_root / vup.DEFAULT_REPORT_REL
        self.assertTrue(report_path.is_file(), f"Missing generated report: {vup.DEFAULT_REPORT_REL}")
        disk_payload = report_path.read_text(encoding="utf-8")
        vup.check_no_host_home_literal(disk_payload, vup.DEFAULT_REPORT_REL)
        disk_report = json.loads(disk_payload)
        live_report = vup.verify_ufold2_prob(repo_root)
        self.assertEqual(disk_report, live_report)


if __name__ == "__main__":
    unittest.main()
