#!/usr/bin/env python3
"""Unit tests for empirical/mirror/git-decision-audit-v1.

Covers AST hygiene (pure stdlib imports, zero bare ``assert`` statements, zero
float literals or ``float(...)`` conversions, line width <= 100 chars),
deterministic verbatim replay of the committed report, and 0-byte human-ledger
guards. Safe under ``python3 -B -O``.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest


SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parents[2]
RUNNER_PATH = Path(SUITE_DIR, "run_git_decision_audit_v1.py")
REPORT_PATH = Path(SUITE_DIR, "results", "git_decision_audit_report.json")
RESULTS_MD_PATH = Path(SUITE_DIR, "RESULTS.md")
TEST_PATH = Path(__file__).resolve()

if str(SUITE_DIR) not in sys.path:
    sys.path.insert(0, str(SUITE_DIR))

import run_git_decision_audit_v1 as runner  # noqa: E402


STDLIB_NAMES = frozenset(getattr(sys, "stdlib_module_names", ()))
LOCAL_MODULE_NAMES = frozenset({"run_git_decision_audit_v1"})
MAX_LINE_WIDTH = 100


class TestAstHygiene(unittest.TestCase):
    """Static hygiene checks on Python sources and RESULTS.md in this suite."""

    def _python_files(self) -> tuple[Path, ...]:
        return (RUNNER_PATH, TEST_PATH)

    def test_zero_bare_asserts(self) -> None:
        for path in self._python_files():
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"bare assert found in {path.name}:{getattr(node, 'lineno', '?')}",
                )

    def test_zero_floats_or_float_calls(self) -> None:
        forbidden_types = frozenset({"float", "complex"})
        for path in self._python_files():
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant):
                    val_type = type(node.value).__name__
                    self.assertNotIn(
                        val_type,
                        forbidden_types,
                        f"{val_type} literal found in {path.name}:{getattr(node, 'lineno', '?')}",
                    )
                if isinstance(node, ast.Name):
                    self.assertNotIn(
                        node.id,
                        forbidden_types,
                        f"reference to {node.id} in {path.name}:{getattr(node, 'lineno', '?')}",
                    )

    def test_pure_stdlib_imports(self) -> None:
        allowed = STDLIB_NAMES | LOCAL_MODULE_NAMES
        for path in self._python_files():
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".", 1)[0]
                        self.assertIn(top, allowed, f"non-stdlib import {top} in {path.name}")
                elif isinstance(node, ast.ImportFrom):
                    if node.level == 0 and node.module is not None:
                        top = node.module.split(".", 1)[0]
                        self.assertIn(top, allowed, f"non-stdlib import {top} in {path.name}")

    def test_line_width_limit(self) -> None:
        for path in (RUNNER_PATH, TEST_PATH, RESULTS_MD_PATH):
            self.assertTrue(path.is_file(), f"missing file: {path}")
            for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
                self.assertLessEqual(
                    len(line),
                    MAX_LINE_WIDTH,
                    f"{path.name}:{lineno} exceeds {MAX_LINE_WIDTH} chars ({len(line)})",
                )


class TestReplayAndGuards(unittest.TestCase):
    """Live deterministic replay and read-only human-ledger verification."""

    def test_human_ledgers_remain_zero_bytes(self) -> None:
        records = runner.check_human_ledgers(REPO_ROOT)
        self.assertEqual(len(records), 2)
        for rec in records:
            self.assertEqual(rec["byte_size"], 0)
            self.assertEqual(rec["line_count"], 0)
            self.assertEqual(rec["status"], "PENDING_HUMAN_RUNS")

    def test_committed_report_matches_live_replay_verbatim(self) -> None:
        self.assertTrue(REPORT_PATH.is_file(), f"missing committed report: {REPORT_PATH}")
        committed_text = REPORT_PATH.read_text(encoding="utf-8")
        committed = runner.loads_strict_no_float(committed_text)
        live = runner.run_suite(verify=True, report_path=REPORT_PATH)
        self.assertEqual(live, committed)
        self.assertEqual(live["schema"], runner.SCHEMA)
        self.assertEqual(live["pinned_head_sha"], runner.PINNED_HEAD_SHA)
        self.assertEqual(live["window_days"], 14)
        self.assertEqual(len(live["audits"]), 2)

    def test_pinned_audit_numbers_and_batch1_status(self) -> None:
        report = runner.loads_strict_no_float(REPORT_PATH.read_text(encoding="utf-8"))
        by_range = {entry["range"]: entry for entry in report["audits"]}

        audit40 = by_range["019b933b95~40..019b933b95"]
        self.assertEqual(audit40["denominator_n"], 3)
        self.assertEqual(audit40["verdict"], "WEI")
        self.assertEqual(audit40["walls"], ["YAN"])
        self.assertEqual(audit40["wall_bits"], 1)
        self.assertEqual(audit40["bounds"]["receipt_coverage_bounds"], ["1/1", "1/1"])
        self.assertEqual(audit40["bounds"]["retraction_rate_bounds"], ["0/1", "1/1"])
        self.assertEqual(audit40["bounds"]["has_receipt_signal_count"], 3)
        self.assertEqual(audit40["bounds"]["missing_signal_count"], 0)
        self.assertEqual(audit40["bounds"]["retracted_count"], 0)
        self.assertEqual(audit40["bounds"]["unretracted_within_window_count"], 0)
        self.assertEqual(audit40["bounds"]["window_open_count"], 3)

        audit20 = by_range["019b933b95~20..019b933b95"]
        self.assertEqual(audit20["denominator_n"], 1)
        self.assertEqual(audit20["verdict"], "WEI")
        self.assertEqual(audit20["walls"], ["YAN"])
        self.assertEqual(audit20["wall_bits"], 1)
        self.assertEqual(audit20["bounds"]["receipt_coverage_bounds"], ["1/1", "1/1"])
        self.assertEqual(audit20["bounds"]["retraction_rate_bounds"], ["0/1", "1/1"])
        self.assertEqual(audit20["bounds"]["has_receipt_signal_count"], 1)
        self.assertEqual(audit20["bounds"]["missing_signal_count"], 0)
        self.assertEqual(audit20["bounds"]["retracted_count"], 0)
        self.assertEqual(audit20["bounds"]["unretracted_within_window_count"], 0)
        self.assertEqual(audit20["bounds"]["window_open_count"], 1)

        b1 = report["batch1_verify"]
        self.assertEqual(b1["exit_code"], 0)
        self.assertEqual(b1["verify"], True)
        self.assertEqual(b1["count"], 5)
        self.assertEqual(b1["ledger_bytes"], 0)
        self.assertEqual(b1["ledger_lines"], 0)
        for row in b1["results"]:
            self.assertEqual(row["human_timing_status"], "PENDING_REAL_HUMAN_TIMING")


if __name__ == "__main__":
    unittest.main()
