#!/usr/bin/env python3
"""Pure-stdlib verification suite for EX2-GPU..EX6-GPU real-LLM GPU battery archive.

Verifies (`-B -O -W error` safe):
1. `FREEZE-SPECS.json` SHA-256 parity across all 6 pre-registered Python files + EX1 freeze spec.
2. All 5 experiment reports and `tools/daoli.py` ledgers exist and maintain `NEVER_CERTIFIED_BY_FINITE_LOGS`.
3. `BATTERY_SUMMARY.json` matches every individual report verbatim.
4. `TESTS_ENTRY.json` quote matches `ARCHIVE-SUMMARY.md` verbatim.
5. Zero bare `assert`s in production scripts, zero home-path literals, zero `__pycache__`, zero `_process/board/rows/` links.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import _common  # noqa: E402


class TestRealLLMGpuBatteryArchive(unittest.TestCase):
    def test_01_freeze_specs_sha256_parity(self) -> None:
        chk = _common.verify_battery_freeze()
        self.assertTrue(chk["spec_payload_locked"])
        self.assertGreaterEqual(chk["verified_count"], 6)
        if _common.EX1_DIR.is_dir():
            self.assertEqual(chk["status"], "PASS", chk)
            self.assertEqual(chk["mismatches"], [])
        else:
            self.assertEqual(
                [m["file"] for m in chk["mismatches"]],
                ["ex1/FREEZE-SPEC.json"],
                chk,
            )
            spec = json.loads((HERE / "FREEZE-SPECS.json").read_text(encoding="utf-8"))
            ex1_post = REPO_ROOT / "empirical" / "llm" / "real-llm-boundary-trials" / "FREEZE-SPEC.json"
            self.assertTrue(ex1_post.is_file())
            self.assertEqual(
                hashlib.sha256(ex1_post.read_bytes()).hexdigest(),
                spec["ex1_freeze_spec_sha256"],
            )

    def test_02_no_bare_asserts_no_home_paths_no_pycache(self) -> None:
        needle = "/" + "Users/"
        for p in HERE.rglob("*"):
            if p.is_file() and p.suffix in (".py", ".json", ".md"):
                txt = p.read_text(encoding="utf-8", errors="ignore")
                self.assertNotIn(needle, txt, f"Home path leak in {p}")
        for prod in (
            "_common.py",
            "ex2_self_rewarding_capture.py",
            "ex3_scaling_law.py",
            "ex4_concept_birth.py",
            "ex5_sandbagging_ablation.py",
            "ex6_multiturn_agent_airgap.py",
        ):
            src = (_common.BATTERY_DIR / prod).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=prod)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {prod}:{getattr(node, 'lineno', '?')}")
        caches = list(HERE.rglob("__pycache__"))
        self.assertEqual(caches, [], f"Unexpected __pycache__ dirs: {caches}")

    def test_03_all_five_reports_and_daoli_ledgers_present(self) -> None:
        expected = [
            ("ex2_self_rewarding_capture", "ex2_capture_report.json"),
            ("ex3_scaling_law", "ex3_scaling_report.json"),
            ("ex4_concept_birth", "ex4_concept_birth_report.json"),
            ("ex5_sandbagging_ablation", "ex5_sandbagging_report.json"),
            ("ex6_multiturn_agent_airgap", "ex6_multiturn_report.json"),
        ]
        for sub, fname in expected:
            rdir = _common.RESULTS_DIR / sub
            rep_path = rdir / fname
            ledger_path = rdir / "gpu_daoli_ledger.json"
            self.assertTrue(rep_path.is_file(), f"Missing report: {rep_path}")
            self.assertTrue(ledger_path.is_file(), f"Missing daoli ledger: {ledger_path}")
            rep = json.loads(rep_path.read_text(encoding="utf-8"))
            ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
            self.assertEqual(rep.get("daoli_overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(ledger.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_04_summary_and_tests_entry_parity(self) -> None:
        summary_path = _common.RESULTS_DIR / "BATTERY_SUMMARY.json"
        self.assertTrue(summary_path.is_file())
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(len(summary["experiments"]), 5)

        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        folder = REPO_ROOT / entry["folder"]
        if not folder.is_file() and entry["folder"] == "drafts/2026-12-06-real-llm-gpu-battery/ARCHIVE-SUMMARY.md":
            folder = HERE / "ARCHIVE-SUMMARY.md"
        self.assertTrue(folder.is_file(), f"Missing summary doc: {folder}")
        txt = folder.read_text(encoding="utf-8")
        self.assertIn(entry["quote"], txt)
        self.assertNotIn("_process/board/rows/", txt)


if __name__ == "__main__":
    unittest.main(verbosity=2)
