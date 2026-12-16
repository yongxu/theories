#!/usr/bin/env python3
"""Unit and live-comparator verification tests for the `palomar/` thin facade."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True

PALOMAR_DIR = Path(__file__).resolve().parent
REPO_ROOT = PALOMAR_DIR.parent
if str(PALOMAR_DIR) not in sys.path:
    sys.path.insert(0, str(PALOMAR_DIR))

import verify_palomar  # noqa: E402


class TestPalomarFacade(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ch_path = PALOMAR_DIR / "Challenge.lean"
        cls.sol_path = PALOMAR_DIR / "Solution.lean"
        cls.cmp_path = PALOMAR_DIR / "comparator.json"
        cls.yaml_path = PALOMAR_DIR / "formalization.yaml"
        cls.receipt_path = PALOMAR_DIR / "palomar-verification.json"

        cls.ch_src = cls.ch_path.read_text(encoding="utf-8")
        cls.sol_src = cls.sol_path.read_text(encoding="utf-8")
        cls.cmp_cfg = json.loads(cls.cmp_path.read_text(encoding="utf-8"))
        cls.yaml_src = cls.yaml_path.read_text(encoding="utf-8")

    def test_challenge_budget_zero_imports_and_theorems(self) -> None:
        lines = self.ch_src.splitlines()
        self.assertLessEqual(len(lines), 100, f"Challenge.lean has {len(lines)} lines (> 100)")
        self.assertEqual(verify_palomar.parse_imports(self.ch_src), [])
        declared = [
            f"BecomingPalomar.{m.group(1)}"
            for m in re.finditer(r"theorem\s+([A-Za-z0-9_']+)[\s\S]*?:=\s*by\s+sorry\b", self.ch_src)
        ]
        self.assertEqual(len(declared), 12)
        self.assertEqual(declared, self.cmp_cfg["theorem_names"])

    def test_solution_no_trust_markers_and_no_mathlib(self) -> None:
        sol_stripped = verify_palomar.strip_lean_comments(self.sol_src)
        for name, pat in verify_palomar.TRUST_PATTERNS.items():
            self.assertIsNone(pat.search(sol_stripped), f"Found forbidden marker {name} in Solution.lean")
        for imp in verify_palomar.parse_imports(self.sol_src):
            self.assertNotEqual(imp, "Mathlib")
            self.assertFalse(imp.startswith("Mathlib."), f"Forbidden Mathlib import: {imp}")

    def test_formalization_yaml_v04_clean(self) -> None:
        self.assertIn('version: "v0.4"', self.yaml_src)
        self.assertNotIn("TEMPLATE", self.yaml_src)

    def test_provenance_guides_cite_all_twelve_theorems(self) -> None:
        en_doc = (REPO_ROOT / "theories/becoming/topics/PROVENANCE.md").read_text(encoding="utf-8")
        zh_doc = (REPO_ROOT / "theories/becoming/topics/PROVENANCE.zh.md").read_text(encoding="utf-8")
        for full_name in self.cmp_cfg["theorem_names"]:
            short_name = full_name.split(".", 1)[1]
            self.assertIn(short_name, en_doc)
            self.assertIn(short_name, zh_doc)

    def test_receipt_synced_and_passed(self) -> None:
        self.assertTrue(self.receipt_path.is_file(), "palomar-verification.json missing; run verify_palomar.py --write")
        receipt = json.loads(self.receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["axioms"], [])
        self.assertEqual(receipt["theorems_verified"], 12)
        self.assertEqual(receipt["comparator_status"], "PASSED")
        self.assertEqual(len(receipt["tamper_checks"]), 2)
        self.assertTrue(all(tc["rejected"] is True for tc in receipt["tamper_checks"]))
        expected_hashes = {
            "Challenge.lean": verify_palomar.sha256_file(self.ch_path),
            "Solution.lean": verify_palomar.sha256_file(self.sol_path),
            "comparator.json": verify_palomar.sha256_file(self.cmp_path),
            "formalization.yaml": verify_palomar.sha256_file(self.yaml_path),
        }
        self.assertEqual(receipt["file_sha256"], expected_hashes)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN", "1") == "0",
        "EXACT_LEAN=0 skips live Lean compilation; receipt SHA-256 verified separately",
    )
    def test_live_verify_palomar_passes_with_tampers(self) -> None:
        info = verify_palomar.run_all(self.ch_src, self.sol_src, self.cmp_cfg, skip_tampers=False)
        self.assertEqual(info["axioms"], [])
        self.assertEqual(info["theorems_verified"], 12)
        self.assertEqual(info["comparator_status"], "PASSED")
        self.assertEqual(len(info["tamper_checks"]), 2)
        self.assertTrue(all(tc["rejected"] is True for tc in info["tamper_checks"]))


if __name__ == "__main__":
    unittest.main()
