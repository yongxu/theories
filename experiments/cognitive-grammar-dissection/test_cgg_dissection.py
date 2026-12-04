#!/usr/bin/env python3
"""Unit and adversarial tamper tests for CGG2 Track A & B verification (`-B -O`-safe)."""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_cgg_dissection as vcd  # noqa: E402


class TestCGGDissection(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = vcd.find_repo_root(HERE)

    def _copy_fixture_dir(self, tmp: Path) -> Path:
        dest = tmp / "cgg2"
        dest.mkdir(parents=True, exist_ok=True)
        for name in ("SPEC-V1-SCHEMA.json", "glue_74_anatomy.json", "dissection_61_theorems.json"):
            shutil.copy2(HERE / name, dest / name)
        return dest

    def test_01_live_verification_passes(self) -> None:
        ok, receipt = vcd.verify_all(HERE, repo_root=self.repo_root, write_receipt=False)
        self.assertTrue(ok, msg=f"Verification errors: {receipt.get('errors')}")
        self.assertEqual(receipt["status"], "PASS")
        self.assertEqual(receipt["glue_verified"], "74/74")
        self.assertEqual(receipt["theorems_verified"], "61/61")
        self.assertEqual(receipt["firewall2_violations"], [])
        self.assertEqual(sum(receipt["metrics"]["glue_by_class"].values()), 74)
        self.assertEqual(sum(receipt["metrics"]["compression_breakdown"].values()), 61)

    def test_02_tamper_drop_one_glue_char_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = self._copy_fixture_dir(Path(td))
            gpath = d / "glue_74_anatomy.json"
            data = json.loads(gpath.read_text(encoding="utf-8"))
            data["items"] = data["items"][:-1]
            gpath.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            ok, receipt = vcd.verify_all(d, repo_root=self.repo_root, write_receipt=False)
            self.assertFalse(ok)
            self.assertTrue(any("74" in e for e in receipt["errors"]))

    def test_03_tamper_drop_one_theorem_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = self._copy_fixture_dir(Path(td))
            tpath = d / "dissection_61_theorems.json"
            data = json.loads(tpath.read_text(encoding="utf-8"))
            data["theorems"] = data["theorems"][:-1]
            tpath.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            ok, receipt = vcd.verify_all(d, repo_root=self.repo_root, write_receipt=False)
            self.assertFalse(ok)
            self.assertTrue(any("61" in e for e in receipt["errors"]))

    def test_04_tamper_invalid_combinator_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = self._copy_fixture_dir(Path(td))
            tpath = d / "dissection_61_theorems.json"
            data = json.loads(tpath.read_text(encoding="utf-8"))
            data["theorems"][0]["combinators_used"].append("C99_BOGUS")
            tpath.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            ok, receipt = vcd.verify_all(d, repo_root=self.repo_root, write_receipt=False)
            self.assertFalse(ok)
            self.assertTrue(any("C99_BOGUS" in e for e in receipt["errors"]))

    def test_05_tamper_firewall2_s5_contamination_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = self._copy_fixture_dir(Path(td))
            tpath = d / "dissection_61_theorems.json"
            data = json.loads(tpath.read_text(encoding="utf-8"))
            data["theorems"][0]["sorts_used"].append("S5_ORIENTATION")
            tpath.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            ok, receipt = vcd.verify_all(d, repo_root=self.repo_root, write_receipt=False)
            self.assertFalse(ok)
            self.assertIn(data["theorems"][0]["theorem"], receipt["firewall2_violations"])

    def test_06_tamper_wrong_glue_corpus_count_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = self._copy_fixture_dir(Path(td))
            gpath = d / "glue_74_anatomy.json"
            data = json.loads(gpath.read_text(encoding="utf-8"))
            data["items"][0]["corpus_counts"]["derived_def_expr_count"] += 999
            gpath.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            ok, receipt = vcd.verify_all(d, repo_root=self.repo_root, write_receipt=False)
            self.assertFalse(ok)
            self.assertTrue(any("corpus_counts" in e for e in receipt["errors"]))


if __name__ == "__main__":
    unittest.main()
