#!/usr/bin/env python3
"""AI-written (28 November 2026) -O-safe unit tests for `tools/research/daoli_rosetta.py` & `wisdom_ir.py` delegation."""
from __future__ import annotations

import copy
import json
import unittest
from unittest.mock import patch

from tools.research import daoli_rosetta as dr
from tools.research import wisdom_ir as wir


class DaoliRosettaTests(unittest.TestCase):
    def test_live_rosetta_data_verifies_strictly_against_passed_receipts(self):
        self.assertFalse((dr.ROOT / "theories/becoming/results/data/daoli-rosetta.json").exists())
        data = dr.load_store_rosetta()
        self.assertEqual(dr.verify_data(data, dr.ROOT), [])
        self.assertEqual(len(data["invariants"]), 12)

    def test_rejects_bogus_and_suffix_only_lean_anchors_and_record_ids(self):
        data = dr.load_store_rosetta()
        bad_lean = copy.deepcopy(data)
        bad_lean["invariants"][0]["lean_anchors"].append("Becoming.NonExistent.hallucinated_theorem")
        errs = dr.verify_data(bad_lean, dr.ROOT)
        self.assertTrue(any("hallucinated_theorem" in e for e in errs), errs)

        # Suffix-only anchor must be rejected (exact full-qualified receipt match required)
        suffix_only = copy.deepcopy(data)
        suffix_only["invariants"][0]["lean_anchors"].append("fed_from_beyond")
        errs_s = dr.verify_data(suffix_only, dr.ROOT)
        self.assertTrue(any("fed_from_beyond" in e for e in errs_s), errs_s)

        bad_rec = copy.deepcopy(data)
        bad_rec["invariants"][0]["record_ids"].append("definitely-not-a-record")
        errs2 = dr.verify_data(bad_rec, dr.ROOT)
        self.assertTrue(any("definitely-not-a-record" in e for e in errs2), errs2)

    def test_rendered_en_and_zh_pages_match_single_compiler_on_disk(self):
        self.assertTrue(dr.OUT_EN.is_file(), "DAOLI-ROSETTA.md missing")
        self.assertTrue(dr.OUT_ZH.is_file(), "DAOLI-ROSETTA.zh.md missing")
        self.assertFalse(wir.IR_PATH.exists(), "Legacy wisdom-ir.json should be retired")
        ir = wir.load_ir(dr.ROOT)
        outputs, errs = wir.render_all(ir, repo_root=dr.ROOT, strict_sha=True)
        self.assertEqual(errs, [], f"wisdom-ir verification failed: {errs}")
        en_text = outputs[dr.OUT_EN]
        zh_text = outputs[dr.OUT_ZH]
        self.assertIn("| Non-Canonical Crest |", en_text)
        self.assertIn("| 非规范文言简铭 |", zh_text)
        for atom in ir["atoms"]:
            crest = atom["crest"]["text"]
            self.assertIn(crest, zh_text)
            self.assertIn(crest, en_text)
        self.assertEqual(dr.OUT_EN.read_bytes(), en_text.encode("utf-8"))
        self.assertEqual(dr.OUT_ZH.read_bytes(), zh_text.encode("utf-8"))

    def test_cli_delegates_to_ir_compiler(self):
        for args, flag in (([], "--check"), (["--verify"], "--verify"), (["--render"], "--render")):
            with self.subTest(args=args), patch.object(wir, "main", return_value=7) as compile_ir:
                self.assertEqual(dr.main(args), 7)
                compile_ir.assert_called_once_with([flag])

    def test_store_fallback_without_ir(self):
        with patch.object(dr, "ROOT", dr.ROOT / "missing-ir"), patch.object(
                dr, "load_store_rosetta", return_value=dr.load_store_rosetta()) as load, patch.object(
                dr, "verify_data", return_value=[]) as verify:
            self.assertEqual(dr.main(["--verify"]), 0)
            load.assert_called_once_with(dr.ROOT)
            verify.assert_called_once()


if __name__ == "__main__":
    unittest.main()
