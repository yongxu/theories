#!/usr/bin/env python3
"""AI-written (28 November 2026) -O-safe unit tests for `tools/research/daoli_rosetta.py` & `wisdom_ir.py` delegation."""
from __future__ import annotations

import copy
import json
import unittest

from tools.research import daoli_rosetta as dr
from tools.research import wisdom_ir as wir


class DaoliRosettaTests(unittest.TestCase):
    def test_live_rosetta_data_verifies_strictly_against_passed_receipts(self):
        data = json.loads(dr.DATA_PATH.read_text(encoding="utf-8"))
        self.assertEqual(dr.verify_data(data, dr.ROOT), [])
        self.assertEqual(len(data["invariants"]), 12)

    def test_rejects_bogus_and_suffix_only_lean_anchors_and_record_ids(self):
        data = json.loads(dr.DATA_PATH.read_text(encoding="utf-8"))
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
        if wir.IR_PATH.is_file():
            ir = json.loads(wir.IR_PATH.read_text(encoding="utf-8"))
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
            self.assertEqual(dr.OUT_EN.read_text(encoding="utf-8"), en_text)
            self.assertEqual(dr.OUT_ZH.read_text(encoding="utf-8"), zh_text)
        else:
            data = json.loads(dr.DATA_PATH.read_text(encoding="utf-8"))
            en_text = dr.render_en(data)
            zh_text = dr.render_zh(data)
            self.assertEqual(dr.OUT_EN.read_text(encoding="utf-8"), en_text)
            self.assertEqual(dr.OUT_ZH.read_text(encoding="utf-8"), zh_text)


if __name__ == "__main__":
    unittest.main()
