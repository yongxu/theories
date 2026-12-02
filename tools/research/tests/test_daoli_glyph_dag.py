#!/usr/bin/env python3
"""-O-safe unit tests for `tools/research/daoli_glyph_dag.py` and `daoli-glyph-dag.json`."""
from __future__ import annotations

import copy
import json
import unittest

from tools.research import daoli_glyph_dag as dgd


class DaoliGlyphDagTests(unittest.TestCase):
    def test_live_full_picture_ssot_passes_all_checks(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        errors, metrics, _ = dgd.verify_data(data, dgd.ROOT)
        self.assertEqual(errors, [], f"verify_data failed: {errors}")
        self.assertEqual(metrics["roots"], 30)
        self.assertEqual(metrics["derived"], 203)
        self.assertEqual(metrics["total_formal"], 233)
        self.assertEqual(metrics["closed_vocab"], 307)
        self.assertEqual(metrics["thm_total"], 88)
        self.assertEqual(metrics["pillars_total"], 12)
        self.assertEqual(metrics["treatise_clauses"], 40)
        self.assertEqual(metrics["treatise_roots_used"], 30)
        self.assertEqual(metrics["treatise_stratum3"], 3)

    def test_rendered_atlas_and_treatise_match_generator_on_disk(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        errors, metrics, computed = dgd.verify_data(data, dgd.ROOT)
        self.assertEqual(errors, [])
        self.assertTrue(dgd.OUT_ATLAS.is_file(), "DAOLI-GLYPH-ATLAS.zh.md missing")
        self.assertTrue(dgd.OUT_TREATISE.is_file(), "DAOLI-JING-TRILAYER.zh.md missing")
        self.assertEqual(dgd.OUT_ATLAS.read_text(encoding="utf-8"), dgd.render_atlas(data, metrics, computed))
        self.assertEqual(dgd.OUT_TREATISE.read_text(encoding="utf-8"), dgd.render_treatise(data, metrics))

    def test_rejects_oov_cycle_missing_anchor_and_firewall2_violation(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Cycle rejection ('异' := '非同', make '同' or an intermediate '静' form a cycle)
        cyc = copy.deepcopy(data)
        for d in cyc["derived"]:
            if d["char"] == "闭":
                d["def_expr"] = "核之内"
        errs_cyc, _, _ = dgd.verify_data(cyc, dgd.ROOT, decl_map)
        self.assertTrue(any("Cycle detected" in e for e in errs_cyc), errs_cyc)

        # 2. Firewall-2 rejection (Stratum-3 root '生' given a dynamics anchor)
        fw2 = copy.deepcopy(data)
        for r in fw2["roots"]:
            if r["char"] == "生":
                r["module"] = "becoming/Becoming/Grammar.lean"
                r["anchors"] = ["«际»"]
        errs_fw2, _, _ = dgd.verify_data(fw2, dgd.ROOT, decl_map)
        self.assertTrue(any("Firewall-2 violation" in e for e in errs_fw2), errs_fw2)

        fw2_t = copy.deepcopy(data)
        s3_cl = next(cl for cl in fw2_t["treatise_40"] if cl["module"].startswith("Stratum-3"))
        s3_cl["anchors"] = ["ShouldFail"]
        errs_fw2_t, _, _ = dgd.verify_data(fw2_t, dgd.ROOT, decl_map)
        self.assertTrue(any("Firewall-2 violation" in e for e in errs_fw2_t), errs_fw2_t)

        # 3. Missing Lean declaration rejection
        bad_decl = copy.deepcopy(data)
        bad_decl["derived"][0]["anchors"] = ["NonExistentTheoremName999"]
        errs_bd, _, _ = dgd.verify_data(bad_decl, dgd.ROOT, decl_map)
        self.assertTrue(any("NonExistentTheoremName999" in e for e in errs_bd), errs_bd)


if __name__ == "__main__":
    unittest.main()
