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
        self.assertEqual(metrics["role_counts"], {"map": 133, "projection": 54, "construction": 43, "orientation": 3})
        self.assertEqual(data.get("schema_version"), "2.4.0")
        self.assertEqual(metrics["reduplicatives_count"], 10)
        self.assertEqual(metrics["structural_compounds_count"], 22)
        self.assertEqual(metrics["legacy_bridge_count"], 7)
        self.assertEqual(metrics["sa_rows"], 6)
        self.assertEqual(metrics["l2_bindings"], 20)
        self.assertEqual(metrics["l2_core_thms"], 12)
        self.assertEqual(metrics["l2_periph_thms"], 8)
        self.assertEqual(metrics["wisdom_total"], 198)
        self.assertEqual(metrics["wisdom_new"], 186)
        self.assertEqual(metrics["wisdom_core_direct"], 2)
        self.assertEqual(metrics["wisdom_homograph_split"], 10)
        self.assertEqual(metrics["wisdom_mech"], 169)
        self.assertEqual(metrics["wisdom_eth"], 23)
        self.assertEqual(metrics["wisdom_dual"], 6)
        self.assertEqual(metrics["wisdom_firewall_theorems"], 27)
        self.assertEqual(metrics["native_core_thms"], 41)
        self.assertEqual(metrics["native_periph_thms"], 10)
        self.assertEqual(metrics["native_synth_thms"], 10)
        self.assertEqual(metrics["native_total_thms"], 61)
        self.assertEqual(metrics["native_join_count"], 7)
        self.assertEqual(metrics["native_unexpanders"], 52)
        self.assertGreaterEqual(metrics["native_rfl_checks"], 6)
        self.assertEqual(metrics["native_rosetta_slots"], 14)

    def test_rendered_atlas_treatise_and_sa_context_match_generator_on_disk(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        errors, metrics, computed = dgd.verify_data(data, dgd.ROOT)
        self.assertEqual(errors, [])
        self.assertTrue(dgd.OUT_ATLAS.is_file(), "DAOLI-GLYPH-ATLAS.zh.md missing")
        self.assertTrue(dgd.OUT_TREATISE.is_file(), "DAOLI-JING-TRILAYER.zh.md missing")
        self.assertTrue(dgd.OUT_SA_CONTEXT.is_file(), "DAOLI-SA-CONTEXT.zh.md missing")
        self.assertTrue(dgd.OUT_WISDOM_LEXICON.is_file(), "DAOLI-WISDOM-LEXICON.zh.md missing")
        self.assertTrue(dgd.OUT_NATIVE_KERNEL.is_file(), "DAOLI-NATIVE-KERNEL.zh.md missing")
        self.assertEqual(dgd.OUT_ATLAS.read_text(encoding="utf-8"), dgd.render_atlas(data, metrics, computed))
        self.assertEqual(dgd.OUT_TREATISE.read_text(encoding="utf-8"), dgd.render_treatise(data, metrics, computed))
        self.assertEqual(dgd.OUT_SA_CONTEXT.read_text(encoding="utf-8"), dgd.render_sa_context(data, metrics, computed))
        self.assertEqual(
            dgd.OUT_WISDOM_LEXICON.read_text(encoding="utf-8"),
            dgd.render_wisdom_lexicon(data, metrics, computed),
        )
        self.assertEqual(
            dgd.OUT_NATIVE_KERNEL.read_text(encoding="utf-8"),
            dgd.render_native_kernel(data, metrics, computed),
        )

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

        # 4. Anti-homograph violation (shallow map glyph using construction glyph '解')
        anti = copy.deepcopy(data)
        for d in anti["derived"]:
            if d["char"] == "环":
                d["def_expr"] = "从一态由解而更至自态"
        errs_ah, _, _ = dgd.verify_data(anti, dgd.ROOT, decl_map)
        self.assertTrue(any("Anti-homograph violation" in e for e in errs_ah), errs_ah)

        # 5. Compound Firewall-2 violation (orientation compound with non-empty anchors or missing ∅_dyn)
        cmp_fw2 = copy.deepcopy(data)
        cmp_fw2["compounds"]["reduplicatives"][-1]["anchors"] = ["«际»"]
        cmp_fw2["compounds"]["reduplicatives"][-1]["module"] = "becoming/Becoming/Grammar.lean"
        errs_cf, _, _ = dgd.verify_data(cmp_fw2, dgd.ROOT, decl_map)
        self.assertTrue(any("Firewall-2 violation on reduplicative" in e for e in errs_cf), errs_cf)

        # 6. Legacy Grammar.lean bridge check
        bad_br = copy.deepcopy(data)
        bad_br["legacy_grammar_bridge"][0]["legacy_symbol"] = "«不存在的词»"
        errs_br, _, _ = dgd.verify_data(bad_br, dgd.ROOT, decl_map)
        self.assertTrue(any("Legacy bridge missing" in e for e in errs_br), errs_br)

        # 7. Check 13 tamper rejections (role mismatch, Stratum-3 leak, invalid CLI hook)
        bad_sa_role = copy.deepcopy(data)
        bad_sa_role["situational_awareness_matrix"][0]["map_glyphs"].append("混")
        errs_sa_role, _, _ = dgd.verify_data(bad_sa_role, dgd.ROOT, decl_map)
        self.assertTrue(any("SA1: glyph '混' in map_glyphs" in e for e in errs_sa_role), errs_sa_role)

        bad_sa_fw2 = copy.deepcopy(data)
        bad_sa_fw2["situational_awareness_matrix"][0]["construction_glyphs"].append("生")
        errs_sa_fw2, _, _ = dgd.verify_data(bad_sa_fw2, dgd.ROOT, decl_map)
        self.assertTrue(any("Firewall-2 violation" in e for e in errs_sa_fw2), errs_sa_fw2)

        bad_sa_cli = copy.deepcopy(data)
        bad_sa_cli["situational_awareness_matrix"][0]["daoli_cli_hook"] = "python3 tools/daoli.py fake_cmd"
        errs_sa_cli, _, _ = dgd.verify_data(bad_sa_cli, dgd.ROOT, decl_map)
        self.assertTrue(any("unknown tools/daoli.py subcommand" in e for e in errs_sa_cli), errs_sa_cli)

        # 8. Check 14 tamper rejections (dropped binding, flipped expected_axioms on Core theorem)
        bad_l2_drop = copy.deepcopy(data)
        bad_l2_drop["l2_lean_bindings"] = bad_l2_drop["l2_lean_bindings"][:-1]
        errs_l2_drop, _, _ = dgd.verify_data(bad_l2_drop, dgd.ROOT, decl_map)
        self.assertTrue(any("l2_lean_bindings != DaoliL2.lean" in e for e in errs_l2_drop), errs_l2_drop)

        bad_l2_ax = copy.deepcopy(data)
        bad_l2_ax["l2_lean_bindings"][0]["expected_axioms"] = "standard"
        errs_l2_ax, _, _ = dgd.verify_data(bad_l2_ax, dgd.ROOT, decl_map)
        self.assertTrue(any("must expect expected_axioms='zero'" in e for e in errs_l2_ax), errs_l2_ax)

        # 9. Check 15 tamper rejections (MECH inheriting 生 via 计, ETH non-empty anchors, invalid coords, OOV)
        bad_w_mech = copy.deepcopy(data)
        bad_w_mech["classical_wisdom_map"][0]["def_expr"] = "依计而守之律"
        errs_w_mech, _, _ = dgd.verify_data(bad_w_mech, dgd.ROOT, decl_map)
        self.assertTrue(any("Firewall-2 violation: MECH" in e for e in errs_w_mech), errs_w_mech)

        bad_w_eth = copy.deepcopy(data)
        eth_entry = next(e for e in bad_w_eth["classical_wisdom_map"] if e["aspect_mode"] == "ETH")
        eth_entry["lean_anchors"] = ["becoming/Becoming/Kernel/Modal.lean:closed_iff_process_invariant"]
        errs_w_eth, _, _ = dgd.verify_data(bad_w_eth, dgd.ROOT, decl_map)
        self.assertTrue(any("must have empty lean_anchors" in e for e in errs_w_eth), errs_w_eth)

        bad_w_coord = copy.deepcopy(data)
        bad_w_coord["classical_wisdom_map"][0]["pillar_id"] = "P99"
        bad_w_coord["classical_wisdom_map"][0]["rosetta_slot"] = "K99"
        errs_w_coord, _, _ = dgd.verify_data(bad_w_coord, dgd.ROOT, decl_map)
        self.assertTrue(any("invalid pillar_id" in e for e in errs_w_coord), errs_w_coord)
        self.assertTrue(any("invalid rosetta_slot" in e for e in errs_w_coord), errs_w_coord)

        bad_w_oov = copy.deepcopy(data)
        bad_w_oov["classical_wisdom_map"][0]["def_expr"] = "有锆之律"
        errs_w_oov, _, _ = dgd.verify_data(bad_w_oov, dgd.ROOT, decl_map)
        self.assertTrue(any("OOV chars ['锆']" in e for e in errs_w_oov), errs_w_oov)

        # 10. Check 16 tamper rejection (dropped theorem in wisdom_firewall_theorems)
        bad_wfb = copy.deepcopy(data)
        bad_wfb["wisdom_firewall_theorems"] = bad_wfb["wisdom_firewall_theorems"][:-1]
        errs_wfb, _, _ = dgd.verify_data(bad_wfb, dgd.ROOT, decl_map)
        self.assertTrue(any("wisdom_firewall_theorems != WisdomFirewallBifurcation.lean decls" in e for e in errs_wfb), errs_wfb)

        # 11. Check 17 & 18 tamper rejections (Stratum-3 glyph leak, OOV char, ASCII mirror mismatch, core axiom flip)
        bad_nat_s3 = copy.deepcopy(data)
        bad_nat_s3["native_kernel_bindings"][0]["theorem"] = "生闭之及"
        errs_ns3, _, _ = dgd.verify_data(bad_nat_s3, dgd.ROOT, decl_map)
        self.assertTrue(any("Native Firewall-2 lexical violation" in e for e in errs_ns3), errs_ns3)

        bad_nat_oov = copy.deepcopy(data)
        bad_nat_oov["native_kernel_bindings"][0]["theorem"] = "锆闭之及"
        errs_noov, _, _ = dgd.verify_data(bad_nat_oov, dgd.ROOT, decl_map)
        self.assertTrue(any("Native 0-OOV violation" in e for e in errs_noov), errs_noov)

        bad_nat_mir = copy.deepcopy(data)
        bad_nat_mir["native_kernel_bindings"][0]["ascii_mirror"] = "wrong_mirror_name"
        errs_nmir, _, _ = dgd.verify_data(bad_nat_mir, dgd.ROOT, decl_map)
        self.assertTrue(any("ascii_mirror mismatch" in e for e in errs_nmir), errs_nmir)

        bad_nat_ax = copy.deepcopy(data)
        bad_nat_ax["native_kernel_bindings"][0]["expected_axioms"] = "standard"
        errs_nax, _, _ = dgd.verify_data(bad_nat_ax, dgd.ROOT, decl_map)
        self.assertTrue(any("must expect expected_axioms='zero'" in e for e in errs_nax), errs_nax)

        # 12. Check 19 tamper rejection (missing Rosetta slot K8)
        bad_nat_slot = copy.deepcopy(data)
        for b in bad_nat_slot["native_kernel_bindings"]:
            if b["rosetta_slot"] == "K8":
                b["rosetta_slot"] = "K7"
        errs_nslot, _, _ = dgd.verify_data(bad_nat_slot, dgd.ROOT, decl_map)
        self.assertTrue(any("Native Rosetta full-spine gap (Check 19)" in e and "K8" in e for e in errs_nslot), errs_nslot)


if __name__ == "__main__":
    unittest.main()
