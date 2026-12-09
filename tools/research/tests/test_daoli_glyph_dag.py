#!/usr/bin/env python3
"""-O-safe unit tests for `tools/research/daoli_glyph_dag.py` and `daoli-glyph-dag.json`."""
from __future__ import annotations

import copy
import hashlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from tools.research import daoli_glyph_dag as dgd


class DaoliGlyphDagTests(unittest.TestCase):
    def test_check20_detects_operator_role_and_golden_slot_drift(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        grammar_dir = dgd.ROOT / "daoli"
        self.assertEqual(dgd.check_grammar_contract(data, grammar_dir), [])
        compound = next(row for row in data["compounds"]["structural_compounds"] if row["word"] == "界盲")
        compound["op_type"] = "composition"
        self.assertIn("narrowing compounds disagree with the glyph ledger", dgd.check_grammar_contract(data, grammar_dir))
        token = next(row for row in data["roots"] + data["derived"] if row["char"] == "核")
        token["role"] = "orientation"
        self.assertIn("operator 核 has an orientation glyph", dgd.check_grammar_contract(data, grammar_dir))
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory)
            schema = "prc_v3_adt_schema.json"
            (target / schema).write_bytes((grammar_dir / schema).read_bytes())
            filename = "zh_grammar_golden_v1.json"
            corpus = json.loads((grammar_dir / filename).read_text(encoding="utf-8"))
            for spelling in corpus["scopes"]["math"]["spellings"]:
                if spelling["text"] == "通":
                    spelling["index_roles"].reverse()
                if spelling["text"] == "Directed":
                    spelling["arg_roles"].reverse()
            (target / filename).write_text(json.dumps(corpus), encoding="utf-8")
            errors = dgd.check_grammar_contract(data, target)
            self.assertIn("invalid ordered roles for 通", errors)
            self.assertIn("invalid ordered roles for Directed", errors)

    def test_live_decl_map_ignores_comments_and_strings(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_base = root / dgd.LEAN_BASE.relative_to(dgd.ROOT)
            lean_base.mkdir(parents=True)
            (lean_base / "Sample.lean").write_text(
                'def live := 1 -- trailing comment\n'
                '-- def lineComment := 2\n'
                '/- outer\nlemma outerComment : True := True.intro\n'
                '/- nested\ndef innerComment := 3\n-/\n'
                'def stillComment := 4\n-/\n'
                'def literal := "text\ndef inString := 5\n"\n'
                'theorem afterComments : True := True.intro\n',
                encoding="utf-8",
            )
            self.assertEqual(dgd.build_live_lean_decl_map(root),
                             {"Sample.lean": {"live", "literal", "afterComments"}})

    def test_live_full_picture_ssot_passes_all_checks(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        errors, metrics, _ = dgd.verify_data(data, dgd.ROOT)
        self.assertEqual(errors, [], f"verify_data failed: {errors}")
        self.assertEqual(metrics["roots"], 30)
        self.assertEqual(metrics["derived"], 239)
        self.assertEqual(metrics["total_formal"], 269)
        self.assertEqual(metrics["structural_relators"], 15)
        self.assertEqual(metrics["structural_operator_registry_count"], 16)
        self.assertEqual(metrics["logic_combinators"], 27)
        self.assertEqual(metrics["order_polarity"], 4)
        self.assertEqual(metrics["finite_numerals"], 6)
        self.assertEqual(metrics["finite_numerals_extended"], 7)
        self.assertEqual(metrics["normative_modals_fw2"], 5)
        self.assertGreaterEqual(metrics["deixis_and_analogical"], 16)
        self.assertGreaterEqual(metrics["inquiry_and_metalang"], 13)
        self.assertGreaterEqual(metrics["causal_and_choice_verbs"], 11)
        self.assertGreaterEqual(metrics["aspect_and_degree_operators"], 18)
        self.assertGreaterEqual(metrics["formal_science_operators"], 31)
        self.assertEqual(metrics["unmapped_yet"], 1)
        self.assertIn("如", metrics["substrate_unobserved"])
        self.assertEqual(metrics["substrate_v25_total"], 53)
        self.assertEqual(metrics["substrate_v26_expansion"], 109)
        self.assertEqual(metrics["substrate_total"], 162)
        self.assertEqual(metrics["closed_vocab"], 431)
        self.assertEqual(metrics["fw2_dual_guard_count"], 17)
        self.assertEqual(metrics["tier_c_roots_count"], 20)
        self.assertEqual(metrics["hijack_registry_count"], 8)
        self.assertEqual(metrics["substrate_liberations_count"], 8)
        self.assertEqual(metrics["reductions_a_count"], 57)
        self.assertGreaterEqual(metrics["reductions_a_count"], 35)
        self.assertEqual(metrics["reductions_b_count"], 2)
        self.assertEqual(metrics["thm_total"], 88)
        self.assertEqual(metrics["pillars_total"], 12)
        self.assertEqual(metrics["treatise_clauses"], 40)
        self.assertEqual(metrics["treatise_roots_used"], 30)
        self.assertEqual(metrics["treatise_stratum3"], 3)
        self.assertEqual(metrics["role_counts"], {"invariant": 176, "projection": 49, "construction": 41, "orientation": 3})
        self.assertEqual(metrics["semantic_normative_count"], 3)
        self.assertEqual(
            metrics["semantic_verified_count"] + metrics["semantic_name_only_count"] + metrics["semantic_normative_count"],
            269,
        )
        self.assertEqual(data.get("schema_version"), "3.1.0")
        self.assertNotIn("当", data["lexical_substrate"]["structural_relators"])
        self.assertNotIn("pure_grammar", data["lexical_substrate"])
        self.assertEqual(len(data["cp1_fiber_table"]), 4)
        self.assertEqual(len(data["syntactic_fibers"]["heads"]), 18)
        self.assertEqual(data["slot_matrix_189"]["slot_accounting"]["total_189_slots"], 189)
        self.assertEqual(len(data["compounds"]["idiom_drift"]["canonical_examples"]), 3)

        # Programmatically verify pairwise disjointness across substrate sub-buckets and 0 collisions with formal/banned
        sub = data["lexical_substrate"]
        seen_sub: set[str] = set()
        for k, v in sub.items():
            self.assertEqual(len(set(v)), len(v), f"duplicate inside {k}")
            self.assertEqual(seen_sub & set(v), set(), f"overlap in {k}")
            seen_sub |= set(v)
        forbidden = {r["char"] for r in data["roots"]} | {x["char"] for x in data["derived"]} | set(data["banned_nicknames"])
        self.assertEqual(seen_sub & forbidden, set())
        self.assertNotIn("莫", seen_sub)
        self.assertEqual(data["banned_nicknames"], "克凯厄吕康斯泡洛箭铃阿马鸽")
        self.assertEqual(len(data["banned_nicknames"]), 13)
        self.assertNotIn("莫", data["banned_nicknames"])
        self.assertEqual(
            set(sub["finite_numerals"] + sub["finite_numerals_extended"]),
            set("零一二两三四五六七八九十半"),
        )
        cwm_bian = next(w for w in data["classical_wisdom_map"] if w["char"] == "变")
        self.assertNotIn("易", cwm_bian["def_expr"])
        self.assertEqual(metrics["reduplicatives_count"], 7)
        self.assertEqual(metrics["structural_compounds_count"], 22)
        compounds = data["compounds"]
        self.assertEqual(
            [row["word"] for row in compounds["reduplicatives"]],
            ["步步", "代代", "阶阶", "环环", "时时", "轮轮", "生生"],
        )
        signatures = {row["word"]: row["l2_signature"] for row in compounds["structural_compounds"]}
        self.assertEqual(
            set(signatures),
            {
                "界盲", "晦盲", "静读无异", "偏锁", "晦锁", "锁而失增", "闭锁", "察转",
                "储耗", "补耗", "粗细", "纵横", "止戈", "私探", "实情", "撤后自持",
                "撤后失守", "互助", "贯通", "潜同于熵", "对易", "计失",
            },
        )
        self.assertEqual(
            signatures["储耗"],
            "[y = D.out x u ∧ D.step x u x′] ⊢ 储[D](x′) + 补[D](u,y) ≤ 储[D](x) + 耗[D](u,y)",
        )
        self.assertEqual(metrics["legacy_bridge_count"], 9)
        self.assertEqual(metrics["sa_rows"], 6)
        self.assertEqual(metrics["l2_bindings"], 20)
        self.assertEqual(metrics["l2_core_thms"], 12)
        self.assertEqual(metrics["l2_periph_thms"], 8)
        self.assertEqual(metrics["wisdom_total"], 203)
        self.assertEqual(metrics["wisdom_new"], 181)
        self.assertEqual(metrics["wisdom_core_direct"], 2)
        self.assertEqual(metrics["wisdom_homograph_split"], 11)
        self.assertEqual(metrics["wisdom_tier_b_promoted"], 9)
        self.assertEqual(metrics["wisdom_mech"], 174)
        self.assertEqual(metrics["wisdom_eth"], 23)
        self.assertEqual(metrics["wisdom_dual"], 6)
        self.assertNotIn("wisdom_firewall_theorems", data)
        self.assertEqual(metrics["wisdom_firewall_theorems"], 27)
        w_by_char = {w["char"]: w for w in data["classical_wisdom_map"]}
        for ch in ("物", "子", "位", "灵", "神"):
            self.assertIn(ch, w_by_char)
            entry = w_by_char[ch]
            self.assertEqual(entry["status"], "NEW")
            self.assertEqual(entry["aspect_mode"], "MECH")
            self.assertEqual(entry["proof_status"], "PROVED_REPO")
            self.assertTrue(entry["lean_anchors"])
        self.assertIn("生", {r["char"] for r in data["roots"]})
        derived_chars = {d["char"] for d in data["derived"]}
        self.assertTrue({"动", "愿"} <= derived_chars)
        self.assertIn("命", w_by_char)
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
        s3_cl = next(cl for cl in fw2_t["treatise_40"] if cl["module"].startswith("Normative"))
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
            if d["char"] == "出":
                d["def_expr"] = "先入其界而解不入其界"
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

        # 10. Check 16 tamper rejection (dropped theorem in results/wisdom/wisdoms/)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            tmp_lean = tmp_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
            shutil.copytree(dgd.LEAN_BASE / "daoli-l2", tmp_lean / "daoli-l2")
            for sub in ("becoming", "generative-viability", "open-ontology", "constructive-synthesis",
                        "scale-irreducibility", "deeper", "inquiry-root",
                        "GenerativeCore.lean", "Depletion.lean"):
                src_p = dgd.LEAN_BASE / sub
                if src_p.exists():
                    (tmp_lean / sub).symlink_to(src_p)
            tmp_wdir = tmp_root / "theories/becoming/results/wisdom/wisdoms"
            tmp_wdir.mkdir(parents=True)
            wfb_path = dgd.ROOT / "theories/becoming/results/wisdom/wisdoms/w-firewall-2-bifurcation.json"
            wfb_obj = json.loads(wfb_path.read_text(encoding="utf-8"))
            wfb_obj["awaited_lean_anchors"] = wfb_obj["awaited_lean_anchors"][:-1]
            (tmp_wdir / "w-firewall-2-bifurcation.json").write_text(json.dumps(wfb_obj), encoding="utf-8")
            errs_wfb, _, _ = dgd.verify_data(copy.deepcopy(data), tmp_root, decl_map)
            self.assertTrue(any("WisdomFirewallBifurcation.lean decls" in e for e in errs_wfb), errs_wfb)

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

        # 12. Check 19 tamper rejection (missing Rosetta slot K8 & swapped F1/F2 slot-anchor pin)
        bad_nat_slot = copy.deepcopy(data)
        for b in bad_nat_slot["native_kernel_bindings"]:
            if b["rosetta_slot"] == "K8":
                b["rosetta_slot"] = "K7"
        errs_nslot, _, _ = dgd.verify_data(bad_nat_slot, dgd.ROOT, decl_map)
        self.assertTrue(any("Native Rosetta full-spine gap (Check 19)" in e and "K8" in e for e in errs_nslot), errs_nslot)

        bad_swap = copy.deepcopy(data)
        for b in bad_swap["native_kernel_bindings"]:
            if b["rosetta_slot"] == "F1":
                b["rosetta_slot"] = "F2"
            elif b["rosetta_slot"] == "F2":
                b["rosetta_slot"] = "F1"
        errs_swap, _, _ = dgd.verify_data(bad_swap, dgd.ROOT, decl_map)
        self.assertTrue(any("slot-anchor pin mismatch (Check 19)" in e for e in errs_swap), errs_swap)

    def test_rejects_stratified_lexical_substrate_tampers(self):
        """Check 1 tamper tests: cross-stratum overlap, unobserved char allowed in unmapped_yet, structural_relators > 20, missing key, legacy pure_grammar."""
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Cross-stratum duplicate between structural_relators and logic_combinators, and between structural_relators and unmapped_yet
        dup = copy.deepcopy(data)
        dup["lexical_substrate"]["structural_relators"] += "且"
        errs_dup, _, _ = dgd.verify_data(dup, dgd.ROOT, decl_map)
        self.assertTrue(any("Overlap across lexical_substrate strata" in e for e in errs_dup), errs_dup)

        dup_unmapped = copy.deepcopy(data)
        dup_unmapped["lexical_substrate"]["structural_relators"] += "如"
        errs_dup_u, _, _ = dgd.verify_data(dup_unmapped, dgd.ROOT, decl_map)
        self.assertTrue(any("Overlap across lexical_substrate strata" in e for e in errs_dup_u), errs_dup_u)

        # 2. Unobserved CJK char in unmapped_yet is allowed (never rejected as "deadwood")
        unobs = copy.deepcopy(data)
        unobs["lexical_substrate"]["unmapped_yet"] += "哉"
        errs_unobs, metrics_unobs, _ = dgd.verify_data(unobs, dgd.ROOT, decl_map)
        self.assertEqual(errs_unobs, [], errs_unobs)
        self.assertIn("哉", metrics_unobs["substrate_unobserved"])

        # 3. structural_relators exceeding 20 chars
        over = copy.deepcopy(data)
        over["lexical_substrate"]["structural_relators"] += "甲乙丙丁戊己"
        errs_over, _, _ = dgd.verify_data(over, dgd.ROOT, decl_map)
        self.assertTrue(any("lexical_substrate.structural_relators length" in e and "> 20" in e for e in errs_over), errs_over)

        # 3b. Legacy pure_grammar key must be rejected by Check 1
        legacy_pg = copy.deepcopy(data)
        legacy_pg["lexical_substrate"]["pure_grammar"] = legacy_pg["lexical_substrate"].pop("structural_relators")
        errs_pg, _, _ = dgd.verify_data(legacy_pg, dgd.ROOT, decl_map)
        self.assertTrue(any("Legacy 'pure_grammar'" in e for e in errs_pg), errs_pg)

        # 4. Missing required keys in lexical_substrate (including unmapped_yet)
        for missing_key in ("finite_numerals", "unmapped_yet", "normative_modals_fw2"):
            miss = copy.deepcopy(data)
            del miss["lexical_substrate"][missing_key]
            errs_miss, _, _ = dgd.verify_data(miss, dgd.ROOT, decl_map)
            self.assertTrue(any("Missing required lexical_substrate keys" in e for e in errs_miss), errs_miss)

        # 5. Collision with banned_nicknames ('克') in lexical_substrate & re-banning '莫' must be rejected
        ban_sub = copy.deepcopy(data)
        ban_sub["lexical_substrate"]["inquiry_and_metalang"] += "克"
        errs_ban, _, _ = dgd.verify_data(ban_sub, dgd.ROOT, decl_map)
        self.assertTrue(any("Overlap lexical_substrate/banned_nicknames" in e for e in errs_ban), errs_ban)

        reban_mo = copy.deepcopy(data)
        reban_mo["banned_nicknames"] += "莫"
        errs_mo, _, _ = dgd.verify_data(reban_mo, dgd.ROOT, decl_map)
        self.assertTrue(any("must not ban classical `莫`" in e for e in errs_mo), errs_mo)

        # 6. Deleting '如' from unmapped_yet or '零' from finite_numerals_extended must be rejected
        drop_ru = copy.deepcopy(data)
        drop_ru["lexical_substrate"]["unmapped_yet"] = ""
        errs_ru, _, _ = dgd.verify_data(drop_ru, dgd.ROOT, decl_map)
        self.assertTrue(any("Rule 2 violation" in e for e in errs_ru), errs_ru)

        drop_zero = copy.deepcopy(data)
        drop_zero["lexical_substrate"]["finite_numerals_extended"] = "五七八九十半"
        errs_zero, _, _ = dgd.verify_data(drop_zero, dgd.ROOT, decl_map)
        self.assertTrue(any("finite_numerals + finite_numerals_extended mismatch" in e for e in errs_zero), errs_zero)

    def test_rejects_v26_guardrail_and_boundary_tampers(self):
        """Checks 20-23 tamper tests: FW2 isolation, 3-tier boundary law, domain-hijack & CWM homograph, reductions."""
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Check 20: normative_modals_fw2 ('宜'/'勿') injected into Stratum-1 def_expr or CWM MECH
        fw2_der = copy.deepcopy(data)
        fw2_der["derived"][0]["def_expr"] += "宜"
        errs_fw2_d, _, _ = dgd.verify_data(fw2_der, dgd.ROOT, decl_map)
        self.assertTrue(any("FW2 isolation violation" in e for e in errs_fw2_d), errs_fw2_d)

        fw2_cwm = copy.deepcopy(data)
        mech_w = next(w for w in fw2_cwm["classical_wisdom_map"] if w["aspect_mode"] == "MECH")
        mech_w["def_expr"] += "勿"
        errs_fw2_w, _, _ = dgd.verify_data(fw2_cwm, dgd.ROOT, decl_map)
        self.assertTrue(any("FW2 isolation violation" in e for e in errs_fw2_w), errs_fw2_w)

        # Dropping a glyph from fw2_dual_guard & lexical-ban framing tamper
        drop_guard = copy.deepcopy(data)
        drop_guard["fw2_dual_guard"]["entries"] = drop_guard["fw2_dual_guard"]["entries"][1:]
        errs_dg, _, _ = dgd.verify_data(drop_guard, dgd.ROOT, decl_map)
        self.assertTrue(any("fw2_dual_guard glyph coverage mismatch" in e for e in errs_dg), errs_dg)

        ban_framing = copy.deepcopy(data)
        ban_framing["fw2_dual_guard"]["description"] += " 禁词"
        errs_bf, _, _ = dgd.verify_data(ban_framing, dgd.ROOT, decl_map)
        self.assertTrue(any("retains lexical-ban framing" in e for e in errs_bf), errs_bf)

        # 2. Check 21: Tier B0 tampered or Tier C root dropped
        bad_b0 = copy.deepcopy(data)
        bad_b0["three_tier_boundary_law"]["tier_b_universal_process"]["b0_irreducible"] = "化反"
        errs_b0, _, _ = dgd.verify_data(bad_b0, dgd.ROOT, decl_map)
        self.assertTrue(any("b0_irreducible mismatch" in e for e in errs_b0), errs_b0)

        # 3. Check 22: Domain hijack alias tampered or quantum '易' re-injected into CWM '变'
        bad_hj = copy.deepcopy(data)
        bad_hj["domain_hijack_registry"]["entries"][0]["canonical_domain_alias"] = "退"
        errs_hj, _, _ = dgd.verify_data(bad_hj, dgd.ROOT, decl_map)
        self.assertTrue(any("domain_hijack_registry" in e for e in errs_hj), errs_hj)

        bad_yi = copy.deepcopy(data)
        for w in bad_yi["classical_wisdom_map"]:
            if w["char"] == "变":
                w["def_expr"] = "随步而出异或出先界而易其态序"
        errs_yi, _, _ = dgd.verify_data(bad_yi, dgd.ROOT, decl_map)
        self.assertTrue(any("CWM homograph contamination" in e for e in errs_yi), errs_yi)

        # 4. Check 23: Truncating A-grade < 35 or clearing B-grade counterexample_watch
        bad_cred_a = copy.deepcopy(data)
        bad_cred_a["classical_reductions"]["a_grade_consensus"] = bad_cred_a["classical_reductions"]["a_grade_consensus"][:10]
        errs_ca, _, _ = dgd.verify_data(bad_cred_a, dgd.ROOT, decl_map)
        self.assertTrue(any("a_grade_consensus count" in e for e in errs_ca), errs_ca)

        bad_cred_b = copy.deepcopy(data)
        bad_cred_b["classical_reductions"]["b_grade_disputed"][0]["counterexample_watch"] = ""
        errs_cb, _, _ = dgd.verify_data(bad_cred_b, dgd.ROOT, decl_map)
        self.assertTrue(any("Invalid B-grade classical_reductions row" in e for e in errs_cb), errs_cb)

        # 5. Check 21 v3.0.0: Tier B -> Tier C upward leak & overloaded '更' in derived[].def_expr rejected
        bad_leak = copy.deepcopy(data)
        for d in bad_leak["derived"]:
            if d["char"] == "开":
                d["def_expr"] = "外有补流且不出限而无尽闭"
        errs_lk, _, _ = dgd.verify_data(bad_leak, dgd.ROOT, decl_map)
        self.assertTrue(any("Tier B -> Tier C upward leak" in e for e in errs_lk), errs_lk)

        bad_geng = copy.deepcopy(data)
        bad_geng["derived"][0]["def_expr"] += "更"
        errs_gg, _, _ = dgd.verify_data(bad_geng, dgd.ROOT, decl_map)
        self.assertTrue(any("Overloaded '更'" in e for e in errs_gg), errs_gg)

    def test_rejects_lean_source_mutations_for_checks_17_to_19(self):
        """Real source-file mutation tamper tests (private Stratum-3 decl, axiom, string-masked sorry,
        forbidden import, commented-out @[app_unexpander], and SHA-256 receipt drift)."""
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)
        src_l2 = dgd.LEAN_BASE / "daoli-l2"

        def run_with_mutated_core(mutator):
            with tempfile.TemporaryDirectory() as tmp:
                tmp_root = Path(tmp)
                tmp_lean = tmp_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
                tmp_l2 = tmp_lean / "daoli-l2"
                shutil.copytree(src_l2, tmp_l2)
                # Symlink core subdirs so transitive import audit can resolve local modules
                for sub in ("becoming", "generative-viability", "open-ontology", "constructive-synthesis",
                            "scale-irreducibility", "deeper", "inquiry-root",
                            "GenerativeCore.lean", "Depletion.lean"):
                    src_p = dgd.LEAN_BASE / sub
                    if src_p.exists():
                        (tmp_lean / sub).symlink_to(src_p)
                core_fp = tmp_l2 / "DaoliNativeKernel.lean"
                core_fp.write_text(mutator(core_fp.read_text(encoding="utf-8")), encoding="utf-8")
                errs, _, _ = dgd.verify_data(copy.deepcopy(data), tmp_root, decl_map)
                return errs

        # 1. private theorem «生» must be caught by Firewall-2 lexical lock
        errs_priv = run_with_mutated_core(lambda s: s + "\nprivate theorem «生» : True := trivial\n")
        self.assertTrue(any("Native Firewall-2 lexical violation" in e and "生" in e for e in errs_priv), errs_priv)

        # 2. Injected custom axiom must be caught
        errs_ax = run_with_mutated_core(lambda s: s + "\naxiom fakeAx : False\n")
        self.assertTrue(any("forbidden token 'axiom'" in e for e in errs_ax), errs_ax)

        # 3. Real sorry placed after string containing "/-" must be caught by lexer-aware stripper
        errs_sorry = run_with_mutated_core(lambda s: s + '\ndef mask := "/-"\n-- trick\ndef bad : False := sorry\n')
        self.assertTrue(any("forbidden token 'sorry'" in e for e in errs_sorry), errs_sorry)

        # 4. Forbidden Mathlib import in 0-axiom Core must be caught by transitive allowlist
        errs_imp = run_with_mutated_core(lambda s: "import Mathlib.Data.Real.Basic\n" + s)
        self.assertTrue(any("forbidden transitive periphery/Mathlib import" in e for e in errs_imp), errs_imp)

        # 5. Commented-out @[app_unexpander «闭»] must be caught by Check 18 notation <-> unexpander parity
        errs_unexp = run_with_mutated_core(
            lambda s: s.replace("@[app_unexpander «闭»]", "-- @[app_unexpander «闭»]", 1)
        )
        self.assertTrue(any("scoped notation missing @[app_unexpander]" in e and "闭" in e for e in errs_unexp), errs_unexp)

        # 6. Any source tamper (e.g. replacing «窗验无常证» body) must fail Check 17 SHA-256 receipt lock
        errs_sha = run_with_mutated_core(lambda s: s + "\n-- tampered\n")
        self.assertTrue(any("SHA-256 mismatch for daoli-l2/DaoliNativeKernel.lean" in e for e in errs_sha), errs_sha)

        # 7. Comment-split import `import/-c-/Mathlib...` must be caught by block-comment whitespace separator
        errs_cimp = run_with_mutated_core(lambda s: "import/-c-/Mathlib.Data.Real.Basic\n" + s)
        self.assertTrue(any("forbidden transitive periphery/Mathlib import" in e for e in errs_cimp), errs_cimp)

        # 8. `public import Mathlib...` must be caught by Check 17 import scanner
        errs_pimp = run_with_mutated_core(lambda s: "public import Mathlib.Data.Real.Basic\n" + s)
        self.assertTrue(any("forbidden transitive periphery/Mathlib import" in e for e in errs_pimp), errs_pimp)

        # 9. Qualified Stratum-3 declaration `def Foo.«生»` must be caught by Firewall-2 lexical lock
        errs_qdecl = run_with_mutated_core(lambda s: s + "\ndef Foo.«生» : True := trivial\n")
        self.assertTrue(any("Native Firewall-2 lexical violation" in e and "生" in e for e in errs_qdecl), errs_qdecl)

        # 10. `local notation "生x" => True` must be caught by Firewall-2 notation lock
        errs_lnot = run_with_mutated_core(lambda s: s + '\nlocal notation "生x" => True\n')
        self.assertTrue(any("Native Firewall-2 lexical violation: notation" in e and "生" in e for e in errs_lnot), errs_lnot)

        # 11. Extra ASCII mirror pointing to an existing theorem must be caught
        errs_xmir = run_with_mutated_core(
            lambda s: s.replace("end EN.Core", "abbrev extra_bad_mirror := @«闭不推»\nend EN.Core", 1)
        )
        self.assertTrue(any("extra/duplicate ASCII mirror" in e for e in errs_xmir), errs_xmir)

        # 12. Extra unmapped declaration inside Daoli.EN.Core must be caught
        errs_xen = run_with_mutated_core(
            lambda s: s.replace("end EN.Core", "abbrev unmapped_junk := True\nend EN.Core", 1)
        )
        self.assertTrue(any("extra/unmapped declaration(s) inside Daoli.EN.*" in e for e in errs_xen), errs_xen)

        # 13. Specialized ASCII mirror `abbrev closed_along_closure := @«闭即所闭» Unit` must be caught
        errs_spec = run_with_mutated_core(
            lambda s: s.replace("abbrev closed_along_closure := @«闭即所闭»", "abbrev closed_along_closure := @«闭即所闭» Unit", 1)
        )
        self.assertTrue(
            any("extra/unmapped declaration(s) inside Daoli.EN.*" in e or "ascii_mirror mismatch" in e for e in errs_spec),
            errs_spec,
        )

        # 14. Injected `#eval` metaprogram must be caught
        errs_eval = run_with_mutated_core(lambda s: s + '\n#eval IO.println "spoof"\n')
        self.assertTrue(any("forbidden token '#eval'" in e for e in errs_eval), errs_eval)

        # 15. Qualified unpinned glyph abbrev `abbrev Daoli.Native.«界核» : Prop := True` must be caught
        errs_qabb = run_with_mutated_core(lambda s: s + "\nabbrev Daoli.Native.«界核» : Prop := True\n")
        self.assertTrue(any("pinned_abbrev_names mismatch" in e and "界核" in e for e in errs_qabb), errs_qabb)

        # 16. Double-quote char literal `'"'` before `#eval` must be rejected
        errs_char_eval = run_with_mutated_core(lambda s: s + '\ndef q : Char := \'"\'\n#eval IO.println "spoof"\n')
        self.assertTrue(
            any("forbidden character literal" in e or "forbidden token '#eval'" in e for e in errs_char_eval),
            errs_char_eval,
        )

        # 17. Attributed glyph abbrev typed as Unexpander must be caught by Check 17 pinned_abbrev_names
        errs_attr_abb = run_with_mutated_core(
            lambda s: s + "\n@[app_unexpander Daoli.Native.«闭»]\nabbrev «界核» : Lean.PrettyPrinter.Unexpander := fun _ => throw ()\n"
        )
        self.assertTrue(any("pinned_abbrev_names mismatch" in e and "界核" in e for e in errs_attr_abb), errs_attr_abb)

        # 18. Interpolated strings (s! adjacent/whitespace/comment AND Macro.trace[...]) before `#eval` must be rejected
        for variant in (
            '\ndef sneaky := s!"{ /- " -/ }"\n#eval IO.println "spoof"\n',
            '\ndef sneaky := s! "{ /- " -/ }"\n#eval IO.println "spoof"\n',
            '\ndef sneaky := s!/-c-/"{ /- " -/ }"\n#eval IO.println "spoof"\n',
            '\nopen Lean in def sneaky : MacroM Unit := do Macro.trace[Elab] "{ /- " -/ }"\n#eval IO.println "spoof"\n',
        ):
            errs_interp = run_with_mutated_core(lambda s, v=variant: s + v)
            self.assertTrue(any("forbidden string literal outside scoped notation header" in e for e in errs_interp), errs_interp)

        # 19. Raw string inside scoped notation header AND split-line `=>` header must be rejected by shared grammar
        errs_raw_not = run_with_mutated_core(lambda s: s + '\nscoped notation:70 r"foo" => True\n')
        self.assertTrue(any("forbidden raw string literal" in e for e in errs_raw_not), errs_raw_not)

        errs_split_not = run_with_mutated_core(lambda s: s + '\nscoped notation:70 "foo"\n  => True\n')
        self.assertTrue(any("must terminate with '=>' on the same line" in e for e in errs_split_not), errs_split_not)

        errs_guil_arrow = run_with_mutated_core(lambda s: s + '\nscoped notation:70 "foo" «u₂=>»\n  => True\n')
        self.assertTrue(
            any("forbidden char/delimiter sequence inside guillemet" in e and "must terminate with '=>' on the same line" in " ".join(errs_guil_arrow) for e in errs_guil_arrow),
            errs_guil_arrow,
        )

        # 20. Contradictory receipt counts (zeroed env_decls_audited / theorems_type_pinned / mirrors_verified) must fail Check 17
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            tmp_lean = tmp_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
            tmp_l2 = tmp_lean / "daoli-l2"
            shutil.copytree(src_l2, tmp_l2)
            for sub in ("becoming", "generative-viability", "open-ontology", "constructive-synthesis",
                        "scale-irreducibility", "deeper", "inquiry-root",
                        "GenerativeCore.lean", "Depletion.lean"):
                src_p = dgd.LEAN_BASE / sub
                if src_p.exists():
                    (tmp_lean / sub).symlink_to(src_p)
            rec_fp = tmp_l2 / "daoli-native-verification.json"
            rec_obj = json.loads(rec_fp.read_text(encoding="utf-8"))
            core_rec = rec_obj["files"]["daoli-l2/DaoliNativeKernel.lean"]
            core_rec["env_decls_audited"] = 0
            core_rec["theorems_type_pinned"] = 0
            core_rec["mirrors_verified"] = 0
            rec_fp.write_text(json.dumps(rec_obj, ensure_ascii=False, indent=2), encoding="utf-8")
            errs_rec, _, _ = dgd.verify_data(copy.deepcopy(data), tmp_root, decl_map)
            self.assertTrue(any("env_decls_audited mismatch" in e for e in errs_rec), errs_rec)
            self.assertTrue(any("theorems_type_pinned mismatch" in e for e in errs_rec), errs_rec)
            self.assertTrue(any("mirrors_verified mismatch" in e for e in errs_rec), errs_rec)

    def test_daoli_native_receipt_does_not_bind_transitive_dependencies(self):
        becoming_dir = str(dgd.LEAN_BASE / "becoming")
        if becoming_dir not in sys.path:
            sys.path.insert(0, becoming_dir)
        import check_becoming as cb  # noqa: E402

        daoli_path = dgd.LEAN_BASE / "daoli-l2/daoli-native-verification.json"
        daoli = json.loads(daoli_path.read_text(encoding="utf-8"))
        expected_roots = {"DaoliL2", "DaoliNativeKernel", "DaoliNativePeriphery", "DaoliNativeSynthesis"}
        self.assertEqual(set(daoli["source_paths"]), expected_roots)
        self.assertEqual(set(daoli["source_sha256"]), expected_roots)
        t_paths = daoli.get("transitive_import_artifact_paths") or {}
        t_hashes = daoli.get("transitive_import_artifact_sha256") or {}
        self.assertEqual(set(t_paths), set(t_hashes))
        self.assertIn("GenerativeCore", t_paths)
        self.assertIn("Becoming.Kernel.Modal", t_paths)

        for mod, rel in (("GenerativeCore", "GenerativeCore.lean"), ("Becoming.Kernel.Modal", "becoming/Becoming/Kernel/Modal.lean")):
            mod_path = dgd.LEAN_BASE / rel
            mod_sha = hashlib.sha256(mod_path.read_bytes()).hexdigest()
            self.assertEqual(cb.receipts_for(mod, mod_path, mod_sha, [(str(daoli_path), daoli)]), [])

    def test_cli_subcommands_include_parse_and_roundtrip(self):
        self.assertTrue({"parse", "roundtrip"}.issubset(dgd.VALID_DAOLI_CLI_SUBCOMMANDS))
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)
        for subcmd in ("parse", "roundtrip"):
            mutated = copy.deepcopy(data)
            mutated["situational_awareness_matrix"][0]["daoli_cli_hook"] = (
                f"python3 tools/daoli.py {subcmd} sample.wen"
            )
            errs, _, _ = dgd.verify_data(mutated, dgd.ROOT, decl_map)
            self.assertEqual(errs, [], f"{subcmd} should be valid in Check 13: {errs}")

    @staticmethod
    def _with_check25_baseline(data: dict) -> dict:
        out = copy.deepcopy(data)
        for entry in out["roots"] + out["derived"]:
            if "semantic_status" not in entry:
                if not entry.get("anchors") or entry.get("role") == "orientation":
                    entry["semantic_status"] = "normative_zero_anchor"
                else:
                    entry["semantic_status"] = "name_checked_only"
        return out

    def test_check25_semantic_ledger_and_liberation_tampers(self):
        raw_data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        base = self._with_check25_baseline(raw_data)
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Invalid semantic_status
        bad_status = copy.deepcopy(base)
        bad_status["roots"][0]["semantic_status"] = "bogus_status"
        errs_st, _, _ = dgd.verify_data(bad_status, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 25" in e and "invalid or missing semantic_status" in e for e in errs_st), errs_st)

        # 2. verified_against_lean without semantic_audit_note
        bad_note = copy.deepcopy(base)
        target = next(r for r in bad_note["roots"] if r.get("anchors"))
        target["semantic_status"] = "verified_against_lean"
        target["semantic_audit_note"] = "   "
        errs_nt, _, _ = dgd.verify_data(bad_note, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 25" in e and "missing non-empty semantic_audit_note" in e for e in errs_nt), errs_nt)

        # 3. Stratum-3 root ('生') not marked normative_zero_anchor
        bad_s3 = copy.deepcopy(base)
        s3_root = next(r for r in bad_s3["roots"] if r["char"] == "生")
        s3_root["semantic_status"] = "name_checked_only"
        errs_s3, _, _ = dgd.verify_data(bad_s3, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 25" in e and "normative_zero_anchor" in e for e in errs_s3), errs_s3)

        # 4. normative_zero_anchor on non-orientation glyph with anchors
        bad_norm = copy.deepcopy(base)
        non_s3 = next(r for r in bad_norm["roots"] if r["role"] != "orientation" and r.get("anchors"))
        non_s3["semantic_status"] = "normative_zero_anchor"
        errs_nm, _, _ = dgd.verify_data(bad_norm, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 25" in e and "normative_zero_anchor" in e for e in errs_nm), errs_nm)

        # 5. Moving liberated char '间' back into derived must trigger error
        bad_lib = copy.deepcopy(base)
        bad_lib["derived"].append(
            {
                "char": "间",
                "tag": "L1-core",
                "role": "invariant",
                "def_expr": "际之内",
                "module": "becoming/Becoming/Optimum/Base.lean",
                "anchors": ["Room"],
                "premise_note": "tamper test",
                "semantic_status": "name_checked_only",
            }
        )
        errs_lb, _, _ = dgd.verify_data(bad_lib, dgd.ROOT, decl_map)
        self.assertTrue(
            any("substrate_liberations" in e or "Overlap formal/lexical_substrate" in e for e in errs_lb),
            errs_lb,
        )

    def test_rendered_pages_have_line1_banner_and_honest_reporting(self):
        raw_data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        data = self._with_check25_baseline(raw_data)
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)
        _, metrics, computed = dgd.verify_data(data, dgd.ROOT, decl_map)

        rendered = {
            "atlas": dgd.render_atlas(data, metrics, computed),
            "treatise": dgd.render_treatise(data, metrics, computed),
            "sa": dgd.render_sa_context(data, metrics, computed),
            "wisdom": dgd.render_wisdom_lexicon(data, metrics, computed),
            "native": dgd.render_native_kernel(data, metrics, computed),
        }
        for name, text in rendered.items():
            lines = text.splitlines()
            self.assertEqual(lines[0], dgd.AUTO_GENERATED_BANNER, f"{name} missing line-1 banner")
            self.assertEqual(lines[1], "", f"{name} missing blank line after banner")
            self.assertTrue(lines[2].startswith("# "), f"{name} missing # heading on line 3")

        atlas = rendered["atlas"]
        self.assertNotIn("无环真极小生成基", atlas)
        self.assertIn("文法原语对齐桥接（Grammar.lean ≻ 字符图", atlas)
        self.assertIn("文法 Lean 标识符", atlas)
        self.assertNotIn("旧 Lean 标识符", atlas)
        self.assertIn("25. 语义核审台账", atlas)
        self.assertIn("26. 域无关结构算子显式定型", atlas)
        self.assertNotIn("纯语法虚词集", atlas)
        self.assertNotIn("Tier A 虚", atlas)
        self.assertNotIn("Tier A（虚", atlas)
        self.assertIn("13 banned_nicknames", atlas)
        self.assertIn("零词禁多纤维", atlas)
        self.assertIn("古典「莫」已释放", atlas)

    def test_rejects_structural_operator_registry_tampers(self):
        """Check 26 tamper tests: coverage, preserve_in_compiler, filler slots, FW2 consistency, Lean anchors, Tier A framing."""
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Dropped entry from structural_operator_registry
        drop_reg = copy.deepcopy(data)
        drop_reg["structural_operator_registry"] = drop_reg["structural_operator_registry"][1:]
        errs_drop, _, _ = dgd.verify_data(drop_reg, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 26" in e and "coverage mismatch" in e for e in errs_drop), errs_drop)

        # 2. preserve_in_compiler = False
        no_pres = copy.deepcopy(data)
        no_pres["structural_operator_registry"][0]["preserve_in_compiler"] = False
        errs_pres, _, _ = dgd.verify_data(no_pres, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 26" in e and "preserve_in_compiler" in e for e in errs_pres), errs_pres)

        # 3. Forbidden empty_filler slot_role
        filler = copy.deepcopy(data)
        filler["structural_operator_registry"][0]["slots"][0]["slot_role"] = "empty_filler"
        errs_fill, _, _ = dgd.verify_data(filler, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 26" in e and "forbidden filler slot_role" in e for e in errs_fill), errs_fill)

        # 4. FW2 mismatch on 为
        bad_fw2 = copy.deepcopy(data)
        wei_entry = next(e for e in bad_fw2["structural_operator_registry"] if e["char"] == "为")
        wei_entry["fw2_slot_id"] = None
        errs_fw2, _, _ = dgd.verify_data(bad_fw2, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 26" in e and "fw2_slot_id" in e for e in errs_fw2), errs_fw2)

        # 5. S3-only sense with non-empty lean_anchors
        bad_s3 = copy.deepcopy(data)
        bad_s3["structural_operator_registry"][0]["stratum"] = "S3"
        errs_s3, _, _ = dgd.verify_data(bad_s3, dgd.ROOT, decl_map)
        self.assertTrue(any("Check 26" in e and "S3-only entry" in e for e in errs_s3), errs_s3)

        # 6. Non-existent Lean anchor
        bad_anc = copy.deepcopy(data)
        bad_anc["structural_operator_registry"][0]["lean_anchors"] = ["becoming/Becoming/Grammar.lean:NonExistentRelator999"]
        errs_anc, _, _ = dgd.verify_data(bad_anc, dgd.ROOT, decl_map)
        self.assertTrue(any("NonExistentRelator999" in e for e in errs_anc), errs_anc)

        # 7. Legacy Tier A (虚 / pure_grammar anywhere inside three_tier_boundary_law
        bad_ttbl = copy.deepcopy(data)
        bad_ttbl["three_tier_boundary_law"]["dependency_rule"] = "Tier A (虚 / Zero-Dynamics Pure-Logic) -> Tier B0"
        errs_ttbl, _, _ = dgd.verify_data(bad_ttbl, dgd.ROOT, decl_map)
        self.assertTrue(any("three_tier_boundary_law.dependency_rule" in e for e in errs_ttbl), errs_ttbl)

        bad_ttbl_crit = copy.deepcopy(data)
        bad_ttbl_crit["three_tier_boundary_law"]["tier_a_structural_operators"]["criterion"] += " (Tier A (虚)"
        errs_ttbl_crit, _, _ = dgd.verify_data(bad_ttbl_crit, dgd.ROOT, decl_map)
        self.assertTrue(
            any("three_tier_boundary_law.tier_a_structural_operators.criterion" in e for e in errs_ttbl_crit),
            errs_ttbl_crit,
        )

    def test_dump_semantic_smoke(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        dump_out = dgd.dump_semantic(data, ["续"], dgd.ROOT)
        self.assertIn("[derived] 续", dump_out)
        self.assertIn("def_expr:", dump_out)
        self.assertIn("«续»", dump_out)
        self.assertIn("def «续»", dump_out)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = dgd.main(["--dump-semantic", "续"])
        self.assertEqual(rc, 0)
        cli_out = buf.getvalue()
        self.assertIn("def_expr:", cli_out)
        self.assertIn("def «续»", cli_out)


if __name__ == "__main__":
    unittest.main()
