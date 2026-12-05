#!/usr/bin/env python3
"""-O-safe unit tests for `tools/research/daoli_glyph_dag.py` and `daoli-glyph-dag.json`."""
from __future__ import annotations

import copy
import hashlib
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

from tools.research import daoli_glyph_dag as dgd


class DaoliGlyphDagTests(unittest.TestCase):
    def test_check20_detects_operator_role_and_golden_slot_drift(self):
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        grammar_dir = dgd.ROOT / dgd.RUNTIME / "guarded_alignment"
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
        self.assertEqual(metrics["derived"], 223)
        self.assertEqual(metrics["total_formal"], 253)
        self.assertEqual(metrics["pure_grammar"], 16)
        self.assertEqual(metrics["logic_combinators"], 27)
        self.assertEqual(metrics["order_polarity"], 4)
        self.assertEqual(metrics["finite_numerals"], 6)
        self.assertEqual(metrics["unmapped_yet"], 1)
        self.assertEqual(metrics["substrate_unobserved"], ["如"])
        self.assertEqual(metrics["substrate_total"], 54)
        self.assertEqual(metrics["closed_vocab"], 307)
        self.assertEqual(metrics["thm_total"], 88)
        self.assertEqual(metrics["pillars_total"], 12)
        self.assertEqual(metrics["treatise_clauses"], 40)
        self.assertEqual(metrics["treatise_roots_used"], 30)
        self.assertEqual(metrics["treatise_stratum3"], 3)
        self.assertEqual(metrics["role_counts"], {"map": 153, "projection": 54, "construction": 43, "orientation": 3})
        self.assertEqual(data.get("schema_version"), "2.5.0")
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
        self.assertNotIn("wisdom_firewall_theorems", data)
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
        """Check 1 tamper tests: cross-stratum overlap, unobserved char allowed in unmapped_yet, pure_grammar > 20, missing key."""
        data = json.loads(dgd.DATA_PATH.read_text(encoding="utf-8"))
        decl_map = dgd.build_live_lean_decl_map(dgd.ROOT)

        # 1. Cross-stratum duplicate between pure_grammar and logic_combinators, and between pure_grammar and unmapped_yet
        dup = copy.deepcopy(data)
        dup["lexical_substrate"]["pure_grammar"] += "且"
        errs_dup, _, _ = dgd.verify_data(dup, dgd.ROOT, decl_map)
        self.assertTrue(any("Overlap across lexical_substrate strata" in e for e in errs_dup), errs_dup)

        dup_unmapped = copy.deepcopy(data)
        dup_unmapped["lexical_substrate"]["pure_grammar"] += "如"
        errs_dup_u, _, _ = dgd.verify_data(dup_unmapped, dgd.ROOT, decl_map)
        self.assertTrue(any("Overlap across lexical_substrate strata" in e for e in errs_dup_u), errs_dup_u)

        # 2. Unobserved CJK char in unmapped_yet is allowed (never rejected as "deadwood")
        unobs = copy.deepcopy(data)
        unobs["lexical_substrate"]["unmapped_yet"] += "乎"
        errs_unobs, metrics_unobs, _ = dgd.verify_data(unobs, dgd.ROOT, decl_map)
        self.assertEqual(errs_unobs, [], errs_unobs)
        self.assertIn("乎", metrics_unobs["substrate_unobserved"])

        # 3. pure_grammar exceeding 20 chars
        over = copy.deepcopy(data)
        over["lexical_substrate"]["pure_grammar"] += "乎哉矣焉耳"
        errs_over, _, _ = dgd.verify_data(over, dgd.ROOT, decl_map)
        self.assertTrue(any("lexical_substrate.pure_grammar length" in e and "> 20" in e for e in errs_over), errs_over)

        # 4. Missing required keys in lexical_substrate (including unmapped_yet)
        for missing_key in ("finite_numerals", "unmapped_yet"):
            miss = copy.deepcopy(data)
            del miss["lexical_substrate"][missing_key]
            errs_miss, _, _ = dgd.verify_data(miss, dgd.ROOT, decl_map)
            self.assertTrue(any("Missing required lexical_substrate keys" in e for e in errs_miss), errs_miss)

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


if __name__ == "__main__":
    unittest.main()
