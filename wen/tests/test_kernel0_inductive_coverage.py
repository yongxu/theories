#!/usr/bin/env python3
"""Unit and negative mutation tests for wen/scripts/audit_kernel0_inductive_coverage.py.

Pure Python 3.11+ stdlib unittest; ZERO float literals or float() calls; ZERO bare
``assert`` statements (safe under ``python3 -B -O``); zero host-path leaks.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "wen" / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import audit_kernel0_inductive_coverage as aud  # noqa: E402


def _has_forbidden_host_path(text: str) -> bool:
    return ("/" + "Users/") in text or ("/" + "home/") in text


def _error_codes(report: dict) -> set[str]:
    return {e["code"] for e in report["errors"]}


class TestRealCorpusCoverage(unittest.TestCase):
    """Verify exact live counts across all 5 .wenz files and all 28 .gwen files."""

    report: dict

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = aud.run_full_audit(REPO_ROOT)

    def test_overall_ok_and_zero_fix(self) -> None:
        self.assertTrue(self.report["ok"])
        comb = self.report["combined_summary"]
        self.assertEqual(comb["total_inductive_families"], 201)
        self.assertEqual(comb["ind_desc_conforming"]["count"], 201)
        self.assertEqual(comb["ind_desc_conforming"]["pct"], "100.00%")
        self.assertEqual(comb["ind_desc_non_conforming_count"], 0)
        self.assertEqual(comb["fix_items_count"], 0)
        self.assertEqual(comb["large_elim"]["large_elim_true"], 178)
        self.assertEqual(comb["large_elim"]["large_elim_false"], 23)
        self.assertEqual(comb["large_elim"]["large_elim_undetermined"], 0)

    def test_wenz_exact_counts_and_before_after_coverage(self) -> None:
        w = self.report["wenz"]
        self.assertEqual(len(w["files"]), 5)
        self.assertEqual(w["units_count"], 31)
        self.assertEqual(w["declarations_count"], 1097)
        self.assertEqual(
            w["kind_counts"],
            {"定义": 487, "封藏": 1, "归纳": 66, "律": 541, "立": 2},
        )
        self.assertEqual(w["fix_items_count"], 0)
        self.assertEqual(len(w["posited_items"]), 2)
        self.assertEqual(len(w["sealed_items"]), 1)
        self.assertEqual(len(w["non_li_wall_items"]), 4)

        wi = w["inductives_summary"]
        self.assertEqual(wi["total_families"], 66)
        self.assertEqual(wi["ind_desc_conforming"]["count"], 66)
        self.assertEqual(wi["ind_desc_non_conforming_count"], 0)
        self.assertEqual(wi["large_elim"]["large_elim_true"], 62)
        self.assertEqual(wi["large_elim"]["large_elim_false"], 4)
        self.assertEqual(wi["large_elim"]["large_elim_undetermined"], 0)
        self.assertEqual(
            {x["name"] for x in wi["large_elim"]["non_large_elim_families"]},
            {"分命", "有", "迹", "标迹"},
        )
        self.assertEqual(wi["universe_levels"]["literal_sort_families"], 50)
        self.assertEqual(wi["universe_levels"]["polymorphic_sort_families"], 16)
        self.assertEqual(wi["universe_levels"]["max_univ_params"], 4)
        self.assertEqual(wi["universe_levels"]["max_decl_succ_depth"], 2)

        wb = w["coverage_comparison"]["before_xing_unified_meta"]
        self.assertEqual(wb["plain_inductive_families_local"]["count"], 30)
        self.assertEqual(wb["plain_inductive_families_transitive"]["count"], 28)
        self.assertEqual(
            wb["locally_plain_but_transitively_blocked"],
            {"模账": ["列表"], "退态": ["列表"]},
        )
        self.assertEqual(wb["laws_covered_transitive"]["count"], 12)
        self.assertEqual(wb["laws_covered_transitive"]["total"], 541)
        self.assertEqual(wb["laws_covered_transitive"]["pct"], "2.22%")
        self.assertEqual(wb["all_items_covered_transitive"]["count"], 209)

        wa = w["coverage_comparison"]["after_xing_desc"]
        self.assertEqual(wa["inductive_families_covered"]["count"], 66)
        self.assertEqual(wa["laws_covered"]["count"], 541)
        self.assertEqual(wa["laws_covered"]["pct"], "100.00%")
        self.assertEqual(wa["laws_pure_li"]["count"], 539)
        self.assertEqual(wa["laws_non_li_walled"]["count"], 2)
        self.assertEqual(wa["all_items_covered"]["count"], 1097)
        self.assertEqual(wa["non_conforming_families"], [])
        self.assertEqual(wa["fix_items"], [])

    def test_wenz_flagship_families(self) -> None:
        by_name = {f["name"]: f for f in self.report["wenz"]["families"]}

        eq = by_name["同"]
        self.assertTrue(eq["conforms_ind_desc"])
        self.assertEqual(eq["params_count"], 2)
        self.assertEqual(eq["indices_count"], 1)
        self.assertTrue(eq["params_dependent"])
        self.assertTrue(eq["large_elim"])
        self.assertEqual(eq["large_elim_reason"], "subsingleton_all_prop_fields")

        ex = by_name["有"]
        self.assertTrue(ex["conforms_ind_desc"])
        self.assertEqual(ex["params_count"], 2)
        self.assertEqual(ex["indices_count"], 0)
        self.assertTrue(ex["has_dependent_fields"])
        self.assertFalse(ex["large_elim"])
        self.assertEqual(ex["large_elim_reason"], "prop_singleton_non_prop_field")

        tr = by_name["迹"]
        self.assertTrue(tr["conforms_ind_desc"])
        self.assertEqual(tr["params_count"], 3)
        self.assertEqual(tr["indices_count"], 1)
        self.assertEqual(tr["rec_fields_count"], 1)
        self.assertFalse(tr["large_elim"])

        ltr = by_name["标迹"]
        self.assertTrue(ltr["conforms_ind_desc"])
        self.assertEqual(ltr["params_count"], 3)
        self.assertEqual(ltr["indices_count"], 3)
        self.assertEqual(ltr["rec_fields_count"], 1)
        self.assertFalse(ltr["large_elim"])

        scale = by_name["量"]
        self.assertTrue(scale["conforms_ind_desc"])
        self.assertEqual(scale["params_count"], 1)
        self.assertEqual(scale["plain_fields_count"], 9)
        self.assertTrue(scale["has_dependent_fields"])

        stage = by_name["本阶"]
        self.assertTrue(stage["conforms_ind_desc"])
        self.assertEqual(stage["params_count"], 0)
        self.assertEqual(stage["indices_count"], 0)
        self.assertTrue(stage["has_dependent_fields"])
        self.assertEqual(stage["result_sort"], "Sort (succ^2 u)")
        self.assertFalse(stage["fits_xing_unified_meta_local"])

    def test_gwen_exact_counts_and_before_after_coverage(self) -> None:
        g = self.report["gwen"]
        self.assertEqual(g["files_count"], 28)
        self.assertEqual(g["files_with_inductives"], 23)
        self.assertEqual(g["inductives_count"], 135)
        self.assertEqual(g["defs_count"], 875)
        self.assertEqual(g["laws_count"], 613)
        self.assertEqual(g["examples_count"], 8)
        self.assertEqual(g["fix_items_count"], 0)

        gi = g["inductives_summary"]
        self.assertEqual(gi["total_families"], 135)
        self.assertEqual(gi["ind_desc_conforming"]["count"], 135)
        self.assertEqual(gi["ind_desc_non_conforming_count"], 0)
        self.assertEqual(gi["shape_breakdown"]["with_higher_order_rec_fields"], 2)
        self.assertEqual(gi["shape_breakdown"]["max_rec_field_binders"], 2)
        self.assertEqual(gi["large_elim"]["large_elim_true"], 116)
        self.assertEqual(gi["large_elim"]["large_elim_false"], 19)
        self.assertEqual(gi["large_elim"]["large_elim_undetermined"], 0)
        self.assertEqual(
            {x["en_name"] for x in gi["large_elim"]["non_large_elim_families"]},
            {
                "CtxLookup",
                "XHasType",
                "XStep",
                "canon_c_dialogue_trace",
                "es_Mem",
                "es_Trace",
                "hm_Mem",
                "hm_Way",
                "oa7_Trace",
                "oa7_TraceEquiv",
                "oa8_Mem",
                "oa8_Nodup",
                "oa9_MonistTrace",
                "oa9_Nonempty",
                "sb_Nonempty",
                "sb_WriteReach",
                "sp_Mem",
                "sp_Trace",
                "sp_Way",
            },
        )

        gb = g["coverage_comparison"]["before_xing_unified_meta"]
        self.assertEqual(gb["plain_inductive_families_local"]["count"], 67)
        self.assertEqual(gb["plain_inductive_families_transitive"]["count"], 67)
        self.assertEqual(gb["laws_covered_transitive"]["count"], 7)
        self.assertEqual(gb["laws_covered_transitive"]["total"], 613)
        self.assertEqual(gb["laws_covered_transitive"]["pct"], "1.14%")

        ga = g["coverage_comparison"]["after_xing_desc"]
        self.assertEqual(ga["inductive_families_covered"]["count"], 135)
        self.assertEqual(ga["laws_covered"]["count"], 613)
        self.assertEqual(ga["laws_covered"]["pct"], "100.00%")
        self.assertEqual(ga["all_decls_covered"]["count"], 1631)

    def test_gwen_flagship_families(self) -> None:
        by_en = {f["en_name"]: f for f in self.report["gwen"]["families"]}

        dtree = by_en["canon_c_dialogue_tree"]
        self.assertTrue(dtree["conforms_ind_desc"])
        self.assertEqual(dtree["params_count"], 2)
        self.assertEqual(dtree["rec_fields_count"], 1)
        self.assertEqual(dtree["max_rec_field_binders"], 1)
        self.assertTrue(dtree["large_elim"])

        dtrace = by_en["canon_c_dialogue_trace"]
        self.assertTrue(dtrace["conforms_ind_desc"])
        self.assertEqual(dtrace["params_count"], 4)
        self.assertEqual(dtrace["indices_count"], 4)
        self.assertEqual(dtrace["rec_fields_count"], 1)
        self.assertFalse(dtrace["large_elim"])

        wr = by_en["sb_WriteReach"]
        self.assertTrue(wr["conforms_ind_desc"])
        self.assertEqual(wr["params_count"], 2)
        self.assertEqual(wr["indices_count"], 2)
        self.assertEqual(wr["rec_fields_count"], 1)
        self.assertFalse(wr["large_elim"])

        ne = by_en["sb_Nonempty"]
        self.assertTrue(ne["conforms_ind_desc"])
        self.assertFalse(ne["large_elim"])
        self.assertEqual(ne["large_elim_reason"], "prop_singleton_non_prop_field")

        tb = by_en["ThresholdBand"]
        self.assertTrue(tb["conforms_ind_desc"])
        self.assertEqual(tb["result_sort"], "Sort (1)")
        self.assertTrue(tb["fits_xing_unified_meta_local"])

        wf_acc = by_en["WfAcc"]
        self.assertTrue(wf_acc["conforms_ind_desc"])
        self.assertEqual(wf_acc["params_count"], 2)
        self.assertEqual(wf_acc["indices_count"], 1)
        self.assertEqual(wf_acc["rec_fields_count"], 1)
        self.assertEqual(wf_acc["max_rec_field_binders"], 2)
        self.assertTrue(wf_acc["large_elim"])
        self.assertEqual(wf_acc["large_elim_reason"], "subsingleton_indexed_non_prop_fields")


class TestIndDescNegativeMutations(unittest.TestCase):
    """Prove the IndDesc checker rejects all 4 required failure classes (in .wenz & .gwen)."""

    # --- 1. DE-29 non-uniform parameter in constructor return or recursive field ---

    def test_rejects_de29_non_uniform_param_in_wenz_ctor_return_swapped(self) -> None:
        src = """
        (出 体 透 错同|BadEq 错同归|BadEq.rec [u] (理) ([A : (界 u)] [B : (界 u)]) : 理境
          (构 错构|BadEq.mk () : ((@ 错同 u) B A)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_ctor_return", _error_codes(rep))

    def test_rejects_de29_non_uniform_param_in_wenz_ctor_return_constant(self) -> None:
        src = """
        (出 体 透 伪族|BadParam 伪族归|BadParam.rec (理) ([A : (型 零)]) : 理境
          (构 伪构|BadParam.mk () : (伪族 数)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_ctor_return", _error_codes(rep))

    def test_rejects_de29_param_shadowed_by_ctor_field(self) -> None:
        src = """
        (出 体 透 遮参|ShadowParam 遮参归|ShadowParam.rec (理) ([A : (型 零)]) : (型 零)
          (构 遮构|ShadowParam.mk ([A : (型 零)]) : (遮参 A)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_ctor_return", _error_codes(rep))

    def test_rejects_de29_non_uniform_param_in_wenz_rec_field(self) -> None:
        src = """
        (出 体 透 错表|BadList 错表归|BadList.rec [u] (理) ([A : (型 u)]) : (型 u)
          (构 错空|BadList.nil () : (错表 A))
          (构 错接|BadList.cons ([hd : A] [tl : (错表 数)]) : (错表 A)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_rec_field", _error_codes(rep))

    def test_rejects_de29_param_shadowed_in_rec_field_inner_binder(self) -> None:
        src = """
        (出 体 透 遮递|ShadowRec 遮递归|ShadowRec.rec (理) ([A : (型 零)]) : (型 零)
          (构 遮递构|ShadowRec.mk ([f : (全 ([A : (型 零)]) (遮递 A))]) : (遮递 A)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_rec_field", _error_codes(rep))

    def test_rejects_de29_non_uniform_param_in_gwen_ctor_return_and_rec_field(self) -> None:
        src_ret = """
        立型 错返|BadRet 归 错返归|BadRet.rec 设阶 u (A : Type u) (B : Type u) : Type u
          | 构 错返构|BadRet.mk : (@ 错返 u) B A。
        """
        reps_ret = aud.audit_gwen_inductive_source(src_ret)
        self.assertEqual(len(reps_ret), 1)
        self.assertFalse(reps_ret[0]["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_ctor_return", _error_codes(reps_ret[0]))

        src_rec = """
        立型 错串|BadSeq 归 错串归|BadSeq.rec 设阶 u (A : Type u) (B : Type u) : Type u
          | 构 错空|BadSeq.nil : (@ 错串 u) A B
          | 构 错接|BadSeq.cons (tl : (@ 错串 u) B A) : (@ 错串 u) A B。
        """
        reps_rec = aud.audit_gwen_inductive_source(src_rec)
        self.assertEqual(len(reps_rec), 1)
        self.assertFalse(reps_rec[0]["conforms_ind_desc"])
        self.assertIn("non_uniform_param_in_rec_field", _error_codes(reps_rec[0]))

    def test_rejects_non_uniform_universe_instantiation(self) -> None:
        src = """
        (出 体 透 错阶|BadUniv 错阶归|BadUniv.rec [u] (理) ([A : (型 u)]) : (型 u)
          (构 错阶构|BadUniv.mk () : ((@ 错阶 (升 u)) A)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("self_univ_mismatch", _error_codes(rep))

    # --- 2. Negative occurrence (SelfInd -> Empty inside a constructor field) ---

    def test_rejects_negative_occurrence_in_wenz_field(self) -> None:
        src = """
        (出 体 透 负型|Neg 负型归|Neg.rec (理) () : (型 零)
          (构 负构|Neg.mk ([f : (箭 负型 空)]) : 负型))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep))

    def test_rejects_double_negative_and_higher_order_negative_in_wenz(self) -> None:
        src_double = """
        (出 体 透 双负|DblNeg 双负归|DblNeg.rec (理) () : (型 零)
          (构 双负构|DblNeg.mk ([f : (箭 (箭 双负 空) 空)]) : 双负))
        """
        rep_double = aud.audit_wenz_decl_source(src_double)
        self.assertFalse(rep_double["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep_double))

        src_ho = """
        (出 体 透 高负|HoNeg 高负归|HoNeg.rec (理) () : (型 零)
          (构 高负构|HoNeg.mk ([f : (箭 (箭 高负 空) 高负)]) : 高负))
        """
        rep_ho = aud.audit_wenz_decl_source(src_ho)
        self.assertFalse(rep_ho["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep_ho))

    def test_rejects_negative_occurrence_in_gwen_field(self) -> None:
        src = """
        立型 负型|NegG 归 负型归|NegG.rec : Type 0
          | 构 负构|NegG.mk (f : 负型 → 空) : 负型。
        """
        reps = aud.audit_gwen_inductive_source(src)
        self.assertEqual(len(reps), 1)
        self.assertFalse(reps[0]["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(reps[0]))

        src_pi = """
        立型 负全|NegPi 归 负全归|NegPi.rec : Type 0
          | 构 负全构|NegPi.mk (f : ∀ (x : 负全), 空) : 负全。
        """
        reps_pi = aud.audit_gwen_inductive_source(src_pi)
        self.assertFalse(reps_pi[0]["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(reps_pi[0]))

    def test_rejects_nested_and_let_hidden_self_in_field(self) -> None:
        src_nested = """
        (出 体 透 嵌型|Nested 嵌型归|Nested.rec (理) () : (型 零)
          (构 嵌构|Nested.mk ([xs : (列表 嵌型)]) : 嵌型))
        """
        rep_nested = aud.audit_wenz_decl_source(src_nested)
        self.assertFalse(rep_nested["conforms_ind_desc"])
        self.assertIn("bad_self_head", _error_codes(rep_nested))

        src_let = """
        (出 体 透 藏递|LetRec 藏递归|LetRec.rec (理) () : (型 零)
          (构 藏递构|LetRec.mk ([x : (若 [t : (型 零) := 藏递] t)]) : 藏递))
        """
        rep_let = aud.audit_wenz_decl_source(src_let)
        self.assertFalse(rep_let["conforms_ind_desc"])
        self.assertIn("bad_self_head", _error_codes(rep_let))

    # --- 3. SelfInd leaking into an index or parameter domain ---

    def test_rejects_self_in_param_domain_wenz_and_gwen(self) -> None:
        src_wenz = """
        (出 体 透 漏参|LeakParam 漏参归|LeakParam.rec (理) ([x : 漏参]) : (型 零)
          (构 漏参构|LeakParam.mk () : (漏参 x)))
        """
        rep_w = aud.audit_wenz_decl_source(src_wenz)
        self.assertFalse(rep_w["conforms_ind_desc"])
        self.assertIn("self_in_param", _error_codes(rep_w))

        src_gwen = """
        立型 漏参|LeakParamG 归 漏参归|LeakParamG.rec (x : 漏参) : Type 0
          | 构 漏参构|LeakParamG.mk : 漏参 x。
        """
        rep_g = aud.audit_gwen_inductive_source(src_gwen)[0]
        self.assertFalse(rep_g["conforms_ind_desc"])
        self.assertIn("self_in_param", _error_codes(rep_g))

    def test_rejects_self_in_index_domain_wenz_and_gwen(self) -> None:
        src_wenz = """
        (出 体 透 漏标|LeakIdx 漏标归|LeakIdx.rec (理) () : (箭 漏标 理境)
          (构 漏标构|LeakIdx.mk ([x : 漏标]) : (漏标 x)))
        """
        rep_w = aud.audit_wenz_decl_source(src_wenz)
        self.assertFalse(rep_w["conforms_ind_desc"])
        self.assertIn("self_in_index", _error_codes(rep_w))

        src_gwen = """
        立型 漏标|LeakIdxG 归 漏标归|LeakIdxG.rec : 漏标 → 理境
          | 构 漏标构|LeakIdxG.mk (x : 漏标) : 漏标 x。
        """
        rep_g = aud.audit_gwen_inductive_source(src_gwen)[0]
        self.assertFalse(rep_g["conforms_ind_desc"])
        self.assertIn("self_in_index", _error_codes(rep_g))

    # --- 4. SelfInd inside a recursive field's retIndices (and ctor return retIndices) ---

    def test_rejects_self_in_rec_field_ret_indices_wenz_and_gwen(self) -> None:
        src_wenz = """
        (出 体 透 标递|IdxRec 标递归|IdxRec.rec (理) ([A : (型 零)]) : (箭 (型 零) 理境)
          (构 标递构|IdxRec.mk ([B : (型 零)] [r : (标递 A (标递 A B))]) : (标递 A B)))
        """
        rep_w = aud.audit_wenz_decl_source(src_wenz)
        self.assertFalse(rep_w["conforms_ind_desc"])
        self.assertIn("self_in_rec_field_ret_indices", _error_codes(rep_w))

        src_gwen = """
        立型 标递|IdxRecG 归 标递归|IdxRecG.rec (A : Type 0) : Type 0 → 理境
          | 构 标递构|IdxRecG.mk (B : Type 0) (r : 标递 A (标递 A B)) : 标递 A B。
        """
        rep_g = aud.audit_gwen_inductive_source(src_gwen)[0]
        self.assertFalse(rep_g["conforms_ind_desc"])
        self.assertIn("self_in_rec_field_ret_indices", _error_codes(rep_g))

    def test_rejects_self_in_ctor_return_indices(self) -> None:
        src = """
        (出 体 透 返标|RetIdx 返标归|RetIdx.rec (理) ([A : (型 零)]) : (箭 (型 零) 理境)
          (构 返标构|RetIdx.mk ([B : (型 零)]) : (返标 A (返标 A B))))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("self_in_ctor_return_indices", _error_codes(rep))

    # --- Additional soundness tests: parser fidelity, Fix detection, level algebra ---

    def test_gwen_parser_ignores_fake_inductives_in_comments_and_quotes(self) -> None:
        src = """
        // 立型 伪注|FakeComment : Type 0 | 构 伪一 : 伪注。
        -- 立型 伪横|FakeDash : Type 0 | 构 伪二 : 伪横。
        篇 TEST-PARSE 「立型 伪引|FakeQuote : Type 0。」 「FakeInQuote」。
        立型 真型|RealInd 归 真型归|RealInd.rec : Type 0
          | 构 真一|RealInd.one : 真型。
        """
        gast = aud.parse_gwen_file(src, "<comment_test.gwen>")
        self.assertEqual(len(gast.inductives), 1)
        self.assertEqual(gast.inductives[0].en_name, "RealInd")

    def test_fix_detected_in_inductive_and_in_law(self) -> None:
        src = """
        (出 体 透 驻型|FixInd 驻型归|FixInd.rec (理) () : (型 零)
          (构 驻构|FixInd.mk ([x : (驻 [a : (型 零)] a)]) : 驻型))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("fix_in_inductive", _error_codes(rep))

        law_wenz = aud.parse_wenz_single_decl(
            "(出 律 藏 驻律|FixLaw (理) () : 空 := (驻 [x : 空] x))"
        )
        self.assertTrue(law_wenz.has_fix)

        gast_fix = aud.parse_gwen_file(
            "篇 FIX-TEST。 律曰 驻律|FixLawG : 空 证 := 驻 (x : 空) => x。",
            "<fix_test.gwen>",
        )
        self.assertEqual(len(gast_fix.theorems), 1)
        self.assertTrue(gast_fix.theorems[0].has_fix)

    def test_accepts_valid_higher_order_indexed_dependent_ind_desc(self) -> None:
        src = """
        立型 枝迹|BranchTrace 归 枝迹归|BranchTrace.rec 设阶 u
          (A : Type u) (B : A → Type u) : A → 理境
          | 构 枝叶|BranchTrace.leaf (a : A) : (@ 枝迹 u) A B a
          | 构 枝发|BranchTrace.branch (a : A) (f : B a → A)
              (ih : ∀ (b : B a), (@ 枝迹 u) A B (f b)) : (@ 枝迹 u) A B a。
        """
        rep = aud.audit_gwen_inductive_source(src)[0]
        self.assertTrue(rep["conforms_ind_desc"], msg=str(rep["errors"]))
        self.assertEqual(rep["params_count"], 2)
        self.assertTrue(rep["params_dependent"])
        self.assertEqual(rep["indices_count"], 1)
        self.assertEqual(rep["rec_fields_count"], 1)
        self.assertEqual(rep["max_rec_field_binders"], 1)
        self.assertTrue(rep["has_dependent_fields"])
        self.assertFalse(rep["large_elim"])
        self.assertEqual(rep["large_elim_reason"], "prop_multi_ctor")

    def test_rejects_self_in_higher_order_rec_field_ret_indices(self) -> None:
        src = """
        (出 体 透 高标递|HoIdxRec 高标递归|HoIdxRec.rec (理) ([A : (型 零)]) : (箭 (型 零) 理境)
          (构 高标构|HoIdxRec.mk ([B : (型 零)] [f : (全 ([x : 数]) (高标递 A (高标递 A B)))]) : (高标递 A B)))
        """
        rep = aud.audit_wenz_decl_source(src)
        self.assertFalse(rep["conforms_ind_desc"])
        self.assertIn("self_in_rec_field_ret_indices", _error_codes(rep))

    def test_level_algebra_exact_imax_and_zero_predicates(self) -> None:
        z = aud.Level.zero()
        u = aud.Level.mk_param("u")
        v = aud.Level.mk_param("v")
        self.assertTrue(aud.level_is_always_zero(z))
        self.assertTrue(aud.level_can_be_zero(z))
        self.assertFalse(aud.level_is_always_zero(u))
        self.assertTrue(aud.level_can_be_zero(u))
        self.assertFalse(aud.level_can_be_zero(aud.Level.succ(u)))
        self.assertTrue(aud.level_is_always_zero(aud.Level.mk_imax(u, z)))
        self.assertFalse(aud.level_is_always_zero(aud.Level.mk_imax(u, v)))
        self.assertTrue(aud.level_can_be_zero(aud.Level.mk_imax(aud.Level.succ(u), v)))
        self.assertTrue(aud.level_leq(aud.Level.mk_imax(u, v), aud.Level.mk_max(u, v)))
        # Cutoff > MAX_SPLIT_PARAMS (20) raises AuditParseError
        many = aud.Level.zero()
        for idx in range(aud.MAX_SPLIT_PARAMS + 1):
            many = aud.Level.mk_max(many, aud.Level.mk_imax(u, aud.Level.mk_param(f"p{idx}")))
        with self.assertRaises(aud.AuditParseError):
            aud.level_leq(many, many)

    # --- 5. Shadowed explicit `(@ I)` negative self-reference (Astra P1 #2) ---

    def test_rejects_shadowed_explicit_inst_negative_self_ref(self) -> None:
        src_wenz = """
        (出 体 透 坏|Bad 坏归|Bad.rec (理) () : (型 零)
          (构 坏构|Bad.mk ([f : (全 ([坏 : 理境]) (箭 (@ 坏) 空))]) : 坏))
        """
        rep_w = aud.audit_wenz_decl_source(src_wenz)
        self.assertFalse(rep_w["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep_w))

        src_gwen = """
        立型 坏|BadG 归 坏归|BadG.rec : Type 0
          | 构 坏构|BadG.mk (f : ∀ (坏 : 理境), (@ 坏) → 空) : 坏。
        """
        rep_g = aud.audit_gwen_inductive_source(src_gwen)[0]
        self.assertFalse(rep_g["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep_g))

        # Contrast: bare Ident `坏` IS shadowed by a local binder of the same name (elab.rs:181),
        # whereas explicit `(@ 坏)` bypasses local shadowing (elab.rs:195).
        self.assertFalse(aud.mentions_self(("Ident", "坏"), frozenset({"坏"}), ["坏"]))
        self.assertTrue(aud.mentions_self(("Inst", "坏", []), frozenset({"坏"}), ["坏"]))

    # --- 6. Oversized field universe bound (Opus P2 #4 / inductive.rs:214) ---

    def test_rejects_oversized_field_universe_bound(self) -> None:
        src_wenz = """
        (出 体 透 超阶|BigField 超阶归|BigField.rec (理) () : (型 零)
          (构 超构|BigField.mk ([X : (型 零)]) : 超阶))
        """
        rep_w = aud.audit_wenz_decl_source(src_wenz)
        self.assertFalse(rep_w["conforms_ind_desc"])
        self.assertIn("field_universe_exceeds_result", _error_codes(rep_w))

        src_poly = """
        (出 体 透 多超|PolyBig 多超归|PolyBig.rec [u] (理) () : (型 u)
          (构 多超构|PolyBig.mk ([X : (型 u)]) : (@ 多超 u)))
        """
        rep_p = aud.audit_wenz_decl_source(src_poly)
        self.assertFalse(rep_p["conforms_ind_desc"])
        self.assertIn("field_universe_exceeds_result", _error_codes(rep_p))

        src_gwen = """
        立型 超阶|BigFieldG 归 超阶归|BigFieldG.rec : Type 0
          | 构 超构|BigFieldG.mk (X : Type 0) : 超阶。
        """
        rep_g = aud.audit_gwen_inductive_source(src_gwen)[0]
        self.assertFalse(rep_g["conforms_ind_desc"])
        self.assertIn("field_universe_exceeds_result", _error_codes(rep_g))

        # Contrast: impredicative Prop (Sort 0) may hold a Type 0 field (with large_elim = False).
        src_prop = """
        (出 体 透 命盒|PropBox 命盒归|PropBox.rec (理) () : 理境
          (构 命盒构|PropBox.mk ([X : (型 零)]) : 命盒))
        """
        rep_prop = aud.audit_wenz_decl_source(src_prop)
        self.assertTrue(rep_prop["conforms_ind_desc"], msg=str(rep_prop["errors"]))
        self.assertFalse(rep_prop["large_elim"])

    def test_binder_mixfix_in_inductive_field_checks_positivity(self) -> None:
        src_ok = """
        句曰 「存证 〔定 x : T〕 使 〔P〕」 := ∃ (〔x〕 : 〔T〕), 〔P〕。
        立型 好混|GoodMix 归 好混归|GoodMix.rec (S : Type 0) (P : S → 理境) : Type 0
          | 构 好混立|GoodMix.mk (h : 存证 (y : S) 使 (P y)) : 好混 S P。
        """
        rep_ok = aud.audit_gwen_inductive_source(src_ok)[0]
        self.assertTrue(rep_ok["conforms_ind_desc"], msg=str(rep_ok["errors"]))

        src_nested = """
        句曰 「存证 〔定 x : T〕 使 〔P〕」 := ∃ (〔x〕 : 〔T〕), 〔P〕。
        立型 坏混|BadMix 归 坏混归|BadMix.rec (S : Type 0) : Type 0
          | 构 坏混立|BadMix.mk (h : 存证 (y : S) 使 (坏混 S → 空)) : 坏混 S。
        """
        rep_nested = aud.audit_gwen_inductive_source(src_nested)[0]
        self.assertFalse(rep_nested["conforms_ind_desc"])
        self.assertIn("bad_self_head", _error_codes(rep_nested))

        src_neg = """
        句曰 「凡境 〔定 x : T〕 必 〔P〕」 := ∀ (〔x〕 : 〔T〕), 〔P〕。
        立型 坏全|BadForall 归 坏全归|BadForall.rec (S : Type 0) : Type 0
          | 构 坏全立|BadForall.mk (h : 凡境 (y : S) 必 (坏全 S → 空)) : 坏全 S。
        """
        rep_neg = aud.audit_gwen_inductive_source(src_neg)[0]
        self.assertFalse(rep_neg["conforms_ind_desc"])
        self.assertIn("non_positive_rec_field", _error_codes(rep_neg))

    def test_gwen_canon_inst_and_indexed_subsingleton_large_elim(self) -> None:
        src = """
        篇 T-INST 「典例与可达」 「InstAndAcc」。
        立型 默|DefCfg : Type 0
          | 构 默立|DefCfg.mk (n : 数) : 默。
        典例 标默 : 默 := 默立 0。
        定义 用默|use_cfg {{d : 默}} : 默 := d。
        立型 可达|AccTest 归 可达归|AccTest.rec 设阶 u (A : Type u) (r : A → A → 理境) : A → 理境
          | 构 可达立|AccTest.intro (x : A) (h : ∀ (y : A), r y x → 可达 A r y) : 可达 A r x。
        立型 藏证|HideTest 归 藏证归|HideTest.rec 设阶 u (A : Type u) (P : A → 理境) : 理境
          | 构 藏证立|HideTest.intro (x : A) (h : P x) : 藏证 A P。
        """
        gast = aud.parse_gwen_file(src, "synthetic_inst_acc.gwen")
        self.assertEqual(gast.stmt_counts.get("典例"), 1)
        self.assertEqual(len(gast.defs), 2)
        reps = {r["en_name"]: r for r in aud.audit_gwen_inductive_source(src)}
        self.assertTrue(reps["AccTest"]["conforms_ind_desc"], msg=str(reps["AccTest"]["errors"]))
        self.assertTrue(reps["AccTest"]["large_elim"])
        self.assertEqual(reps["AccTest"]["large_elim_reason"], "subsingleton_indexed_non_prop_fields")
        self.assertTrue(reps["HideTest"]["conforms_ind_desc"], msg=str(reps["HideTest"]["errors"]))
        self.assertFalse(reps["HideTest"]["large_elim"])
        self.assertEqual(reps["HideTest"]["large_elim_reason"], "prop_singleton_non_prop_field")

    # --- 7. Cross-file Fix and non-conforming dependency exclusion (Astra P2 #4) ---

    def test_cross_file_fix_and_nonconforming_dependency_exclusion(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wenz_dir = root / "wen" / "wen-native"
            wenz_dir.mkdir(parents=True)
            gwen_dir = root / "wen" / "examples" / "general"
            gwen_dir.mkdir(parents=True)

            # File 0: clean `真|True`, Fix-bearing `循|Loop`, and non-conforming `坏|Bad`
            (root / aud.WENZ_FILES[0]).write_text(
                '(子 U0|"基础"|"Base"\n'
                "  (出 体 透 真|True 真归|True.rec (理) () : 理境\n"
                "    (构 真立|True.intro () : 真))\n"
                "  (出 用 透 循|Loop (运) () : 真 := (驻 [x : 真] x))\n"
                "  (出 体 透 坏|Bad 坏归|Bad.rec (理) () : (型 零)\n"
                "    (构 坏构|Bad.mk ([f : (箭 坏 真)]) : 坏)))\n",
                encoding="utf-8",
            )
            # File 1: cross-file consumers of `循` (Fix) and `坏` (non-conforming), plus one clean law
            (root / aud.WENZ_FILES[1]).write_text(
                '(子 U1|"引用"|"Uses"\n'
                "  (出 用 透 用循定|UsesLoopDef (运) () : 真 := 循)\n"
                "  (出 用 透 清定|CleanDef (理) () : 真 := 真立)\n"
                "  (出 律 藏 用循律|UsesLoop (运) () : 真 := 用循定)\n"
                "  (出 律 藏 用坏律|UsesBad (理) () : (箭 坏 真) := (函 ([x : 坏]) 真立))\n"
                "  (出 律 藏 清律|CleanLaw (理) () : 真 := 清定))\n",
                encoding="utf-8",
            )
            for idx in range(2, len(aud.WENZ_FILES)):
                (root / aud.WENZ_FILES[idx]).write_text(
                    f'(子 U{idx}|"空"|"Empty")\n',
                    encoding="utf-8",
                )

            (gwen_dir / "cross_test.gwen").write_text(
                "篇 CROSS-TEST 「跨文件」 「Cross」。\n"
                "定义 局循|LocalFixDef : 真 := 驻 (x : 真) => x。\n"
                "定义 局清|LocalCleanDef : 真 := 真立。\n"
                "律曰 跨循律|GUsesWenzFix : 真 证 := 循。\n"
                "律曰 跨坏律|GUsesWenzBad : 坏 → 真 证 := λ (x : 坏) => 真立。\n"
                "律曰 局循律|GUsesLocalFix : 真 证 := 局循。\n"
                "律曰 清通律|GCleanLaw : 真 证 := 局清。\n",
                encoding="utf-8",
            )

            rep = aud.run_full_audit(root)
            self.assertFalse(rep["ok"])

            # .wenz: per-file and aggregate counts match and exclude transitive Fix & Bad deps
            w = rep["wenz"]
            wa = w["coverage_comparison"]["after_xing_desc"]
            self.assertEqual(wa["laws_covered"]["count"], 1)
            self.assertEqual(wa["laws_covered"]["total"], 3)
            self.assertEqual(
                sum(pf["laws_after_xing_desc"] for pf in w["per_file"]),
                wa["laws_covered"]["count"],
            )
            self.assertEqual(wa["defs_covered"]["count"], 1)
            self.assertEqual(wa["defs_covered"]["total"], 3)

            # .gwen: excludes cross-file native Fix (`循`), native non-conforming (`坏`), and local transitive Fix (`局循`)
            g = rep["gwen"]
            ga = g["coverage_comparison"]["after_xing_desc"]
            self.assertEqual(ga["laws_covered"]["count"], 1)
            self.assertEqual(ga["laws_covered"]["total"], 4)
            self.assertEqual(ga["defs_covered"]["count"], 1)
            self.assertEqual(ga["defs_covered"]["total"], 2)


class TestCliAndCodeHygiene(unittest.TestCase):
    """Verify CLI --json output, Markdown table output, and Python hygiene invariants."""

    def test_cli_json_and_table_no_host_paths(self) -> None:
        script = REPO_ROOT / "wen" / "scripts" / "audit_kernel0_inductive_coverage.py"
        proc_json = subprocess.run(
            [sys.executable, "-B", "-O", str(script), "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_json.returncode, 0, msg=proc_json.stderr)
        self.assertFalse(_has_forbidden_host_path(proc_json.stdout))
        data = json.loads(proc_json.stdout)
        self.assertEqual(data["schema_version"], aud.SCHEMA_VERSION)
        self.assertTrue(data["ok"])
        self.assertEqual(data["wenz"]["inductives_summary"]["total_families"], 66)
        self.assertEqual(data["gwen"]["inductives_summary"]["total_families"], 135)

        proc_tbl = subprocess.run(
            [sys.executable, "-B", "-O", str(script)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_tbl.returncode, 0, msg=proc_tbl.stderr)
        self.assertFalse(_has_forbidden_host_path(proc_tbl.stdout))
        self.assertIn("66/66 (100.00%)", proc_tbl.stdout)
        self.assertIn("135/135 (100.00%)", proc_tbl.stdout)

    def test_zero_bare_asserts_and_zero_floats_in_script_and_tests(self) -> None:
        paths = [
            REPO_ROOT / "wen" / "scripts" / "audit_kernel0_inductive_coverage.py",
            REPO_ROOT / "wen" / "tests" / "test_kernel0_inductive_coverage.py",
        ]
        for path in paths:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    msg=f"bare assert found in {path.name} line {getattr(node, 'lineno', '?')}",
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value,
                        float,
                        msg=f"float literal found in {path.name} line {getattr(node, 'lineno', '?')}",
                    )
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(
                        node.func.id,
                        "float",
                        msg=f"float() call found in {path.name} line {getattr(node, 'lineno', '?')}",
                    )


if __name__ == "__main__":
    unittest.main()
