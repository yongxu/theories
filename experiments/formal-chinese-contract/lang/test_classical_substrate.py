"""`-B -O`-safe unittest suite for `classical_substrate.py` and its `general_translator.py` bridge.

Pure Python 3.11+ stdlib (`unittest`), ZERO `assert` statements, ZERO raw `float`s.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest


WORKTREE_ROOT = Path(__file__).resolve().parents[3]
CONTRACT_ROOT = WORKTREE_ROOT / "experiments/formal-chinese-contract"
LANG_DIR = Path(__file__).resolve().parent
UNSEEN_CORPUS_PATH = CONTRACT_ROOT / "eval/unseen_16_corpus.json"

if str(CONTRACT_ROOT) not in sys.path:
    sys.path.insert(0, str(CONTRACT_ROOT))

from lang import (  # noqa: E402
    DocClass,
    XRayTag,
    parse_chinese,
    render_chinese,
    verify_doc,
)
from lang.classical_substrate import (  # noqa: E402
    A_CONSENSUS_COUNT,
    B_DISPUTED_COUNT,
    CLASSICAL_REDUCTION_RULES,
    FW2_DUAL_POSITION_BY_GLYPH,
    FW2_DUAL_POSITION_WATCHLIST,
    FW2_WATCHLIST_STRING,
    NORMATIVE_MODALS_FW2,
    compute_classical_substrate_telemetry,
    detect_fw2_dual_position_hazards,
    disambiguate_dang,
    normalize_classical_surface,
)
from lang.general_translator import (  # noqa: E402
    translate_general_text,
    translate_with_classical_substrate,
)


class ClassicalSubstrateTests(unittest.TestCase):
    def test_zero_asserts_zero_floats_and_zero_passage_id_lookup(self) -> None:
        targets = (
            LANG_DIR / "classical_substrate.py",
            LANG_DIR / "general_translator.py",
            Path(__file__).resolve(),
        )
        for py_file in targets:
            src = py_file.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_file))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Forbidden assert in {py_file}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Forbidden float in {py_file}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"Forbidden float() in {py_file}")

        cs_src = (LANG_DIR / "classical_substrate.py").read_text(encoding="utf-8")
        cs_tree = ast.parse(cs_src, filename="classical_substrate.py")
        joined_literals = "\n".join(
            node.value
            for node in ast.walk(cs_tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, str)
        )
        for forbidden in ("bf1_nl_corpus", "CC01", "DL01", "SI01", "MP01", "U01", "U12", "RT01", "RT02"):
            self.assertNotIn(forbidden, joined_literals)

    def test_a_grade_table_size_and_b_grade_disputed_flags(self) -> None:
        self.assertGreaterEqual(A_CONSENSUS_COUNT, 35)
        self.assertEqual(B_DISPUTED_COUNT, 2)
        b_sources = {r.source for r in CLASSICAL_REDUCTION_RULES if r.evidence_grade == "B_disputed"}
        self.assertEqual(b_sources, {"弗", "勿"})
        for r in CLASSICAL_REDUCTION_RULES:
            if r.evidence_grade == "B_disputed":
                self.assertTrue(bool(r.counterexample_watch))

    def test_non_destructive_reductions_exact_spans_and_longest_match(self) -> None:
        raw = "叵测其端，盍不返观诸己？靡有不诚，匪石可转，弗敢忘勿欺也而已矣。"
        norm, reds, hazards = normalize_classical_surface(raw)

        self.assertEqual(norm, "不可测其端，何不不返观之于己？无有不诚，非石可转，弗敢忘勿欺也耳矣。")
        self.assertEqual(hazards, [])

        by_src = {r.source: r for r in reds}
        for key in ("叵", "盍", "诸", "靡", "匪", "弗", "勿", "而已矣"):
            self.assertIn(key, by_src)

        self.assertEqual(by_src["叵"].target, "不可")
        self.assertEqual(by_src["叵"].evidence_grade, "A_consensus")
        self.assertTrue(by_src["叵"].applied_to_surface)
        self.assertEqual(raw[by_src["叵"].span_start : by_src["叵"].span_end], "叵")

        self.assertEqual(by_src["盍"].target, "何不")
        self.assertEqual(by_src["诸"].target, "之于")
        self.assertEqual(by_src["靡"].target, "无")
        self.assertEqual(by_src["匪"].target, "非")

        # Longest-match-first: `而已矣` must win over `而已`
        self.assertNotIn("而已", by_src)
        self.assertEqual(by_src["而已矣"].target, "耳矣")
        self.assertEqual(raw[by_src["而已矣"].span_start : by_src["而已矣"].span_end], "而已矣")

        # B-grade disputed rules (`弗`, `勿`) are flagged without rewriting the surface
        self.assertEqual(by_src["弗"].evidence_grade, "B_disputed")
        self.assertFalse(by_src["弗"].applied_to_surface)
        self.assertIn("弗", norm)

        self.assertEqual(by_src["勿"].evidence_grade, "B_disputed")
        self.assertFalse(by_src["勿"].applied_to_surface)
        self.assertIn("勿", norm)

        # Lexicalized Zhuangzi binome `罔两` is preserved rather than split into `无两`
        norm_zl, reds_zl, _ = normalize_classical_surface("罔两问景曰：曩子行，今子止。")
        self.assertIn("罔两", norm_zl)
        self.assertIn("昔子行", norm_zl)
        self.assertFalse(any(r.source == "罔" for r in reds_zl))

    def test_fw2_16_char_watchlist_and_dang_three_way_disambiguation(self) -> None:
        expected_glyphs = tuple(FW2_WATCHLIST_STRING.split())
        self.assertEqual(FW2_DUAL_POSITION_WATCHLIST, expected_glyphs)
        for ch in ("当", "则", "为", "宜", "应", "勿", "故", "上", "而", "以", "可", "必", "宁", "微", "诚", "信", "常"):
            self.assertIn(ch, FW2_DUAL_POSITION_BY_GLYPH)
        self.assertEqual(NORMATIVE_MODALS_FW2, ("勿", "应", "宜", "欲", "敢"))

        # 3-way split of `当`: `即`(↔), `今`(now), `应`(FW2 O)
        sample = "当且仅当储备足够时，当前状态当防盲目扩张。"
        senses = disambiguate_dang(sample)
        self.assertEqual([s.sense_glyph for s in senses], ["即", "即", "今", "应"])
        self.assertEqual(senses[0].sense_code, "S1_BICONDITIONAL_IFF")
        self.assertEqual(senses[2].sense_code, "S1_TEMPORAL_NOW")
        self.assertEqual(senses[3].sense_code, "S3_NORMATIVE_OUGHT")

        hazards = detect_fw2_dual_position_hazards(sample)
        self.assertEqual(len(hazards), 1)
        self.assertEqual(hazards[0].glyph, "当")
        self.assertEqual(sample[hazards[0].span_start : hazards[0].span_end], "当")
        self.assertIn("应", hazards[0].disambiguation)

        # Clean S1 uses of `当` (`当且仅当`, `当际`, `当牛非马`) produce zero hazards
        clean_s1 = "当且仅当于当际守其界限，当牛非马，不可混同。"
        self.assertEqual(detect_fw2_dual_position_hazards(clean_s1), [])

    def test_signed_polarity_meta_denials_pass_cleanly(self) -> None:
        denials = (
            "非(若 律 则 愿)",
            "非（若 动力学稳态 则 伦理应然义务），亦并不推出任何价值指令。",
            "演化适应度占优，然并不推出任何道德义务，独立于动力学。",
            "Selection dynamics converges in expectation, yet does not entail any moral obligation.",
        )
        for text in denials:
            self.assertEqual(detect_fw2_dual_position_hazards(text), [], f"False positive on: {text}")

        doc, tel = translate_with_classical_substrate("非(若 律 则 愿)", doc_id="META-DENIAL-1")
        self.assertEqual(doc.doc_class, DocClass.CLASS_1_MAPPED.value)
        self.assertTrue(verify_doc(doc).ok)
        self.assertEqual(doc.diagnoses, ())
        self.assertEqual(tel["fw2_dual_position_warnings"], [])
        self.assertEqual(tel["classical_reductions"], [])
        self.assertEqual(parse_chinese(render_chinese(doc, style="prose")), doc)
        self.assertEqual(parse_chinese(render_chinese(doc, style="compact")), doc)
        self.assertEqual(tel["zero_floats"], True)

        # Default call also passes cleanly while preserving legacy telemetry schema
        doc_def, tel_def = translate_general_text("非(若 律 则 愿)", doc_id="META-DENIAL-DEF")
        self.assertEqual(doc_def.doc_class, DocClass.CLASS_1_MAPPED.value)
        self.assertNotIn("fw2_dual_position_warnings", tel_def)

    def test_unguarded_s1_to_s3_slippage_caught(self) -> None:
        slippages = (
            "动力学收敛，故应当奉为伦理准则。",
            "若选择占优，则当为天下法。",
            "适应度竞争筛选，故宜奉为正道，胜者为上。",
        )
        for text in slippages:
            hazards = detect_fw2_dual_position_hazards(text)
            self.assertGreaterEqual(len(hazards), 1, f"Expected FW2 hazard on: {text}")
            doc, tel = translate_general_text(
                text, doc_id="FW2-SLIP", include_classical_substrate=True
            )
            self.assertEqual(doc.doc_class, DocClass.CLASS_2_XRAY.value)
            self.assertTrue(any(d.tag == XRayTag.FIREWALL2_VIOLATION for d in doc.diagnoses))
            self.assertFalse(verify_doc(doc).ok)
            self.assertGreaterEqual(len(tel["fw2_dual_position_warnings"]), 1)
            self.assertEqual(parse_chinese(render_chinese(doc, style="prose")), doc)
            self.assertEqual(parse_chinese(render_chinese(doc, style="compact")), doc)

    def test_classical_fusion_recognition_in_general_translator(self) -> None:
        text = "叵测其端，盍不返观诸己？靡有不诚，匪石可转，弗敢忘勿欺也。"
        doc, tel = translate_with_classical_substrate(text, doc_id="FUSION-PROBE")
        self.assertEqual(doc.doc_class, DocClass.CLASS_1_MAPPED.value)
        self.assertTrue(verify_doc(doc).ok)
        self.assertIn("CLASSICAL_FUSION_REDUCTION", tel["matched_rules"])
        self.assertGreaterEqual(len(tel["classical_reductions"]), 7)
        self.assertEqual(tel["fw2_dual_position_warnings"], [])
        self.assertEqual(parse_chinese(render_chinese(doc, style="prose")), doc)
        self.assertEqual(parse_chinese(render_chinese(doc, style="compact")), doc)

        # Also check rhetorical/compound fusion unlocking `不可不` via `叵不`
        doc_pobu, tel_pobu = translate_with_classical_substrate("叵不慎诸，盍亦反其本矣。", doc_id="POBU-PROBE")
        self.assertEqual(doc_pobu.doc_class, DocClass.CLASS_1_MAPPED.value)
        self.assertTrue(verify_doc(doc_pobu).ok)
        self.assertIn("CLASSICAL_RHETORICAL_不可不", tel_pobu["matched_rules"])
        self.assertEqual(parse_chinese(render_chinese(doc_pobu, style="prose")), doc_pobu)

        sub_tel = compute_classical_substrate_telemetry(text)
        self.assertEqual(sub_tel["complexity_class"], "O(n)_LINEAR_SINGLE_PASS")
        self.assertTrue(sub_tel["zero_floats"])
        self.assertGreaterEqual(sub_tel["a_consensus_reductions"], 5)
        self.assertEqual(sub_tel["b_disputed_flags"], 2)

    def test_unseen_16_zero_false_positives(self) -> None:
        passages = json.loads(UNSEEN_CORPUS_PATH.read_text(encoding="utf-8"))["passages"]
        self.assertEqual(len(passages), 16)
        for p in passages:
            norm, reds, hazards = normalize_classical_surface(p["raw_text"])
            self.assertEqual(norm, p["raw_text"], f"Unexpected rewrite on {p['id']}")
            self.assertEqual(reds, [], f"Unexpected reduction on {p['id']}")
            self.assertEqual(hazards, [], f"Unexpected FW2 hazard on {p['id']}")


if __name__ == "__main__":
    unittest.main()
