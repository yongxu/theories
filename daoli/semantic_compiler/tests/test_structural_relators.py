"""Black-box acceptance tests for domain-independent structural/relational operators.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare assert statements, ZERO float
literals; JSON parsed with `parse_float=Fraction`). Covers:
  1. `daoli-glyph-dag.json` & `structural_operator_registry` schema, Erlangen
     `G0..G3` typing, non-empty slot semantics, `preserve_in_compiler`, and FW2.
  2. `spec/daoli_lexicon.json` & `daoli.semantic_compiler.lexicon` parity (`既`
     in S2, `为@作` vs `为@愿` FW2 split, `ParticleKind(34)` untouched).
  3. End-to-end Op-15 WASM + Python compiler & `render_natural_zh` roundtrip for
     `之`, `其`, `而` vs `与`, post-verbal `于/以/从/由/至/在@境`, clause-final
     `也/矣/焉`, mid-clause `乃/故/虽/然/既/因/诚`, and `为` FW2-03 isolation.
"""
from __future__ import annotations

import ast
import json
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli import canonical_lexicon as cl
from daoli import zh_grammar as zg
from daoli.semantic_compiler.algebra import (
    OperatorKind,
    SemExpr,
    Stratum,
    meta_dict,
    role_dict,
)
from daoli.semantic_compiler.evaluator import VerdictKind, judge_sentence_in_situation
from daoli.semantic_compiler.lexicon import LEXICON, lookup_lex
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    SituationBinding,
    UnfoldingState,
)
from daoli.wasm_client import invoke_module

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_DAG_PATH: Path = _REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
_SPEC_LEXICON_PATH: Path = _REPO_ROOT / "spec" / "daoli_lexicon.json"

_EXPECTED_RELATORS: str = "乃之以为于从其亦在故既由然虽至"
_EXPECTED_REGISTRY_CHARS: frozenset[str] = frozenset(_EXPECTED_RELATORS + "而")
_FORBIDDEN_FILLER_TOKENS: tuple[str, ...] = (
    "empty_filler",
    "discardable_stopword",
    "虚词",
    "虚字",
    "助词",
    "填料",
)


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(path: Path) -> Any:
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=Fraction,
        parse_constant=_reject_nonfinite,
    )


def _walk_expr(expr: SemExpr) -> list[SemExpr]:
    visited: set[int] = set()
    ordered: list[SemExpr] = []

    def visit(node: SemExpr) -> None:
        nid = id(node)
        if nid in visited:
            return
        visited.add(nid)
        ordered.append(node)
        for child in node.args:
            visit(child)
        for _, child in node.roles:
            visit(child)

    visit(expr)
    return ordered


def _op15_raw(text: str, *, context_school: str | None = None) -> dict[str, Any]:
    req: dict[str, Any] = {"text": text}
    if context_school is not None:
        req["context_school"] = context_school
    return invoke_module(
        "daoli_cgg_wasm",
        15,
        json.dumps(req, ensure_ascii=False).encode("utf-8"),
        parse_float_as_fraction=True,
    )


def _make_value_perspective_situation(peer_val: Fraction) -> tuple[UnfoldingState, SituationBinding]:
    loci = (
        (
            "ground",
            Locus(
                locus_id="ground",
                kind="state",
                attrs=(("值", Fraction(1, 3)),),
            ),
        ),
        (
            "彼",
            Locus(
                locus_id="彼",
                kind="observer",
                attrs=(("值", peer_val),),
            ),
        ),
    )
    couplings = (
        Coupling(
            observer_locus="彼",
            observed_locus="ground",
            fiber_map=(("值", peer_val),),
            disturbance=(),
        ),
    )
    state = UnfoldingState(
        state_id="relator_qi_eval_test",
        loci=loci,
        couplings=couplings,
    )
    bind = SituationBinding(
        domain="relator_qi_eval_test",
        entity_map=(("此", "ground"), ("彼", "彼")),
        attr_map=(("值", "值"),),
        active_agent="彼",
        active_target="ground",
    )
    return state, bind


class TestStructuralRelatorsDataAndLexicon(unittest.TestCase):
    """Contracts on `daoli-glyph-dag.json`, `spec/daoli_lexicon.json`, and `lexicon.py`."""

    def test_file_hygiene_zero_bare_assert_and_zero_float_literals(self) -> None:
        src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=__file__)
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        floats = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])

    def test_dag_substrate_and_structural_operator_registry_contract(self) -> None:
        dag = _loads_exact(_DAG_PATH)
        sub = dag["lexical_substrate"]

        self.assertNotIn("pure_grammar", sub)
        self.assertEqual(sub["structural_relators"], _EXPECTED_RELATORS)
        self.assertEqual(len(sub["structural_relators"]), 15)
        self.assertEqual(sub["unmapped_yet"], "如")

        substrate_chars = sum(len(v) for v in sub.values())
        self.assertEqual(substrate_chars, 162)
        self.assertEqual(len(dag["roots"]), 30)
        self.assertEqual(len(dag["derived"]), 239)
        self.assertEqual(len(dag["roots"]) + len(dag["derived"]) + substrate_chars, 431)

        reg = dag["structural_operator_registry"]
        self.assertEqual(len(reg), 16)
        self.assertEqual(frozenset(e["char"] for e in reg), _EXPECTED_REGISTRY_CHARS)

        valid_erlangen = frozenset({"G0", "G1", "G2", "G3"})
        expected_fw2 = {"为": "FW2-03", "故": "FW2-07", "而": "FW2-09", "以": "FW2-10"}
        for entry in reg:
            ch = entry["char"]
            with self.subTest(char=ch):
                levels = entry["erlangen_levels"]
                self.assertTrue(levels)
                self.assertTrue(frozenset(levels).issubset(valid_erlangen))
                self.assertIs(entry["preserve_in_compiler"], True)

                slots = entry["slots"]
                self.assertTrue(slots)
                for slot in slots:
                    role = str(slot.get("slot_role") or "")
                    gloss = str(slot.get("gloss_zh") or "")
                    self.assertTrue(role)
                    self.assertTrue(gloss)
                    for bad in _FORBIDDEN_FILLER_TOKENS:
                        self.assertNotIn(bad, role)
                        self.assertNotIn(bad, gloss)

                if ch in expected_fw2:
                    self.assertEqual(entry["fw2_slot_id"], expected_fw2[ch])
                    self.assertEqual(entry["stratum"], "S1/S3_FW2_DUAL")
                if entry["stratum"] == "S3":
                    self.assertEqual(entry["lean_anchors"], [])

        law_blob = json.dumps(dag.get("three_tier_boundary_law", {}), ensure_ascii=False)
        self.assertNotIn("pure_grammar", law_blob)
        self.assertNotIn("Tier A (虚", law_blob)

    def test_spec_lexicon_and_python_lexicon_fw2_and_stratum_contracts(self) -> None:
        spec = _loads_exact(_SPEC_LEXICON_PATH)
        self.assertEqual(len(spec["enums"]["ParticleKind"]), 34)
        self.assertEqual(len(zg.ParticleKind), 34)
        self.assertEqual(len(cl.ParticleKind), 34)

        by_glyph = {e["glyph"]: e for e in spec["canonical_entries"]}
        self.assertEqual(by_glyph["既"]["stratum"], "S2")
        self.assertEqual(LEXICON["既"].stratum, Stratum.S2)
        self.assertEqual(lookup_lex("既").stratum, Stratum.S2)

        wei_senses = {s.get("sense_tag"): s for s in by_glyph["为"]["senses"]}
        self.assertIn("为@作", wei_senses)
        self.assertIn("为@愿", wei_senses)
        self.assertEqual(wei_senses["为@作"]["stratum"], "S1")
        self.assertIs(wei_senses["为@作"]["forbid_lean_anchors"], False)
        self.assertEqual(wei_senses["为@愿"]["stratum"], "S3")
        self.assertIs(wei_senses["为@愿"]["forbid_lean_anchors"], True)
        self.assertEqual(wei_senses["为@愿"]["lean_anchors"], [])

        wei_zuo = lookup_lex("为@作")
        wei_yuan = lookup_lex("为@愿")
        self.assertEqual(wei_zuo.stratum, Stratum.S1)
        self.assertEqual(wei_yuan.stratum, Stratum.S3)
        self.assertIs(wei_yuan.senses[0].get("forbid_lean_anchors"), True)
        self.assertEqual(tuple(wei_yuan.senses[0].get("lean_anchors", ())), ())


class TestStructuralRelatorsCompilerRoundtrip(unittest.TestCase):
    """End-to-end black-box tests via `compile_chinese_sentence` (Op-15 WASM) & `render_natural_zh`."""

    def test_zhi_genitive_and_dependency_preservation(self) -> None:
        r_dao = compile_chinese_sentence("反者道之动。")
        self.assertTrue(r_dao.ok, r_dao.diagnostics)
        self.assertIsNotNone(r_dao.expr)
        nodes = _walk_expr(r_dao.expr)
        self.assertTrue(
            any(n.kind == OperatorKind.REL and "之" in n.label for n in nodes),
            nodes,
        )

        r_fan = compile_chinese_sentence("不以物喜，不以己悲。")
        self.assertTrue(r_fan.ok, r_fan.diagnostics)
        self.assertIsNotNone(r_fan.expr)
        self.assertEqual(r_fan.expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(r_fan.expr).get("bilinear_count"), 4)
        self.assertEqual(r_fan.natural_zh, "不以物喜，不以物悲，不以己喜，不以己悲")

        r_rel = compile_chinese_sentence("彼之流。")
        self.assertTrue(r_rel.ok, r_rel.diagnostics)
        self.assertIsNotNone(r_rel.expr)
        self.assertEqual(r_rel.expr.kind, OperatorKind.REL)
        self.assertEqual(meta_dict(r_rel.expr).get("particle"), "之")
        self.assertEqual(r_rel.natural_zh, "彼之流")

    def test_qi_possessive_preservation_roundtrip_and_evaluation(self) -> None:
        r_biao = compile_chinese_sentence("其表。")
        self.assertTrue(r_biao.ok, r_biao.diagnostics)
        self.assertIsNotNone(r_biao.expr)
        self.assertEqual(r_biao.expr.kind, OperatorKind.CARRIER)
        self.assertEqual(r_biao.expr.label, "表")
        self.assertEqual(meta_dict(r_biao.expr).get("possessive"), "其")
        self.assertEqual(r_biao.natural_zh, "其表")

        r_duan = compile_chinese_sentence("断其源，失退路。")
        self.assertTrue(r_duan.ok, r_duan.diagnostics)
        self.assertIsNotNone(r_duan.expr)
        nodes_duan = _walk_expr(r_duan.expr)
        self.assertTrue(
            any(
                n.kind == OperatorKind.CARRIER
                and n.label == "源"
                and meta_dict(n).get("possessive") == "其"
                for n in nodes_duan
            ),
            nodes_duan,
        )
        self.assertEqual(r_duan.natural_zh, "断其源，失退路")

        sent_cmp = "彼以为其值高于二分之一。"
        r_cmp = compile_chinese_sentence(sent_cmp)
        self.assertTrue(r_cmp.ok, r_cmp.diagnostics)
        self.assertIsNotNone(r_cmp.expr)
        view = role_dict(r_cmp.expr)["view"]
        self.assertEqual(view.kind, OperatorKind.COMPARE)
        lhs = view.args[0]
        self.assertEqual(lhs.kind, OperatorKind.CARRIER)
        self.assertEqual(lhs.label, "值")
        self.assertEqual(meta_dict(lhs).get("possessive"), "其")
        self.assertIn("其值", r_cmp.natural_zh)

        sit_hi, bind_hi = _make_value_perspective_situation(Fraction(3, 4))
        sit_lo, bind_lo = _make_value_perspective_situation(Fraction(1, 3))
        self.assertEqual(
            judge_sentence_in_situation(sent_cmp, sit_hi, bind_hi).verdict,
            VerdictKind.HOLD_WITHIN_WINDOW,
        )
        self.assertEqual(
            judge_sentence_in_situation(sent_cmp, sit_lo, bind_lo).verdict,
            VerdictKind.REFUTED,
        )

    def test_er_sequential_distinct_from_yu_meet_and_roundtrips(self) -> None:
        r_er = compile_chinese_sentence("开而闭。")
        raw_er = _op15_raw("开而闭。")
        self.assertTrue(r_er.ok, r_er.diagnostics)
        self.assertIsNotNone(r_er.expr)
        self.assertEqual(r_er.expr.kind, OperatorKind.AND)
        self.assertEqual(r_er.expr.label, "而")
        self.assertEqual(meta_dict(r_er.expr).get("connective"), "而")
        self.assertEqual(raw_er["ast"]["cgg_kind"], "Seq")
        self.assertEqual(raw_er["ast"]["combinator_symbol"], "K4.OpSeq")
        self.assertEqual(r_er.natural_zh, "开而闭")

        r_sui = compile_chinese_sentence("虽小而大。")
        raw_sui = _op15_raw("虽小而大。")
        self.assertTrue(r_sui.ok, r_sui.diagnostics)
        self.assertIsNotNone(r_sui.expr)
        self.assertEqual(r_sui.expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(r_sui.expr).get("connective"), "而")
        self.assertEqual(raw_sui["ast"]["cgg_kind"], "Seq")
        self.assertEqual(r_sui.natural_zh, "虽小而大")

        r_yu = compile_chinese_sentence("开与闭。")
        raw_yu = _op15_raw("开与闭。")
        self.assertTrue(r_yu.ok, r_yu.diagnostics)
        self.assertIsNotNone(r_yu.expr)
        self.assertEqual(r_yu.expr.kind, OperatorKind.AND)
        self.assertEqual(r_yu.expr.label, "与")
        self.assertEqual(meta_dict(r_yu.expr).get("connective"), "与")
        self.assertEqual(raw_yu["ast"]["cgg_kind"], "Meet")
        self.assertEqual(raw_yu["ast"]["combinator_symbol"], "K3.Meet")
        self.assertNotEqual(raw_er.get("ast", {}).get("cgg_kind"), raw_yu.get("ast", {}).get("cgg_kind"))
        self.assertEqual(r_yu.natural_zh, "开，闭")

    def test_post_verbal_relators_yu_yi_cong_you_zhi_zai_loc(self) -> None:
        r_kun = compile_chinese_sentence("鲲游于溟。")
        self.assertTrue(r_kun.ok, r_kun.diagnostics)
        self.assertIsNotNone(r_kun.expr)
        self.assertEqual(r_kun.status, "UNDECIDED_UNMAPPED_YET")
        self.assertIn("鲲", r_kun.unmapped_glyphs)
        self.assertEqual(role_dict(r_kun.expr)["domain"].label, "溟")
        self.assertEqual(meta_dict(r_kun.expr).get("post_relator"), "于")
        self.assertEqual(r_kun.natural_zh, "鲲游于溟")

        cases = (
            ("源于此。", "domain", "此", "于", "源于此"),
            ("行以理。", "means", "理", "以", "行以理"),
            ("行从道。", "src", "道", "从", "行从道"),
            ("出由源。", "src", "源", "由", "出由源"),
            ("行至道。", "dst", "道", "至", "行至道"),
            ("生在@境道。", "domain", "道", "在@境", "生在@境道"),
        )
        for sent, role_key, target_label, post_rel, expected_nat in cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                rd = role_dict(res.expr)
                self.assertIn(role_key, rd)
                self.assertEqual(rd[role_key].label, target_label)
                self.assertEqual(meta_dict(res.expr).get("post_relator"), post_rel)
                self.assertEqual(res.natural_zh, expected_nat)

    def test_clause_end_particles_preserve_operator_kind_and_roundtrip(self) -> None:
        cases = (
            ("止，以久也。", OperatorKind.DEF_EQ, "也", "止，久也"),
            ("止戈为武也。", OperatorKind.DEF_EQ, "也", "止戈为武也"),
            ("以表概全，自盲也。", OperatorKind.DEF_EQ, "也", "以表概全，自盲也"),
            ("以表概全也。", OperatorKind.QUOTIENT, "也", "以表概全也"),
            ("甲观乙矣。", OperatorKind.OBSERVE, "矣", "甲观乙矣"),
            ("有焉。", OperatorKind.VERB_ACTION, "焉", "有焉"),
        )
        for sent, expected_kind, expected_end, expected_nat in cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.kind, expected_kind)
                self.assertEqual(meta_dict(res.expr).get("particle_end"), expected_end)
                self.assertEqual(res.natural_zh, expected_nat)

        r_quot_pair = compile_chinese_sentence("以表概全，自盲也。")
        self.assertEqual(r_quot_pair.expr.args[0].kind, OperatorKind.QUOTIENT)

    def test_particle_assess_mid_clause_composes_without_erasure(self) -> None:
        cases = (
            ("甲乃观乙。", "connective", "乃"),
            ("甲故观乙。", "connective", "故"),
            ("甲虽小。", "assess_particle", "虽"),
            ("因道生。", "connective", "因"),
            ("此诚道也。", "copula", "诚"),
            ("此乃道也。", "copula", "乃"),
            ("虽小而大。", "connective", "而"),
        )
        for sent, meta_key, meta_val in cases:
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertFalse(res.has_open_locus)
                self.assertIsNotNone(res.expr)
                self.assertEqual(meta_dict(res.expr).get(meta_key), meta_val)

        r_ran_er = compile_chinese_sentence("然而观之。")
        self.assertTrue(r_ran_er.ok, r_ran_er.diagnostics)
        self.assertFalse(r_ran_er.has_open_locus)
        self.assertIsNotNone(r_ran_er.expr)
        self.assertEqual(r_ran_er.expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(r_ran_er.expr).get("connective"), "而")
        self.assertIn("然", r_ran_er.natural_zh)

        r_ji = compile_chinese_sentence("甲既观乙。")
        self.assertTrue(r_ji.ok, r_ji.diagnostics)
        self.assertFalse(r_ji.has_open_locus)
        self.assertIsNotNone(r_ji.expr)
        self.assertEqual(r_ji.expr.taint.stratum, Stratum.S2)
        self.assertEqual(meta_dict(r_ji.expr).get("aspect"), "既")

        r_ji_fw1 = compile_chinese_sentence("若甲既观乙，则常@恒稳。")
        self.assertFalse(r_ji_fw1.ok)
        self.assertTrue(
            any(d.code == "E-FW1-ETERNAL-PROMOTION" for d in r_ji_fw1.diagnostics),
            r_ji_fw1.diagnostics,
        )

    def test_wei_fw2_s1_vs_s3_isolation_and_bare_dang_wei_guard(self) -> None:
        r_s1 = compile_chinese_sentence("止戈为武。")
        self.assertTrue(r_s1.ok, r_s1.diagnostics)
        self.assertIsNotNone(r_s1.expr)
        self.assertEqual(r_s1.expr.kind, OperatorKind.DEF_EQ)
        self.assertEqual(r_s1.expr.taint.stratum, Stratum.S1)
        self.assertEqual(r_s1.natural_zh, "止戈为武")

        for s3_sent, offer in (("为了生。", "fw2:为了"), ("应为义。", "fw2:应为"), ("为@愿生。", "fw2:为@愿")):
            with self.subTest(s3_sentence=s3_sent):
                res = compile_chinese_sentence(s3_sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.taint.stratum, Stratum.S3)
                self.assertEqual(res.expr.lean_anchors, ())
                self.assertIn(offer, res.expr.taint.offers)

        for smuggle in ("律推为了生。", "律推应为义。", "律推为@愿生。"):
            with self.subTest(smuggle=smuggle):
                res = compile_chinese_sentence(smuggle)
                self.assertFalse(res.ok)
                self.assertEqual(res.status, "REJECTED_FW2")
                self.assertTrue(
                    any(d.code == "E-FW2-SMUGGLE" for d in res.diagnostics),
                    res.diagnostics,
                )

        for bare in ("当为。", "律当为之。"):
            with self.subTest(bare_dang_wei=bare):
                res = compile_chinese_sentence(bare)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertEqual(res.status, "UNDECIDED_UNMAPPED_YET")
                self.assertTrue(res.has_open_locus)
                self.assertFalse(res.kernel_admissible)
                self.assertTrue(
                    any(p.get("diagnostic_code") == "OPEN-LOCUS-MULTI-FIBER" for p in res.open_locus_prompts),
                    res.open_locus_prompts,
                )


if __name__ == "__main__":
    unittest.main()
