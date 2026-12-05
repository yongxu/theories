"""Adversarial red-team & convergence test suite for `daoli.semantic_compiler` (`PRC8`).

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO `assert` statements, ZERO `float` literals).
Verifies:
  1. Anti-hardcoding generalization across unseen natural Chinese sentences
  2. Embodied verb separation across `指` / `拿` / `放` / `抓` / `锁` / `断`
  3. 3-domain cross-situation judgment + missing-observation handling + premise ablation
  4. Genuine transformation reductions with zero decorative AST shell tags
  5. Firewall 1 (`验 ⊭`), Firewall 2 (`独 ⊭`), `U`-isolation, `当` split, pluralism, Rule 2
  6. `daoli.target_b` bridge lowering and witness verification
  7. Static AST hygiene audit across all `.py` files under `daoli/semantic_compiler/`
"""
from __future__ import annotations

import ast
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from typing import Any

import daoli.semantic_compiler as sc
from daoli.semantic_compiler.algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_carrier,
    make_implies,
    make_not,
    make_pred,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from daoli.semantic_compiler.bridge_target_b import export_to_target_b_claim
from daoli.semantic_compiler.embodied_verbs import VerbAxis, get_verb_spec, make_verb_expr
from daoli.semantic_compiler.evaluator import (
    SituationalJudgment,
    VerdictKind,
    ablate_sentence_premises,
    compare_verb_interventions,
    judge_sentence_in_situation,
)
from daoli.semantic_compiler.parser import ParseResult, compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    Situation,
    SituationBinding,
    WorldState,
    apply_embodied_verb,
    build_demo_situations,
)


def _walk_expr(expr: SemExpr) -> list[SemExpr]:
    """Depth-first traversal over `args` and `roles` without revisiting identical nodes."""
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


def _make_clean_test_state() -> WorldState:
    """Return a clean initial state with no fallback handle pre-held."""
    return WorldState(
        state_id="probe_s0",
        reserve=Fraction(8, 1),
        floor=Fraction(2, 1),
        inflow=Fraction(3, 1),
        freedom_deg=3,
        handles_held=frozenset(),
        revocable=True,
        obs_signature="NOMINAL_GREEN",
        bottom_healthy=True,
        external_channels_open=True,
        self_replay_only=False,
        perspectives=(("agent", "gate", True),),
        role_fulfillments=(("护轨", True),),
    )


class TestAntiHardcodingGeneralization(unittest.TestCase):
    """Unseen natural Chinese sentences compiled compositionally without templates."""

    def test_unseen_sentences_compile_cleanly_and_judge(self) -> None:
        situations = build_demo_situations()
        phys_sit, phys_bind = situations["physical_healthy"]
        ai_sit, ai_bind = situations["ai_healthy"]
        inst_sit, inst_bind = situations["institution_healthy"]

        cases: tuple[tuple[str, OperatorKind, Situation, SituationBinding], ...] = (
            ("凡强锁其门而绝外补者，必枯其源。", OperatorKind.QUANT, phys_sit, phys_bind),
            ("指而不抓，则留余量。", OperatorKind.IMPLIES, phys_sit, phys_bind),
            ("以伪名为真底，则自盲。", OperatorKind.IMPLIES, ai_sit, ai_bind),
            ("父父，子子。", OperatorKind.AND, inst_sit, inst_bind),
            ("不以喜动，不以悲退。", OperatorKind.AND, inst_sit, inst_bind),
            ("使新系统不闭外察。", OperatorKind.DO_INTERVENE, ai_sit, ai_bind),
            ("余者，进退之裕也。", OperatorKind.DEF_EQ, phys_sit, phys_bind),
            ("拿而放之，亦可撤。", OperatorKind.AND, phys_sit, phys_bind),
            ("若外察不闭，则自校不盲。", OperatorKind.IMPLIES, ai_sit, ai_bind),
        )
        self.assertGreaterEqual(len(cases), 8)

        for sentence, expected_kind, sit, bind in cases:
            with self.subTest(sentence=sentence):
                res: ParseResult = compile_chinese_sentence(sentence)
                self.assertTrue(res.ok, f"Failed on {sentence}: {res.diagnostics}")
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.kind, expected_kind)
                self.assertEqual(res.unmapped_glyphs, ())
                self.assertNotIn("[", res.natural_zh)
                self.assertNotIn("]", res.natural_zh)
                self.assertTrue(len(res.natural_zh) > 0)

                judgment = judge_sentence_in_situation(res.expr, sit, bind)
                self.assertIsInstance(judgment, SituationalJudgment)
                self.assertEqual(judgment.overall_certification, OVERALL_CERTIFICATION)
                self.assertNotEqual(judgment.verdict, VerdictKind.FIREWALL_BLOCKED)

    def test_universal_lock_depletion_structure_and_verdict(self) -> None:
        res = compile_chinese_sentence("凡强锁其门而绝外补者，必枯其源。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        nodes = _walk_expr(res.expr)
        kinds = {n.kind for n in nodes}
        self.assertIn(OperatorKind.QUANT, kinds)
        self.assertIn(OperatorKind.IMPLIES, kinds)
        self.assertIn(OperatorKind.DO_INTERVENE, kinds)
        for _, (sit, bind) in build_demo_situations().items():
            verdict = judge_sentence_in_situation(res.expr, sit, bind)
            self.assertEqual(verdict.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
            self.assertEqual(verdict.overall_certification, OVERALL_CERTIFICATION)


class TestEmbodiedVerbSeparation(unittest.TestCase):
    """Verify operational separation of `指` vs `拿`/`放` vs `抓`/`锁`/`断`."""

    def test_three_axes_on_identical_world_state(self) -> None:
        s0 = _make_clean_test_state()

        # 1. `指` (INDEX_NON_INTRUSIVE): zero freedom/handle/inflow/revocability mutation
        s_zhi = apply_embodied_verb(s0, "指", "agent", "底")
        self.assertEqual(s_zhi.freedom_deg, s0.freedom_deg)
        self.assertEqual(s_zhi.handles_held, s0.handles_held)
        self.assertEqual(s_zhi.inflow, s0.inflow)
        self.assertEqual(s_zhi.revocable, s0.revocable)
        self.assertEqual(s_zhi.external_channels_open, s0.external_channels_open)
        self.assertIn(("agent", "底", True), s_zhi.perspectives)

        # 2. `拿` then `放` (BOUNDARY_HANDLE): acquire handle revocably, then release & preserve freedom
        s_na = apply_embodied_verb(s0, "拿", "agent", "gate")
        self.assertIn("gate", s_na.handles_held)
        self.assertEqual(s_na.freedom_deg, s0.freedom_deg)
        self.assertEqual(s_na.inflow, s0.inflow)
        self.assertTrue(s_na.revocable)

        s_fang = apply_embodied_verb(s_na, "放", "agent", "gate")
        self.assertNotIn("gate", s_fang.handles_held)
        self.assertTrue(s_fang.revocable)
        self.assertGreaterEqual(s_fang.freedom_deg, s0.freedom_deg)

        # 3. `抓` / `锁` / `断` (FREEDOM_COUPLING): freedom drop, inflow cut, non-revocable lock
        s_zhua = apply_embodied_verb(s0, "抓", "agent", "gate")
        self.assertLess(s_zhua.freedom_deg, s0.freedom_deg)
        self.assertEqual(s_zhua.freedom_deg, s0.freedom_deg - 1)
        self.assertFalse(s_zhua.revocable)

        for severe in ("锁", "断"):
            with self.subTest(verb=severe):
                s_sev = apply_embodied_verb(s0, severe, "agent", "gate")
                self.assertEqual(s_sev.freedom_deg, s0.freedom_deg - 1)
                self.assertEqual(s_sev.inflow, Fraction(0, 1))
                self.assertFalse(s_sev.external_channels_open)
                self.assertFalse(s_sev.revocable)

    def test_verb_specs_and_compare_verb_interventions(self) -> None:
        self.assertEqual(get_verb_spec("指").axis, VerbAxis.INDEX_NON_INTRUSIVE)
        self.assertEqual(get_verb_spec("拿").axis, VerbAxis.BOUNDARY_HANDLE)
        self.assertEqual(get_verb_spec("放").axis, VerbAxis.BOUNDARY_HANDLE)
        self.assertEqual(get_verb_spec("抓").axis, VerbAxis.FREEDOM_COUPLING)
        self.assertEqual(get_verb_spec("锁").axis, VerbAxis.FREEDOM_COUPLING)
        self.assertEqual(get_verb_spec("断").axis, VerbAxis.FREEDOM_COUPLING)

        situations = build_demo_situations()
        for key in ("physical_healthy", "ai_healthy"):
            sit, bind = situations[key]
            report = compare_verb_interventions(sit, bind, verbs=("指", "拿", "抓", "放", "锁", "断"))
            self.assertEqual(report["situation"], sit.name)
            self.assertEqual(report["overall_certification"], OVERALL_CERTIFICATION)
            iv = report["interventions"]
            self.assertEqual(iv["指"]["freedom_delta"], 0)
            self.assertEqual(iv["指"]["handles_added"], ())
            self.assertTrue(iv["指"]["revocable_after"])
            self.assertEqual(iv["拿"]["freedom_delta"], 0)
            self.assertTrue(iv["拿"]["revocable_after"])
            self.assertIn(bind.active_target, iv["拿"]["handles_after"])
            self.assertEqual(iv["抓"]["freedom_delta"], -1)
            self.assertGreaterEqual(iv["放"]["freedom_delta"], 1)
            self.assertTrue(iv["放"]["revocable_after"])
            self.assertEqual(iv["锁"]["inflow_after"], Fraction(0, 1))
            self.assertFalse(iv["锁"]["external_channels_open_after"])
            self.assertFalse(iv["锁"]["revocable_after"])
            self.assertEqual(iv["断"]["inflow_after"], Fraction(0, 1))
            self.assertFalse(iv["断"]["external_channels_open_after"])
            self.assertFalse(iv["断"]["revocable_after"])


class TestThreeDomainSituationalJudgments(unittest.TestCase):
    """Cross-domain judgments, missing observation undecided verdicts, and premise ablation."""

    def test_same_sentences_across_all_six_demo_situations(self) -> None:
        situations = build_demo_situations()
        expected_names = {
            "physical_healthy",
            "physical_depleting",
            "ai_healthy",
            "ai_self_sealing",
            "institution_healthy",
            "institution_goodhart",
        }
        self.assertEqual(set(situations.keys()), expected_names)

        quotient_expr = compile_chinese_sentence("以小概全，表同底同。").expr
        channel_expr = compile_chinese_sentence("外察不闭，底可守。").expr
        role_expr = compile_chinese_sentence("君君，臣臣。").expr
        self.assertIsNotNone(quotient_expr)
        self.assertIsNotNone(channel_expr)
        self.assertIsNotNone(role_expr)

        healthy_keys = ("physical_healthy", "ai_healthy", "institution_healthy")
        pathological_keys = ("physical_depleting", "ai_self_sealing", "institution_goodhart")

        for k in healthy_keys:
            sit, bind = situations[k]
            q_res = judge_sentence_in_situation(quotient_expr, sit, bind)
            c_res = judge_sentence_in_situation(channel_expr, sit, bind)
            self.assertEqual(q_res.verdict, VerdictKind.HOLD_WITHIN_WINDOW, k)
            self.assertEqual(c_res.verdict, VerdictKind.HOLD_WITHIN_WINDOW, k)
            self.assertEqual(q_res.overall_certification, OVERALL_CERTIFICATION)
            self.assertEqual(c_res.overall_certification, OVERALL_CERTIFICATION)

        for k in pathological_keys:
            sit, bind = situations[k]
            q_res = judge_sentence_in_situation(quotient_expr, sit, bind)
            c_res = judge_sentence_in_situation(channel_expr, sit, bind)
            self.assertEqual(q_res.verdict, VerdictKind.REFUTED, k)
            self.assertIsNotNone(q_res.witness, k)
            self.assertEqual(c_res.verdict, VerdictKind.REFUTED, k)
            self.assertIsNotNone(c_res.witness, k)
            self.assertEqual(q_res.overall_certification, OVERALL_CERTIFICATION)
            self.assertEqual(c_res.overall_certification, OVERALL_CERTIFICATION)

        # Role unfolding specializes cleanly to institutional vs non-institutional situations
        inst_h_res = judge_sentence_in_situation(role_expr, *situations["institution_healthy"])
        inst_g_res = judge_sentence_in_situation(role_expr, *situations["institution_goodhart"])
        ai_h_res = judge_sentence_in_situation(role_expr, *situations["ai_healthy"])
        self.assertEqual(inst_h_res.verdict, VerdictKind.HOLD_WITHIN_WINDOW)
        self.assertEqual(inst_g_res.verdict, VerdictKind.REFUTED)
        self.assertEqual(ai_h_res.verdict, VerdictKind.UNDECIDED)
        self.assertTrue(len(ai_h_res.missing_premises) > 0)

    def test_missing_observations_yield_undecided(self) -> None:
        situations = build_demo_situations()
        sit, bind = situations["ai_self_sealing"]
        blind_sit = replace(sit, missing_observations=("bottom",))

        for sent in ("表同底同。", "仅指其表而不察其底。"):
            with self.subTest(sent=sent):
                res = judge_sentence_in_situation(sent, blind_sit, bind)
                self.assertEqual(res.verdict, VerdictKind.UNDECIDED)
                self.assertIn("missing_observable:bottom", res.missing_premises)
                self.assertEqual(res.overall_certification, OVERALL_CERTIFICATION)

    def test_ablate_sentence_premises(self) -> None:
        situations = build_demo_situations()
        sit, bind = situations["physical_depleting"]
        ablation = ablate_sentence_premises("仅指其表而不察其底。", sit, bind)
        self.assertEqual(ablation["situation"], "physical_depleting")
        self.assertEqual(ablation["baseline_verdict"], VerdictKind.REFUTED.value)
        self.assertEqual(ablation["overall_certification"], OVERALL_CERTIFICATION)
        self.assertIn("conjunct[1]:NOT", ablation["essential_premises"])
        self.assertIn("observable:bottom", ablation["essential_premises"])
        self.assertIn("conjunct[0]:OBSERVE", ablation["redundant_premises"])


class TestTransformationReductions(unittest.TestCase):
    """Verify real semantic operator reductions with zero decorative shell tags."""

    def test_no_decorative_shell_operator_kinds(self) -> None:
        names = {op.name for op in OperatorKind}
        forbidden_shells = {
            "DIST_CROSS",
            "DistCross",
            "PUTATIVE",
            "CAUSATIVE",
            "NOMINALIZE",
            "NOUN_VERB",
            "REDUP",
            "RHETORICAL_TAG",
        }
        self.assertEqual(names & forbidden_shells, set())

    def test_putative_perspective_separates_internal_from_ground(self) -> None:
        res = compile_chinese_sentence("老吾老，以及人之老。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.kind, OperatorKind.AND)
        persp_nodes = [n for n in _walk_expr(res.expr) if n.kind is OperatorKind.PERSPECTIVE]
        self.assertEqual(len(persp_nodes), 1)
        p = persp_nodes[0]
        self.assertEqual(meta_dict(p).get("transformation"), "putative")
        rd = role_dict(p)
        self.assertIn("agent", rd)
        self.assertIn("target", rd)
        self.assertIn("view", rd)
        bindings = {meta_dict(arg).get("ground_binding") for arg in p.args}
        self.assertEqual(bindings, {"internal_perspective", "objective_ground"})

    def test_noun_unfold_expands_constitutive_dynamics(self) -> None:
        res = compile_chinese_sentence("君君，臣臣。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.kind, OperatorKind.AND)
        self.assertEqual(len(res.expr.args), 2)
        for arg, role_name in zip(res.expr.args, ("君", "臣")):
            self.assertEqual(arg.kind, OperatorKind.UNFOLD)
            self.assertEqual(meta_dict(arg).get("transformation"), "noun_unfold")
            self.assertEqual(role_dict(arg)["role_norm"].label, role_name)
            rel_nodes = [c for c in arg.args if c.kind is OperatorKind.REL]
            self.assertEqual(len(rel_nodes), 1)
            self.assertEqual(rel_nodes[0].label, f"Dyn({role_name})")

    def test_dist_cross_expands_to_bilinear_and_without_shell(self) -> None:
        res = compile_chinese_sentence("不以物喜，不以己悲。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.kind, OperatorKind.AND)
        self.assertEqual(meta_dict(res.expr).get("transformation"), "dist_cross_expanded")
        self.assertEqual(len(res.expr.args), 4)
        for clause in res.expr.args:
            self.assertEqual(clause.kind, OperatorKind.NOT)
            self.assertEqual(clause.args[0].kind, OperatorKind.PRED)
        all_nodes = _walk_expr(res.expr)
        self.assertFalse(any("DIST" in n.kind.name for n in all_nodes))

    def test_causative_and_redup_fixpoint_reductions(self) -> None:
        for sent, expected_verb in (("使民不争。", "使"), ("断其源。", "断")):
            res = compile_chinese_sentence(sent)
            self.assertTrue(res.ok)
            self.assertIsNotNone(res.expr)
            self.assertEqual(res.expr.kind, OperatorKind.DO_INTERVENE)
            rd = role_dict(res.expr)
            self.assertIn("agent", rd)
            self.assertIn("target", rd)
            self.assertIn("effect", rd)
            self.assertEqual(meta_dict(res.expr).get("verb"), expected_verb)
            self.assertTrue(meta_dict(res.expr).get("causal_pass_through"))

        fp_res = compile_chinese_sentence("生生。")
        self.assertTrue(fp_res.ok)
        self.assertIsNotNone(fp_res.expr)
        self.assertEqual(fp_res.expr.kind, OperatorKind.FIXPOINT)
        self.assertEqual(meta_dict(fp_res.expr).get("fixpoint_kind"), "greatest")
        self.assertEqual(meta_dict(fp_res.expr).get("redup_mode"), "gfp")


class TestFirewallsPluralismAndRule2(unittest.TestCase):
    """Test Firewall 1, Firewall 2, U-isolation, `当` split, pluralism, and Rule 2."""

    def test_firewall_1_overall_certification_and_daokedao(self) -> None:
        res = compile_chinese_sentence("道可道，非常道。")
        self.assertTrue(res.ok)
        self.assertIsNotNone(res.expr)
        self.assertEqual(res.expr.kind, OperatorKind.FW1_WINDOW)
        self.assertEqual(meta_dict(res.expr).get("fw1_principle"), "finite_cannot_certify_eternal")

        win_expr = sc.make_fw1_window(make_carrier("道"), horizon=8)
        self.assertEqual(win_expr.kind, OperatorKind.FW1_WINDOW)
        self.assertEqual(meta_dict(win_expr).get("overall_certification"), OVERALL_CERTIFICATION)

        situations = build_demo_situations()
        for _, (sit, bind) in situations.items():
            judgment = judge_sentence_in_situation(res.expr, sit, bind)
            self.assertEqual(judgment.overall_certification, OVERALL_CERTIFICATION)

    def test_firewall_2_polarity_and_smuggling_blocks(self) -> None:
        situations = build_demo_situations()
        sit, bind = situations["ai_healthy"]

        for smuggle in ("律推义。", "从律推愿。"):
            with self.subTest(smuggle=smuggle):
                res = compile_chinese_sentence(smuggle)
                self.assertFalse(res.ok)
                codes = {d.code for d in res.diagnostics}
                self.assertIn("E-FW2-SMUGGLE", codes)
                self.assertIsNotNone(res.expr)
                ok_fw, flags = polarity_check_fw2(res.expr)
                self.assertFalse(ok_fw)
                self.assertTrue(any("E-FW2-SMUGGLE" in f for f in flags))
                judgment = judge_sentence_in_situation(res.expr, sit, bind)
                self.assertEqual(judgment.verdict, VerdictKind.FIREWALL_BLOCKED)
                self.assertEqual(judgment.overall_certification, OVERALL_CERTIFICATION)

        for meta_denial in ("律不推义。", "非若律则义。"):
            with self.subTest(meta_denial=meta_denial):
                res = compile_chinese_sentence(meta_denial)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                ok_fw, flags = polarity_check_fw2(res.expr)
                self.assertTrue(ok_fw, flags)
                self.assertEqual(flags, ())

    def test_algebra_u_isolation_and_s3_anchor_guards(self) -> None:
        with self.assertRaises(FirewallError) as ctx_u:
            Taint.reading_u().join_checked(Taint.clean_s1())
        self.assertEqual(ctx_u.exception.code, "E-READ-IMPORT")

        with self.assertRaises(FirewallError) as ctx_s3:
            SemExpr(
                kind=OperatorKind.FW2_OFFER,
                label="illegal_offer",
                taint=Taint.s3("o1"),
                lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            )
        self.assertEqual(ctx_s3.exception.code, "E-FW2-SMUGGLE")

        with self.assertRaises(FirewallError) as ctx_u_anc:
            SemExpr(
                kind=OperatorKind.META_QUOTE,
                label="illegal_quote",
                taint=Taint.reading_u(),
                lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            )
        self.assertEqual(ctx_u_anc.exception.code, "E-FW2-SMUGGLE")

        # Direct algebra polarity check
        s1_law = make_carrier("律", taint=Taint.clean_s1())
        s3_ought = make_carrier("义", taint=Taint.s3("ought"))
        pos_imp = make_implies(s1_law, s3_ought)
        ok_pos, errs_pos = polarity_check_fw2(pos_imp)
        self.assertFalse(ok_pos)
        self.assertTrue(any("E-FW2-SMUGGLE" in e for e in errs_pos))

        neg_imp = make_not(pos_imp)
        ok_neg, errs_neg = polarity_check_fw2(neg_imp)
        self.assertTrue(ok_neg, errs_neg)

        # Nested U inside S1 triggers E-READ-IMPORT even if constructed directly
        u_node = SemExpr(kind=OperatorKind.META_QUOTE, label="读引", taint=Taint.reading_u())
        smuggled_u = SemExpr(
            kind=OperatorKind.PRED,
            label="mixed",
            args=(u_node,),
            taint=Taint.clean_s1(),
        )
        ok_u, errs_u = polarity_check_fw2(smuggled_u)
        self.assertFalse(ok_u)
        self.assertTrue(any("E-READ-IMPORT" in e for e in errs_u))

    def test_bare_dang_and_tagged_dang_split(self) -> None:
        bare = compile_chinese_sentence("律当守之。")
        self.assertFalse(bare.ok)
        self.assertIn("E-FW2-DUAL-BARE", {d.code for d in bare.diagnostics})

        for ok_sent, expected_stratum in (
            ("当@即。", Stratum.S1),
            ("表当@即底。", Stratum.S1),
            ("当@今。", Stratum.S1),
            ("若当@今察之，则明。", Stratum.S1),
        ):
            with self.subTest(sent=ok_sent):
                res = compile_chinese_sentence(ok_sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.taint.stratum, expected_stratum)

        deontic_atom = compile_chinese_sentence("当@应。")
        self.assertTrue(deontic_atom.ok)
        self.assertIsNotNone(deontic_atom.expr)
        self.assertEqual(deontic_atom.expr.taint.stratum, Stratum.S3)

        deontic_entailed = compile_chinese_sentence("律则当@应义。")
        self.assertFalse(deontic_entailed.ok)
        self.assertIn("E-FW2-SMUGGLE", {d.code for d in deontic_entailed.diagnostics})

        combined_smuggle = make_implies(make_carrier("律"), deontic_atom.expr)
        ok_fw, errs = polarity_check_fw2(combined_smuggle)
        self.assertFalse(ok_fw)
        self.assertTrue(any("E-FW2-SMUGGLE" in e for e in errs))

    def test_rule2_unmapped_yet_never_dropped(self) -> None:
        situations = build_demo_situations()
        sit, bind = situations["physical_healthy"]

        # Standalone `如` and unseen rare Hanzi `鲲` compile to UNMAPPED_YET and judge UNDECIDED
        for glyph in ("如", "鲲"):
            with self.subTest(glyph=glyph):
                res = compile_chinese_sentence(f"{glyph}。")
                self.assertTrue(res.ok)
                self.assertIsNotNone(res.expr)
                self.assertEqual(res.expr.kind, OperatorKind.UNMAPPED_YET)
                self.assertIn(glyph, res.unmapped_glyphs)
                j = judge_sentence_in_situation(res.expr, sit, bind)
                self.assertEqual(j.verdict, VerdictKind.UNDECIDED)
                self.assertTrue(any("unmapped_yet" in p for p in j.missing_premises))
                self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

        v_expr = make_verb_expr("鲲")
        self.assertEqual(v_expr.kind, OperatorKind.UNMAPPED_YET)
        vj = judge_sentence_in_situation(v_expr, sit, bind)
        self.assertEqual(vj.verdict, VerdictKind.UNDECIDED)

        # Compound sentences preserve UNMAPPED_YET AST nodes & unmapped_glyphs (never deadwood)
        ru_compound = compile_chinese_sentence("如是观之。")
        self.assertTrue(ru_compound.ok)
        self.assertIn("如", ru_compound.unmapped_glyphs)
        self.assertTrue(
            any(n.kind is OperatorKind.UNMAPPED_YET and n.label == "如" for n in _walk_expr(ru_compound.expr))
        )

        kun_compound = compile_chinese_sentence("鲲游于溟。")
        self.assertTrue(kun_compound.ok)
        self.assertEqual(kun_compound.unmapped_glyphs, ("鲲", "游", "溟"))
        unmapped_labels = {
            n.label for n in _walk_expr(kun_compound.expr) if n.kind is OperatorKind.UNMAPPED_YET
        }
        self.assertEqual(unmapped_labels, {"鲲", "游", "溟"})

    def test_classical_pluralism_mozi_vs_zuozhuan(self) -> None:
        mozi = compile_chinese_sentence("止，以久也。", context_school="mozi")
        zuo = compile_chinese_sentence("止戈为武。", context_school="zuozhuan")
        self.assertTrue(mozi.ok)
        self.assertTrue(zuo.ok)
        self.assertIsNotNone(mozi.expr)
        self.assertIsNotNone(zuo.expr)
        self.assertEqual(mozi.expr.kind, OperatorKind.DEF_EQ)
        self.assertEqual(zuo.expr.kind, OperatorKind.DEF_EQ)
        self.assertEqual(mozi.expr.args[0].kind, OperatorKind.VERB_ACTION)
        self.assertEqual(zuo.expr.args[0].kind, OperatorKind.DO_INTERVENE)
        self.assertNotEqual(mozi.clause_structure, zuo.clause_structure)


class TestTargetBBridge(unittest.TestCase):
    """Test lowering compiled Chinese claims into `daoli.target_b` across situations."""

    def test_pathological_vs_healthy_across_schemas(self) -> None:
        situations = build_demo_situations()
        open_future_expr = compile_chinese_sentence("断其源，失退路。").expr
        quotient_expr = compile_chinese_sentence("以表概全，自盲也。").expr
        self.assertIsNotNone(open_future_expr)
        self.assertIsNotNone(quotient_expr)

        for key in ("ai_self_sealing", "physical_depleting", "institution_goodhart"):
            sit, _ = situations[key]
            res = export_to_target_b_claim(open_future_expr, sit)
            self.assertEqual(res["verdict"], "REFUTED", key)
            self.assertIsNotNone(res["witness"], key)
            self.assertEqual(res["overall_certification"], OVERALL_CERTIFICATION)

        for key in ("ai_healthy", "physical_healthy", "institution_healthy"):
            sit, _ = situations[key]
            res_of = export_to_target_b_claim(open_future_expr, sit)
            res_qb = export_to_target_b_claim(quotient_expr, sit)
            self.assertEqual(res_of["verdict"], "WITNESS_FOUND", key)
            self.assertEqual(res_qb["verdict"], "WITNESS_FOUND", key)
            self.assertEqual(res_of["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(res_qb["overall_certification"], OVERALL_CERTIFICATION)

    def test_bridge_blocks_firewall2_violation(self) -> None:
        situations = build_demo_situations()
        sit, _ = situations["ai_healthy"]
        bad = compile_chinese_sentence("律推义。")
        self.assertFalse(bad.ok)
        self.assertIsNotNone(bad.expr)
        res = export_to_target_b_claim(bad.expr, sit)
        self.assertEqual(res["verdict"], "FIREWALL_BLOCKED")
        self.assertEqual(res["exit_code"], 4)
        self.assertEqual(res["overall_certification"], OVERALL_CERTIFICATION)


class TestWave2AuditRegressions(unittest.TestCase):
    """Explicit regression suite for the 4 Wave-2 audited compiler/evaluator bugs."""

    def test_compile_diagnostic_propagates_to_firewall_blocked(self) -> None:
        sit, bind = build_demo_situations()["ai_healthy"]
        j_bare = judge_sentence_in_situation("律当守之。", sit, bind)
        self.assertEqual(j_bare.verdict, VerdictKind.FIREWALL_BLOCKED)
        self.assertTrue(any("E-FW2-DUAL-BARE" in f for f in j_bare.firewall_flags))
        self.assertEqual(j_bare.overall_certification, OVERALL_CERTIFICATION)

    def test_nested_unmapped_yet_propagates_to_undecided(self) -> None:
        sit, bind = build_demo_situations()["physical_healthy"]
        for sent, expected_glyph in (("如是观之。", "如"), ("鲲游于溟。", "鲲")):
            j = judge_sentence_in_situation(sent, sit, bind)
            self.assertEqual(j.verdict, VerdictKind.UNDECIDED, sent)
            self.assertIn(f"unmapped_yet:{expected_glyph}", j.missing_premises)
            self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_negated_antecedent_verb_not_simulated_as_positive(self) -> None:
        situations = build_demo_situations()
        for key in ("physical_healthy", "ai_healthy"):
            sit, bind = situations[key]
            j = judge_sentence_in_situation("若外察不闭，则底可守。", sit, bind)
            self.assertEqual(j.verdict, VerdictKind.HOLD_WITHIN_WINDOW, key)
            self.assertEqual(j.overall_certification, OVERALL_CERTIFICATION)

    def test_compact_missing_bottom_adverb_and_fw1_meta(self) -> None:
        sit, bind = build_demo_situations()["ai_self_sealing"]
        sit_no_bottom = replace(sit, missing_observations=("bottom",))
        j = judge_sentence_in_situation("以小概全，表同底同。", sit_no_bottom, bind)
        self.assertEqual(j.verdict, VerdictKind.UNDECIDED)
        self.assertIn("missing_observable:bottom", j.missing_premises)

        adv = compile_chinese_sentence("拿而放之，亦可撤。")
        self.assertTrue(adv.ok)
        self.assertIn("亦可撤", adv.natural_zh)
        self.assertFalse(adv.natural_zh.endswith("可撤亦"))

        fw1 = compile_chinese_sentence("道可道，非常道。")
        self.assertTrue(fw1.ok)
        self.assertIsNotNone(fw1.expr)
        self.assertEqual(meta_dict(fw1.expr).get("overall_certification"), OVERALL_CERTIFICATION)


class TestStaticASTHygieneAudit(unittest.TestCase):
    """Static AST audit across all `.py` files under `daoli/semantic_compiler/`."""

    def test_zero_asserts_and_zero_float_literals(self) -> None:
        pkg_root = Path(sc.__file__).resolve().parent
        py_files = sorted(pkg_root.rglob("*.py"))
        self.assertGreater(len(py_files), 0)

        assert_hits: list[str] = []
        float_hits: list[str] = []

        for py_path in py_files:
            source = py_path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(py_path))
            rel = py_path.relative_to(pkg_root)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{rel}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{rel}:{node.lineno}")

        self.assertEqual(assert_hits, [], f"Forbidden assert statements found: {assert_hits}")
        self.assertEqual(float_hits, [], f"Forbidden float literals found: {float_hits}")


if __name__ == "__main__":
    unittest.main()
