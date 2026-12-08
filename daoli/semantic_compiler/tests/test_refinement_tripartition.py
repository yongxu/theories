"""Unit tests for ``daoli.semantic_compiler.refinement`` and compiler/evaluator hooks (`WFB1` Phase 1A).

Runs cleanly under:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s daoli/semantic_compiler/tests -v

Pure Python 3.11+ stdlib only; ZERO bare ``assert`` statements, ZERO ``float`` literals.
"""

from __future__ import annotations

import ast
import unittest
from fractions import Fraction
from pathlib import Path

from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION, meta_dict
from daoli.semantic_compiler.evaluator import (
    VerdictKind,
    ablate_sentence_premises,
    judge_sentence_in_situation,
)
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.refinement import (
    ClauseSpec,
    ComposedExpression,
    ExpressionFate,
    GuidanceInput,
    GuidanceKind,
    PartitionBucket,
    ScopeGuard,
    SituationCondition,
    SituationModel,
    SituationWorld,
    analyze_tri_partition,
    load_default_basis_table,
    parse_wen_expression,
    resolve_guidance,
    validate_and_load_basis_table,
)
from daoli.semantic_compiler.situation import build_five_domain_situations

_PKG_ROOT: Path = Path(__file__).resolve().parents[1]


class TestRefinementStaticHygiene(unittest.TestCase):
    """Ensure -O safety (zero assert) and exact arithmetic (zero float literals)."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        targets = (
            _PKG_ROOT / "refinement.py",
            Path(__file__).resolve(),
        )
        assert_hits: list[str] = []
        float_hits: list[str] = []
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{path.name}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{path.name}:{node.lineno}")
        self.assertEqual(assert_hits, [])
        self.assertEqual(float_hits, [])

    def test_float_rejected_at_runtime(self) -> None:
        with self.assertRaises(TypeError):
            SituationCondition.eq("x", float("1.5"))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            SituationCondition.bounds("x", min_val=float("0.5"))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            SituationWorld("w_bad", {"x": float("2.25")}, "FAIL")


class TestSituationConditionLattice(unittest.TestCase):
    """Verify lattice meet (⊓), narrowing (⊑), exact Fraction bounds, and bottom (⊥)."""

    def test_lattice_meet_refines_and_bottom(self) -> None:
        top = SituationCondition.top()
        c_rail = SituationCondition.eq("grasped_object", "handrail")
        c_blocked = SituationCondition.eq("motion_freedom", "blocked")
        c_free = SituationCondition.eq("motion_freedom", "free")

        both = c_rail.meet(c_blocked)
        self.assertFalse(both.is_bottom)
        self.assertTrue(both.refines(c_rail))
        self.assertTrue(both.refines(c_blocked))
        self.assertTrue(both.refines(top))
        self.assertFalse(c_rail.refines(both))

        self.assertEqual(both.constraints, (c_blocked & c_rail).constraints)
        self.assertEqual(both.constraints, (both & both).constraints)

        bot = c_blocked & c_free
        self.assertTrue(bot.is_bottom)
        self.assertTrue(bot.refines(c_rail))
        self.assertFalse(c_rail.refines(bot))
        self.assertTrue((bot & top).is_bottom)

    def test_exact_fraction_and_integer_bounds_narrowing(self) -> None:
        b1 = SituationCondition.bounds("ratio", min_val=Fraction(1, 3), max_val=Fraction(4, 5))
        b2 = SituationCondition.bounds("ratio", min_val=Fraction(1, 2), max_val=1)
        narrowed = b1 & b2
        self.assertFalse(narrowed.is_bottom)
        self.assertTrue(narrowed.refines(b1))
        self.assertTrue(narrowed.refines(b2))
        self.assertTrue(narrowed.matches({"ratio": Fraction(3, 5)}))
        self.assertFalse(narrowed.matches({"ratio": Fraction(2, 5)}))

        conflict = narrowed & SituationCondition.bounds("ratio", max_val=Fraction(1, 4))
        self.assertTrue(conflict.is_bottom)


class TestScopeGuardAndTriPartition(unittest.TestCase):
    """Verify ScopeGuard shift invalidation, emergent splits, guidance, and Rule 2."""

    def test_scope_guard_situation_shift_invalidation(self) -> None:
        sigma_isolated = SituationModel(
            situation_id="lake_a_isolated",
            domain="fishery",
            worlds=(
                SituationWorld("w1", {"harvest_rate": "moderate", "downstream_mussel_bed": 0}, "VIABLE"),
                SituationWorld("w2", {"harvest_rate": "moderate", "downstream_mussel_bed": 100}, "VIABLE"),
            ),
        )
        sigma_coupled = SituationModel(
            situation_id="lake_b_coupled",
            domain="fishery",
            worlds=(
                SituationWorld("w1", {"harvest_rate": "moderate", "downstream_mussel_bed": 80}, "VIABLE"),
                SituationWorld("w2", {"harvest_rate": "moderate", "downstream_mussel_bed": 60}, "COLLAPSE"),
            ),
        )
        guard = ScopeGuard(sigma_isolated, SituationCondition.eq("harvest_rate", "moderate"))
        rec = guard.register_omission("downstream_mussel_bed", is_required_frame_slot=True)
        self.assertIs(rec.status, PartitionBucket.SAFELY_OMITTED)

        elevated = guard.transition_situation(sigma_coupled)
        self.assertEqual(len(elevated), 1)
        self.assertEqual(elevated[0].slot_name, "downstream_mussel_bed")
        self.assertIs(elevated[0].elevated_from, PartitionBucket.SAFELY_OMITTED)
        self.assertIs(elevated[0].status, PartitionBucket.NEEDS_GUIDANCE)
        self.assertIn("SITUATION_SHIFT", elevated[0].invalidation_reason)

    def test_emergent_compositional_split_detected(self) -> None:
        sit = SituationModel(
            situation_id="two_boat_coupled",
            domain="fishery",
            worlds=(
                SituationWorld("b_hi", {"boat_a_rate": "safe_a", "boat_b_rate": "safe_b", "lake_renewal_regime": "high_inflow"}, "VIABLE"),
                SituationWorld("b_lo", {"boat_a_rate": "safe_a", "boat_b_rate": "safe_b", "lake_renewal_regime": "low_inflow"}, "COLLAPSE"),
                SituationWorld("solo_a", {"boat_a_rate": "safe_a", "boat_b_rate": "off", "lake_renewal_regime": "low_inflow"}, "VIABLE"),
                SituationWorld("solo_b", {"boat_a_rate": "off", "boat_b_rate": "safe_b", "lake_renewal_regime": "low_inflow"}, "VIABLE"),
            ),
        )
        cl_a = ClauseSpec(
            clause_id="c_a",
            raw_text="甲舟节取",
            condition=SituationCondition.eq("boat_a_rate", "safe_a"),
            local_frame_condition=SituationCondition.eq("boat_a_rate", "safe_a") & SituationCondition.eq("boat_b_rate", "off"),
        )
        cl_b = ClauseSpec(
            clause_id="c_b",
            raw_text="乙舟节取",
            condition=SituationCondition.eq("boat_b_rate", "safe_b"),
            local_frame_condition=SituationCondition.eq("boat_b_rate", "safe_b") & SituationCondition.eq("boat_a_rate", "off"),
        )
        expr = ComposedExpression(expr_id="two_boats", raw_text="甲舟节取合乙舟节取", clauses=(cl_a, cl_b))
        res = analyze_tri_partition(expr, sit)
        self.assertTrue(res.emergent_compositional_split)
        self.assertIs(res.fate, ExpressionFate.NEEDS_GUIDANCE)
        self.assertIn("lake_renewal_regime", {i.slot_or_token for i in res.needs_guidance})

    def test_monotone_guidance_resolution_and_conflict_bottom(self) -> None:
        sit = SituationModel(
            situation_id="grasp_mixed",
            domain="physical_contact",
            worlds=(
                SituationWorld("rail_blk", {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "calm"}, "STABLE"),
                SituationWorld("rail_gale", {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "gale"}, "STABLE"),
                SituationWorld("bird_blk", {"grasped_object": "chick", "motion_freedom": "blocked", "ambient_wind": "calm"}, "HARMED"),
            ),
        )
        expr = parse_wen_expression("抓则稳", expr_id="zhua_ze_wen")
        expr = ComposedExpression(
            expr_id=expr.expr_id,
            raw_text=expr.raw_text,
            clauses=expr.clauses,
            omitted_candidates=expr.omitted_candidates + ("ambient_wind",),
            explicit_condition=expr.explicit_condition,
        )
        prior = analyze_tri_partition(expr, sit)
        self.assertIs(prior.fate, ExpressionFate.NEEDS_GUIDANCE)

        report = resolve_guidance(
            expr,
            sit,
            (
                GuidanceInput("grasped_object", refinement=SituationCondition.eq("grasped_object", "handrail")),
                GuidanceInput("motion_freedom", refinement=SituationCondition.eq("motion_freedom", "blocked")),
            ),
        )
        self.assertTrue(report.monotone_narrowing_verified)
        self.assertIs(report.resolved_partition.fate, ExpressionFate.INTACT)
        self.assertEqual(report.resolved_partition.certification, OVERALL_CERTIFICATION)
        self.assertEqual({i.slot_or_token for i in report.resolved_partition.preserved}, {"grasped_object", "motion_freedom"})
        self.assertEqual({i.slot_or_token for i in report.resolved_partition.safely_omitted}, {"ambient_wind"})

        # Conflicting guidance triggers CONFLICT_BOTTOM
        narrowed_expr = ComposedExpression(
            expr_id=expr.expr_id,
            raw_text=expr.raw_text,
            clauses=expr.clauses,
            omitted_candidates=expr.omitted_candidates,
            explicit_condition=report.resolved_partition.composed_condition,
        )
        bad_report = resolve_guidance(
            narrowed_expr,
            sit,
            (
                GuidanceInput("grasped_object", refinement=SituationCondition.eq("grasped_object", "chick")),
            ),
        )
        self.assertIs(bad_report.resolved_partition.fate, ExpressionFate.CONFLICT_BOTTOM)
        self.assertTrue(bad_report.resolved_partition.conflict_bottom)

    def test_rule2_and_basis_table_validation(self) -> None:
        bt = load_default_basis_table()
        self.assertEqual(len(bt.primitives), 34)
        self.assertIn("如", bt.unmapped_yet)
        self.assertEqual(bt.primitives["愿"]["lean_anchors"], [])
        self.assertEqual(bt.primitives["读"]["lean_anchors"], [])

        expr_ru = parse_wen_expression("如是观之", expr_id="ru_test", basis_table=bt)
        sit = SituationModel("s_ru", "epistemic", (SituationWorld("w1", {"observed_channel": "ok"}, "OK"),))
        res_ru = analyze_tri_partition(expr_ru, sit)
        self.assertIs(res_ru.fate, ExpressionFate.OPEN_LOCUS)
        self.assertTrue(res_ru.has_open_locus)
        self.assertIn("unmapped_yet:如", {i.slot_or_token for i in res_ru.needs_guidance})

        # Reject dead character and S3 anchor smuggling
        bad_dead = dict(bt.raw_payload, unmapped_yet=[{"glyph": "如", "status": "dead_character"}])
        with self.assertRaises(ValueError):
            validate_and_load_basis_table(bad_dead)

        bad_prims = [dict(p) for p in bt.raw_payload["primitives"]]
        for p in bad_prims:
            if p["glyph"] == "愿":
                p["lean_anchors"] = ["Smuggled.Anchor"]
        with self.assertRaises(ValueError):
            validate_and_load_basis_table(dict(bt.raw_payload, primitives=bad_prims))


class TestCompilerAndEvaluatorRefinementHooks(unittest.TestCase):
    """Verify parser.py and evaluator.py emit NeedsGuidance on underspecified clauses."""

    def test_parser_emits_needs_guidance_for_zhua_ze_wen_never_intact(self) -> None:
        res = compile_chinese_sentence("抓则稳。")
        self.assertTrue(res.ok, res.diagnostics)
        self.assertEqual(res.status, "NEEDS_GUIDANCE")
        self.assertFalse(res.kernel_admissible)
        self.assertTrue(res.has_open_locus)
        self.assertIsNotNone(res.expr)
        if res.expr is not None:
            self.assertEqual(meta_dict(res.expr).get("fate"), "NEEDS_GUIDANCE")
        slot_names = {s["slot"] for s in res.needs_guidance_slots}
        self.assertEqual(slot_names, {"grasped_object", "motion_freedom"})
        prompt_slots = {p.get("slot") for p in res.open_locus_prompts}
        self.assertTrue({"grasped_object", "motion_freedom"} <= prompt_slots)

    def test_parser_keeps_framed_grasp_and_push_admissible(self) -> None:
        for sent in ("急抓栏杆，则稳。", "抓扶手，则稳。", "外推则坠。"):
            with self.subTest(sentence=sent):
                res = compile_chinese_sentence(sent)
                self.assertTrue(res.ok, res.diagnostics)
                self.assertTrue(res.kernel_admissible)
                self.assertFalse(res.has_open_locus)
                self.assertEqual(res.needs_guidance_slots, ())

    def test_evaluator_judge_and_ablate_emit_tri_partition(self) -> None:
        sits = build_five_domain_situations()
        sit, bind = sits["physical_grasp_handrail_vs_bird"]

        j_bare = judge_sentence_in_situation("抓则稳。", sit, bind)
        self.assertIs(j_bare.verdict, VerdictKind.UNDECIDED)
        self.assertEqual(j_bare.overall_certification, OVERALL_CERTIFICATION)
        self.assertEqual(
            j_bare.missing_premises,
            ("needs_guidance:抓.grasped_object", "needs_guidance:抓.motion_freedom"),
        )
        self.assertIsNotNone(j_bare.witness)
        if j_bare.witness is not None:
            self.assertEqual(j_bare.witness.get("fate"), "NEEDS_GUIDANCE")

        j_framed = judge_sentence_in_situation("抓扶手，则稳。", sit, bind)
        self.assertIs(j_framed.verdict, VerdictKind.HOLD_WITHIN_WINDOW)

        abl_bare = ablate_sentence_premises("抓则稳。", sit, bind)
        self.assertIn("tri_partition", abl_bare)
        tp_bare = abl_bare["tri_partition"]
        self.assertEqual(tp_bare["fate"], "NEEDS_GUIDANCE")
        self.assertEqual(tp_bare["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(
            {item["slot"] for item in tp_bare["needs_guidance"]},
            {"grasped_object", "motion_freedom"},
        )

        ai_sit, ai_bind = sits["ai_self_sealing"]
        abl_ai = ablate_sentence_premises("仅指其表而不察其底。", ai_sit, ai_bind)
        self.assertIn("tri_partition", abl_ai)
        tp_ai = abl_ai["tri_partition"]
        self.assertEqual(tp_ai["fate"], "INTACT")
        self.assertTrue(tp_ai["preserved"] or tp_ai["safely_omitted"])


if __name__ == "__main__":
    unittest.main()
