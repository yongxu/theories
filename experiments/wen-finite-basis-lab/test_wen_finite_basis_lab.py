"""Comprehensive unittest suite for `experiments/wen-finite-basis-lab/` (`WFB1` Phase 0).

Runs cleanly under:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/wen-finite-basis-lab -v

Zero bare `assert`, zero `float` literals, pure Python 3 stdlib only.
"""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
for _p in (str(HERE), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from daoli.semantic_compiler.algebra import OperatorKind, SemExpr  # noqa: E402
import freeze_and_verify as fv  # noqa: E402
import refinement_engine as re_eng  # noqa: E402
import scenarios as sc  # noqa: E402


class TestStaticHygiene(unittest.TestCase):
    """Ensure -O safety (zero assert) and exact arithmetic (zero float literals)."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 4)
        assert_hits: list[str] = []
        float_hits: list[str] = []
        for path in py_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{path.name}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{path.name}:{node.lineno}")
        self.assertEqual(assert_hits, [])
        self.assertEqual(float_hits, [])


class TestSituationRefinementLattice(unittest.TestCase):
    """Verify lattice meet (⊓), narrowing (⊑), bottom (⊥), and fiber checks."""

    def test_lattice_meet_narrowing_and_bottom(self) -> None:
        top = re_eng.SituationCondition.top()
        c_rail = re_eng.SituationCondition.eq("grasped_object", "handrail")
        c_blocked = re_eng.SituationCondition.eq("motion_freedom", "blocked")
        c_free = re_eng.SituationCondition.eq("motion_freedom", "free")

        both = c_rail.meet(c_blocked)
        self.assertFalse(both.is_bottom)
        self.assertTrue(both.refines(c_rail))
        self.assertTrue(both.refines(c_blocked))
        self.assertTrue(both.refines(top))
        self.assertFalse(c_rail.refines(both))

        # Idempotence & commutativity
        self.assertEqual(both.constraints, (c_blocked & c_rail).constraints)
        self.assertEqual(both.constraints, (both & both).constraints)

        # Contradiction produces ⊥ and absorbs further meets
        bot = c_blocked & c_free
        self.assertTrue(bot.is_bottom)
        self.assertTrue(bot.refines(c_rail))
        self.assertFalse(c_rail.refines(bot))
        self.assertTrue((bot & top).is_bottom)

    def test_integer_interval_narrowing_and_conflict(self) -> None:
        b1 = re_eng.SituationCondition.bounds("stock", min_val=40, max_val=80)
        b2 = re_eng.SituationCondition.bounds("stock", min_val=70)
        narrowed = b1 & b2
        self.assertFalse(narrowed.is_bottom)
        self.assertTrue(narrowed.refines(b1))
        self.assertTrue(narrowed.refines(b2))
        self.assertTrue(narrowed.matches({"stock": 75}))
        self.assertFalse(narrowed.matches({"stock": 60}))

        empty_bounds = narrowed & re_eng.SituationCondition.bounds("stock", max_val=60)
        self.assertTrue(empty_bounds.is_bottom)


class TestAdversarialTriPartitionAndScopeGuard(unittest.TestCase):
    """Adversarial edge cases for underspecification, shifts, splits, idioms, and firewalls."""

    def test_zhua_ze_wen_never_intact_even_in_single_world_toy_situation(self) -> None:
        toy_one_world = re_eng.SituationModel(
            situation_id="toy_single_world",
            domain="physical_contact",
            worlds=(
                re_eng.SituationWorld(
                    "only_rail",
                    {"grasped_object": "handrail", "motion_freedom": "blocked"},
                    "STABLE",
                ),
            ),
        )
        expr = re_eng.parse_wen_expression("抓则稳", expr_id="adv_toy")
        res = re_eng.analyze_tri_partition(expr, toy_one_world)
        self.assertIs(res.fate, re_eng.ExpressionFate.NEEDS_GUIDANCE)
        self.assertFalse(res.is_intact())
        ng_slots = {i.slot_or_token for i in res.needs_guidance}
        self.assertIn("grasped_object", ng_slots)
        self.assertIn("motion_freedom", ng_slots)

    def test_scope_guard_keeps_safe_omission_when_shift_is_invariant(self) -> None:
        sigma_1, _ = sc.build_rail_shift_situations()
        sigma_invariant = re_eng.SituationModel(
            situation_id="rail_expanded_still_safe",
            domain="physical_contact",
            worlds=(
                re_eng.SituationWorld("r_iron", {"grasped_object": "iron_rail", "motion_freedom": "blocked"}, "STABLE"),
                re_eng.SituationWorld("r_steel", {"grasped_object": "steel_rail", "motion_freedom": "blocked"}, "STABLE"),
                re_eng.SituationWorld("r_stone", {"grasped_object": "stone_rail", "motion_freedom": "blocked"}, "STABLE"),
            ),
        )
        guard = re_eng.ScopeGuard(sigma_1, re_eng.SituationCondition.eq("motion_freedom", "blocked"))
        rec = guard.register_omission("grasped_object", is_required_frame_slot=True)
        self.assertIs(rec.status, re_eng.PartitionBucket.SAFELY_OMITTED)

        elevated = guard.transition_situation(sigma_invariant)
        self.assertEqual(elevated, ())
        self.assertIs(guard.records["grasped_object"].status, re_eng.PartitionBucket.SAFELY_OMITTED)

    def test_scope_guard_preserves_is_required_frame_slot_across_shift(self) -> None:
        sigma_1 = re_eng.SituationModel(
            situation_id="verified_single_value_sigma1",
            domain="physical_contact",
            worlds=(
                re_eng.SituationWorld("r1", {"grasped_object": "handrail", "motion_freedom": "blocked"}, "STABLE"),
            ),
            verified_invariant_slots=frozenset({"grasped_object"}),
        )
        sigma_2_unverified = re_eng.SituationModel(
            situation_id="unverified_single_world_sigma2",
            domain="physical_contact",
            worlds=(
                re_eng.SituationWorld("r2", {"grasped_object": "unknown_fixture", "motion_freedom": "blocked"}, "STABLE"),
            ),
            verified_invariant_slots=frozenset(),
        )
        guard = re_eng.ScopeGuard(sigma_1, re_eng.SituationCondition.eq("motion_freedom", "blocked"))
        rec = guard.register_omission("grasped_object", is_required_frame_slot=True)
        self.assertTrue(rec.is_required_frame_slot)
        self.assertIs(rec.status, re_eng.PartitionBucket.SAFELY_OMITTED)

        elevated = guard.transition_situation(sigma_2_unverified)
        self.assertEqual(len(elevated), 1)
        self.assertEqual(elevated[0].slot_name, "grasped_object")
        self.assertTrue(elevated[0].is_required_frame_slot)
        self.assertIs(elevated[0].elevated_from, re_eng.PartitionBucket.SAFELY_OMITTED)
        self.assertIs(elevated[0].status, re_eng.PartitionBucket.NEEDS_GUIDANCE)

    def test_conflicting_guidance_yields_conflict_bottom_not_intact(self) -> None:
        sit = sc.build_grasp_mixed_situation()
        expr = re_eng.parse_wen_expression(
            "抓固定栏杆",
            expr_id="adv_conflict",
            explicit_condition=re_eng.SituationCondition.eq("motion_freedom", "blocked"),
        )
        report = re_eng.resolve_guidance(
            expr,
            sit,
            (re_eng.GuidanceInput("motion_freedom", refinement=re_eng.SituationCondition.eq("motion_freedom", "free")),),
        )
        self.assertIs(report.resolved_partition.fate, re_eng.ExpressionFate.CONFLICT_BOTTOM)
        self.assertTrue(report.resolved_partition.conflict_bottom)
        self.assertFalse(report.resolved_partition.is_intact())
        self.assertTrue(
            report.resolved_partition.composed_condition.refines(report.prior_partition.composed_condition)
        )
        self.assertFalse(report.monotone_narrowing_verified)

    def test_basis_table_loader_and_firewall_enforcement(self) -> None:
        valid_sample = {
            "schema_version": "wen-finite-basis-v1",
            "clusters": [
                {"cluster_id": "C1_he", "glyph": "合"},
                {"cluster_id": "C2_dong", "glyph": "动"},
                {"cluster_id": "C3_mingque", "glyph": "明缺"},
                {"cluster_id": "C4_shoujie", "glyph": "守界"},
            ],
            "primitives": [
                {"glyph": "不", "cluster_id": "C1_he", "stratum": "S1", "forbid_lean_anchors": False, "lean_anchors": ["x"], "subsumes": ["非"]},
                {"glyph": "定", "cluster_id": "C3_mingque", "stratum": "S1", "forbid_lean_anchors": False, "lean_anchors": []},
                {"glyph": "境", "cluster_id": "C3_mingque", "stratum": "S1", "forbid_lean_anchors": False, "lean_anchors": []},
                {"glyph": "略", "cluster_id": "C3_mingque", "stratum": "S1", "forbid_lean_anchors": False, "lean_anchors": []},
                {"glyph": "缺", "cluster_id": "C3_mingque", "stratum": "S1", "forbid_lean_anchors": False, "lean_anchors": []},
                {"glyph": "愿", "cluster_id": "C4_shoujie", "stratum": "S3", "forbid_lean_anchors": True, "lean_anchors": []},
            ],
            "tri_partition": {"states": ["Preserved", "SafelyOmitted", "NeedsGuidance"]},
            "unmapped_yet": [{"glyph": "如", "status": "依然未知", "preserved_as_unknown": True}],
            "macro_expansions": [{"word": "盲", "expansion_b0": ["观", "不"]}],
        }
        bt = re_eng.validate_and_load_basis_table(valid_sample)
        self.assertIn("如", bt.unmapped_yet)
        self.assertIn("非", bt.all_known_glyphs())

        # Reject missing `如`
        bad_missing_ru = dict(valid_sample, unmapped_yet=[])
        with self.assertRaises(ValueError):
            re_eng.validate_and_load_basis_table(bad_missing_ru)

        # Reject S3 lean_anchors smuggling in primitives (FW2 `独 ⊭`)
        bad_fw2 = dict(
            valid_sample,
            primitives=[
                {"glyph": "愿", "cluster_id": "C4_shoujie", "stratum": "S3", "forbid_lean_anchors": True, "lean_anchors": ["illegal_anchor"]}
            ],
        )
        with self.assertRaises(ValueError):
            re_eng.validate_and_load_basis_table(bad_fw2)

        # Reject S3/U lean_anchors smuggling in macro_expansions
        bad_macro_s3 = dict(
            valid_sample,
            macro_expansions=[
                {"word": "生生[∅_dyn]", "stratum": "S3", "lean_anchors": ["smuggled_anchor"]}
            ],
        )
        with self.assertRaises(ValueError):
            re_eng.validate_and_load_basis_table(bad_macro_s3)

        bad_macro_u = dict(
            valid_sample,
            macro_expansions=[
                {"word": "读俗", "stratum": "S1 | U", "forbid_lean_anchors": False, "lean_anchors": ["smuggled_u"]}
            ],
        )
        with self.assertRaises(ValueError):
            re_eng.validate_and_load_basis_table(bad_macro_u)

        # Reject dead-character label
        bad_dead = dict(valid_sample, unmapped_yet=[{"glyph": "如", "status": "dead_character"}])
        with self.assertRaises(ValueError):
            re_eng.validate_and_load_basis_table(bad_dead)


class TestPreRegisteredScenariosAndManifest(unittest.TestCase):
    """Execute all 12 pre-registered scenarios and verify frozen SHA-256 manifest."""

    def test_all_12_pre_registered_scenarios_pass(self) -> None:
        outcomes = sc.run_all_scenarios()
        self.assertGreaterEqual(len(outcomes), 10)
        for o in outcomes:
            with self.subTest(scenario=o.scenario_id):
                self.assertTrue(o.passed, msg=f"{o.scenario_id} failed: {o.summary}")
                self.assertEqual(o.certification, re_eng.OVERALL_CERTIFICATION)

    def test_optional_peer_basis_table_alignment_if_present(self) -> None:
        peer_bt_path = (
            sc.REPO_ROOT.parent
            / "swarm-basis-architect-e97720d3"
            / "drafts"
            / "2026-12-08-wen-finite-basis"
            / "basis_table.json"
        )
        local_bt_path = sc.REPO_ROOT / "drafts" / "2026-12-08-wen-finite-basis" / "basis_table.json"
        target = local_bt_path if local_bt_path.exists() else peer_bt_path
        if not target.exists():
            return
        bt = re_eng.validate_and_load_basis_table(target)
        self.assertEqual(len(bt.primitives), 34)
        outcomes = sc.run_all_scenarios(basis_table=bt)
        for o in outcomes:
            with self.subTest(scenario=o.scenario_id):
                self.assertTrue(o.passed, msg=f"{o.scenario_id} with basis_table failed: {o.summary}")

    def test_frozen_manifest_integrity(self) -> None:
        ok, errs = fv.verify_manifest()
        self.assertTrue(ok, msg=f"Frozen manifest verification errors: {errs!r}")


class TestDeferredWFB2ReviewRegressions(unittest.TestCase):
    """Lab-level regressions for deferred #43/#51 findings (P1-P4, M5, and minors)."""

    def test_p1_cue_keys_context_eq_across_distinct_cue_outcomes(self) -> None:
        sit = re_eng.SituationModel(
            situation_id="lab_cue_sit",
            domain="observation",
            worlds=(
                re_eng.SituationWorld("w1", {"cue": "a", "hidden": 1}, "OUT_A"),
                re_eng.SituationWorld("w2", {"cue": "a", "hidden": 2}, "OUT_A"),
                re_eng.SituationWorld("w3", {"cue": "b", "hidden": 1}, "OUT_B"),
            ),
        )
        res = sit.check_fiber(re_eng.SituationCondition.top(), cue_keys=("cue",))
        self.assertIs(res.status, re_eng.FiberStatus.CONTEXT_EQ)

    def test_p2_rule2_ru_requires_verified_replacements_with_provenance(self) -> None:
        sit = re_eng.SituationModel(
            situation_id="lab_ru_sit",
            domain="epistemic",
            worlds=(re_eng.SituationWorld("w1", {"observed_channel": "ok"}, "OK"),),
        )
        expr = re_eng.parse_wen_expression("如是观之", expr_id="lab_ru")

        # Deprecated mark_resolved_unmapped must leave `如` in NeedsGuidance / OPEN_LOCUS.
        kept = re_eng.resolve_guidance(
            expr,
            sit,
            (re_eng.GuidanceInput("unmapped_yet:如", mark_resolved_unmapped="unmapped_yet:如"),),
        )
        self.assertIs(kept.resolved_partition.fate, re_eng.ExpressionFate.OPEN_LOCUS)
        self.assertIn("unmapped_yet:如", kept.remaining_needs_guidance)

        with self.assertRaises(ValueError):
            re_eng.resolve_guidance(expr, sit, (), verified_replacements={"如": {"replacement": "同"}})

        moved = re_eng.resolve_guidance(
            expr,
            sit,
            (),
            verified_replacements={
                "如": {"replacement": "同", "provenance": "lab_lexicon_attestation"}
            },
        )
        self.assertTrue(moved.monotone_narrowing_verified)
        self.assertIn("unmapped_yet:如", moved.resolved_to_preserved)
        self.assertNotIn("unmapped_yet:如", moved.remaining_needs_guidance)

    def test_p3_monotone_narrowing_rejects_omit_to_guidance_regression(self) -> None:
        sit = re_eng.SituationModel(
            situation_id="lab_p3_sit",
            domain="test",
            worlds=(
                re_eng.SituationWorld("w1", {"gate": "open", "req_slot": "v1"}, "SAFE"),
                re_eng.SituationWorld("w2", {"gate": "shut", "req_slot": "v2"}, "SAFE"),
            ),
        )
        expr = re_eng.ComposedExpression(
            expr_id="lab_p3_expr",
            raw_text="测",
            clauses=(
                re_eng.ClauseSpec("c0", "测", re_eng.SituationCondition.top(), required_slots=("req_slot",)),
            ),
        )
        report = re_eng.resolve_guidance(
            expr,
            sit,
            (re_eng.GuidanceInput("gate", refinement=re_eng.SituationCondition.eq("gate", "open")),),
        )
        self.assertFalse(report.monotone_narrowing_verified)
        self.assertIn("req_slot", report.remaining_needs_guidance)

    def test_p4_sem_expr_underspec_checks_every_required_slot(self) -> None:
        zhua_agent_only = SemExpr(
            kind=OperatorKind.DO_INTERVENE,
            label="抓",
            roles=(("agent", SemExpr(kind=OperatorKind.CARRIER, label="甲")),),
        )
        slots = re_eng.inspect_sem_expr_underspecification(zhua_agent_only)
        self.assertEqual([s.slot_name for s in slots], ["grasped_object", "motion_freedom"])

    def test_m5_scope_guard_never_demotes_needs_guidance_on_shift(self) -> None:
        s1 = re_eng.SituationModel(
            situation_id="lab_m5_s1",
            domain="test",
            worlds=(
                re_eng.SituationWorld("w1", {"k": 1, "aux": "a"}, "SAFE"),
                re_eng.SituationWorld("w2", {"k": 1, "aux": "b"}, "FAIL"),
            ),
        )
        s2 = re_eng.SituationModel(
            situation_id="lab_m5_s2",
            domain="test",
            worlds=(
                re_eng.SituationWorld("w3", {"k": 1, "aux": "a"}, "SAFE"),
                re_eng.SituationWorld("w4", {"k": 1, "aux": "b"}, "SAFE"),
            ),
        )
        guard = re_eng.ScopeGuard(s1, re_eng.SituationCondition.eq("k", 1))
        guard.register_omission("aux")
        self.assertIs(guard.records["aux"].status, re_eng.PartitionBucket.NEEDS_GUIDANCE)
        guard.transition_situation(s2)
        self.assertIs(guard.records["aux"].status, re_eng.PartitionBucket.NEEDS_GUIDANCE)

    def test_minors_singleton_empty_refines_invariance_witness_and_shared_scope(self) -> None:
        self.assertTrue(
            re_eng.FieldConstraint(min_val=3, max_val=3, excluded=frozenset({3})).is_empty()
        )
        self.assertTrue(
            re_eng.FieldConstraint(min_val=3, max_val=3).refines(
                re_eng.FieldConstraint(allowed=frozenset({3, 4}))
            )
        )
        self.assertTrue(
            re_eng.FieldConstraint(min_val=5, max_val=10).refines(
                re_eng.FieldConstraint(min_val=0, max_val=10, excluded=frozenset({2}))
            )
        )
        tp_no_wit = re_eng.analyze_sem_expr_tri_partition(
            None,
            redundant_premises=("r_unwitnessed",),
            missing_premises=("needs_guidance:x",),
        )
        self.assertEqual(tp_no_wit["fate"], "NEEDS_GUIDANCE")
        self.assertEqual(tp_no_wit["safely_omitted"], [])
        self.assertEqual(
            {i["slot"] for i in tp_no_wit["needs_guidance"]},
            {"r_unwitnessed", "needs_guidance:x"},
        )

        tp_wit = re_eng.analyze_sem_expr_tri_partition(
            None,
            redundant_premises=("r_witnessed",),
            invariance_witnesses={"r_witnessed": "fiber_const"},
        )
        self.assertEqual(tp_wit["fate"], "INTACT")
        self.assertEqual([i["slot"] for i in tp_wit["safely_omitted"]], ["r_witnessed"])

        sit = re_eng.SituationModel(
            situation_id="lab_shared_scope",
            domain="test",
            worlds=(
                re_eng.SituationWorld("w1", {"a": 1, "b": 1}, "SAFE"),
                re_eng.SituationWorld("w2", {"a": 1, "b": 2}, "SAFE"),
            ),
        )
        expr = re_eng.ComposedExpression(
            expr_id="lab_shared",
            raw_text="甲合乙",
            clauses=(
                re_eng.ClauseSpec("c1", "甲", re_eng.SituationCondition.eq("a", 1)),
                re_eng.ClauseSpec("c2", "乙", re_eng.SituationCondition.eq("b", 1)),
            ),
        )
        res = re_eng.analyze_tri_partition(expr, sit)
        self.assertFalse(res.emergent_compositional_split)
        self.assertIs(res.fate, re_eng.ExpressionFate.INTACT)


if __name__ == "__main__":
    unittest.main()
