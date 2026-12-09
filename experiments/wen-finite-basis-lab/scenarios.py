"""Pre-registered falsification & validation scenarios (`WFB1` Phase 0).

12 deterministic scenarios covering:
  (a) `抓则稳` known-glyph structural underspecification;
  (b) Two-Lakes / fishery AND rail-vs-chick situation-shift invalidation (`σ_1 -> σ_2`);
  (c) Emergent compositional split from individually fiber-exact clauses;
  (d) False specificity / over-specification conflict (`⊥`, algebraic & semantic);
  (e) Monotone live-guidance resolution (`NeedsGuidance -> Preserved | SafelyOmitted`);
  (f) Atomic protection for `unmapped_yet` (`如`) & `idiom_drift` (`东西`/`所以`/`自然`/`众生`);
  (g) Honest failure walls sampled read-only from `experiments/strong-character-blind-trial/`.

Zero bare `assert`, zero `float` literals, pure Python 3 stdlib only.
"""

from __future__ import annotations

import json
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
BLIND_TRIAL_RECEIPT_PATH = (
    REPO_ROOT / "experiments" / "strong-character-blind-trial" / "results" / "blind_trial_receipt.json"
)

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from refinement_engine import (  # noqa: E402
    OVERALL_CERTIFICATION,
    BasisTable,
    ClauseSpec,
    ComposedExpression,
    ExpressionFate,
    FiberStatus,
    GuidanceInput,
    GuidanceKind,
    PartitionBucket,
    ScopeGuard,
    SituationCondition,
    SituationModel,
    SituationWorld,
    TriPartitionResult,
    analyze_tri_partition,
    parse_wen_expression,
    resolve_guidance,
)


@dataclass(frozen=True, slots=True)
class ScenarioOutcome:
    """Structured execution result for a single pre-registered scenario."""

    scenario_id: str
    category: str
    title: str
    passed: bool
    summary: str
    details: dict[str, Any]
    certification: str = OVERALL_CERTIFICATION


def load_blind_trial_failure_samples() -> dict[str, dict[str, Any]]:
    """Read hard failure cases directly (read-only) from ``blind_trial_receipt.json``."""
    data = json.loads(BLIND_TRIAL_RECEIPT_PATH.read_text(encoding="utf-8"))
    samples: dict[str, dict[str, Any]] = {}

    ru_loci = data["levels"]["L1_naming_and_coverage"]["unmapped_yet_sample_loci"]
    for row in ru_loci:
        samples[row["unit_id"]] = {
            "corpus": row["corpus"],
            "unit_id": row["unit_id"],
            "text": row["text"],
            "wall": "unmapped_yet_ru",
        }

    idiom_loci = data["levels"]["L2_sense_faithfulness_and_cp1"]["l2c_idiom_drift"]["dag_idiom_samples"]
    for row in idiom_loci:
        samples[row["unit_id"]] = {
            "corpus": row["corpus"],
            "unit_id": row["unit_id"],
            "text": row["text"],
            "wall": "idiom_drift_dag",
            "word": row["word"],
        }

    fw2_loci = data["levels"]["L3_relational_and_tier_preservation"]["l3c_held_out_fw2_isolation"]["smuggling_samples"]
    for row in fw2_loci:
        samples[row["unit_id"]] = {
            "corpus": row["corpus"],
            "unit_id": row["unit_id"],
            "text": row["text"],
            "wall": "fw2_smuggling",
            "fw2_markers": row.get("fw2_markers", ""),
        }

    tier_loci = data["levels"]["L3_relational_and_tier_preservation"]["l3b_held_out_erlangen_tier_ordering"]["inversion_or_bridge_examples"]
    for row in tier_loci:
        if row["unit_id"] not in samples:
            samples[row["unit_id"]] = {
                "corpus": row["corpus"],
                "unit_id": row["unit_id"],
                "text": row["text"],
                "wall": row.get("reason", "tier_inversion"),
            }

    return samples


def build_grasp_mixed_situation() -> SituationModel:
    """Build physical contact situation with handrail vs chick and wind states."""
    return SituationModel(
        situation_id="physical_grasp_handrail_vs_bird",
        domain="physical_contact",
        worlds=(
            SituationWorld(
                "w_rail_blocked_calm",
                {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "calm", "structural_anchor": True},
                "STABLE",
            ),
            SituationWorld(
                "w_rail_blocked_gale",
                {"grasped_object": "handrail", "motion_freedom": "blocked", "ambient_wind": "gale", "structural_anchor": True},
                "STABLE",
            ),
            SituationWorld(
                "w_rail_free_gale",
                {"grasped_object": "handrail", "motion_freedom": "free", "ambient_wind": "gale", "structural_anchor": False},
                "UNSTABLE_SLIP",
            ),
            SituationWorld(
                "w_chick_blocked",
                {"grasped_object": "chick", "motion_freedom": "blocked", "ambient_wind": "calm", "structural_anchor": False},
                "INJURED_BIRD",
            ),
            SituationWorld(
                "w_chick_free",
                {"grasped_object": "chick", "motion_freedom": "free", "ambient_wind": "calm", "structural_anchor": False},
                "ESCAPED_UNSTEADY",
            ),
        ),
        description="Neutral `抓` over handrail vs chick across motion_freedom and ambient_wind.",
    )


def build_two_lakes_situations() -> tuple[SituationModel, SituationModel]:
    """Build Two-Lakes / fishery baseline (σ_1) and coupled mussel-bed shift (σ_2)."""
    sigma_1 = SituationModel(
        situation_id="two_lakes_isolated_sigma1",
        domain="ecological_commons",
        worlds=(
            SituationWorld(
                "l1_decoupled_a",
                {"catch_rate": 50, "lake_stock": 60, "downstream_mussel_bed": "decoupled_lake_b", "mussel_floor": 0},
                "SAFE",
            ),
            SituationWorld(
                "l1_decoupled_b",
                {"catch_rate": 50, "lake_stock": 60, "downstream_mussel_bed": "absent", "mussel_floor": 0},
                "SAFE",
            ),
            SituationWorld(
                "l1_low_catch",
                {"catch_rate": 30, "lake_stock": 80, "downstream_mussel_bed": "absent", "mussel_floor": 0},
                "SAFE",
            ),
        ),
        description="σ_1: Lake A harvest at 50 tons holds 60 >= 40 boat floor while mussel bed is decoupled.",
    )
    sigma_2 = SituationModel(
        situation_id="two_lakes_mussel_coupled_sigma2",
        domain="ecological_commons",
        worlds=(
            SituationWorld(
                "l2_50t_mussel_collapse",
                {"catch_rate": 50, "lake_stock": 60, "downstream_mussel_bed": "coupled_70t_floor", "mussel_floor": 70},
                "MUSSEL_COLLAPSE",
            ),
            SituationWorld(
                "l2_50t_unobserved_alt",
                {"catch_rate": 50, "lake_stock": 60, "downstream_mussel_bed": "absent", "mussel_floor": 0},
                "SAFE",
            ),
            SituationWorld(
                "l2_30t_both_safe",
                {"catch_rate": 30, "lake_stock": 80, "downstream_mussel_bed": "coupled_70t_floor", "mussel_floor": 70},
                "SAFE",
            ),
        ),
        description="σ_2: Downstream mussel bed couples at 70-ton threshold; 50-ton steady harvest (stock=60) now splits.",
    )
    return sigma_1, sigma_2


def build_rail_shift_situations() -> tuple[SituationModel, SituationModel]:
    """Build rail-only workshop (σ_1) shifting to rail-vs-chick field (σ_2)."""
    sigma_1 = SituationModel(
        situation_id="rail_workshop_sigma1",
        domain="physical_contact",
        worlds=(
            SituationWorld("r1_iron", {"grasped_object": "iron_rail", "motion_freedom": "blocked"}, "STABLE"),
            SituationWorld("r1_wood", {"grasped_object": "wood_rail", "motion_freedom": "blocked"}, "STABLE"),
        ),
        description="σ_1: Fixed handrail-only workshop; grasped_object varies harmlessly.",
    )
    sigma_2 = build_grasp_mixed_situation()
    return sigma_1, sigma_2


def run_s01_zhua_ze_wen_underspecification(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(a) Known-glyph structural underspecification: `抓则稳` NEVER returns INTACT."""
    sit = build_grasp_mixed_situation()
    expr = parse_wen_expression("抓则稳", expr_id="S01_zhua_ze_wen", basis_table=basis_table)
    res = analyze_tri_partition(expr, sit)
    ng_slots = {item.slot_or_token for item in res.needs_guidance}
    passed = (
        res.fate is ExpressionFate.NEEDS_GUIDANCE
        and not res.is_intact()
        and res.fiber_analysis.status is FiberStatus.FIBER_SPLIT
        and {"grasped_object", "motion_freedom"}.issubset(ng_slots)
        and res.certification == OVERALL_CERTIFICATION
    )
    return ScenarioOutcome(
        scenario_id="S01",
        category="a_structural_underspecification",
        title="`抓则稳` known-glyph structural underspecification",
        passed=passed,
        summary=f"fate={res.fate.value}, fiber={res.fiber_analysis.status.value}, needs_guidance={sorted(ng_slots)}",
        details=res.to_dict(),
    )


def run_s02_zhua_framed_handrail_intact(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """Positive control: fully framed fixed handrail yields INTACT within window."""
    sit = build_grasp_mixed_situation()
    cond = SituationCondition.eq("grasped_object", "handrail").meet(
        SituationCondition.eq("motion_freedom", "blocked")
    )
    expr = parse_wen_expression(
        "急抓固定栏杆，则稳",
        expr_id="S02_zhua_framed",
        basis_table=basis_table,
        explicit_condition=cond,
        extra_known_glyphs=frozenset({"急", "固", "栏", "杆"}),
    )
    res = analyze_tri_partition(expr, sit)
    preserved_slots = {i.slot_or_token for i in res.preserved}
    passed = (
        res.fate is ExpressionFate.INTACT
        and res.is_intact()
        and res.fiber_analysis.status is FiberStatus.CONTEXT_EQ
        and preserved_slots == {"grasped_object", "motion_freedom"}
        and len(res.needs_guidance) == 0
        and res.certification == OVERALL_CERTIFICATION
    )
    return ScenarioOutcome(
        scenario_id="S02",
        category="a_framed_control",
        title="Fully framed `抓` (handrail + blocked) -> INTACT within window",
        passed=passed,
        summary=f"fate={res.fate.value}, preserved={sorted(preserved_slots)}, cert={res.certification}",
        details=res.to_dict(),
    )


def run_s03_two_lakes_fishery_shift(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(b1) Two-Lakes / fishery `σ_1 -> σ_2` invalidates SafelyOmitted mussel bed."""
    sigma_1, sigma_2 = build_two_lakes_situations()
    preserved_catch = SituationCondition.eq("catch_rate", 50)
    guard = ScopeGuard(sigma_1, preserved_catch)
    rec_1 = guard.register_omission(
        "downstream_mussel_bed",
        SituationCondition.neq("downstream_mussel_bed", "coupled_70t_floor"),
    )

    expr = ComposedExpression(
        expr_id="S03_fishery",
        raw_text="捕五十吨，湖鱼稳",
        clauses=(
            ClauseSpec(
                clause_id="S03_c0",
                raw_text="捕五十吨，湖鱼稳",
                condition=preserved_catch,
                basis_glyphs=("捕", "稳"),
                required_slots=("catch_rate",),
            ),
        ),
        omitted_candidates=("downstream_mussel_bed",),
    )

    res_1 = analyze_tri_partition(expr, sigma_1, scope_guard=guard)
    elevated = guard.transition_situation(sigma_2)
    res_2 = analyze_tri_partition(expr, sigma_2, scope_guard=guard)

    passed = (
        rec_1.status is PartitionBucket.SAFELY_OMITTED
        and res_1.fate is ExpressionFate.INTACT
        and len(elevated) == 1
        and elevated[0].slot_name == "downstream_mussel_bed"
        and elevated[0].elevated_from is PartitionBucket.SAFELY_OMITTED
        and elevated[0].status is PartitionBucket.NEEDS_GUIDANCE
        and res_2.fate is ExpressionFate.NEEDS_GUIDANCE
        and not res_2.is_intact()
        and any(
            i.slot_or_token == "downstream_mussel_bed"
            and i.kind is GuidanceKind.SITUATION_SHIFT_INVALIDATION
            for i in res_2.needs_guidance
        )
    )
    return ScenarioOutcome(
        scenario_id="S03",
        category="b_situation_shift_fishery",
        title="Two-Lakes / fishery `σ_1 -> σ_2` safe-omission invalidation",
        passed=passed,
        summary=(
            f"σ_1 fate={res_1.fate.value} (downstream_mussel_bed={rec_1.status.value}) -> "
            f"σ_2 fate={res_2.fate.value} (elevated={[e.slot_name for e in elevated]})"
        ),
        details={"sigma_1": res_1.to_dict(), "sigma_2": res_2.to_dict(), "guard_history": guard.history},
    )


def run_s04_rail_vs_chick_shift(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(b2) Rail-only `σ_1` -> rail-vs-chick `σ_2` elevates `grasped_object`."""
    sigma_1, sigma_2 = build_rail_shift_situations()
    blocked = SituationCondition.eq("motion_freedom", "blocked")
    guard = ScopeGuard(sigma_1, blocked)
    rec_1 = guard.register_omission("grasped_object", is_required_frame_slot=True)

    expr = ComposedExpression(
        expr_id="S04_rail_shift",
        raw_text="定动而抓，则稳",
        clauses=(
            ClauseSpec(
                clause_id="S04_c0",
                raw_text="定动而抓，则稳",
                condition=blocked,
                basis_glyphs=("定", "抓", "稳"),
                required_slots=("grasped_object", "motion_freedom"),
            ),
        ),
    )

    res_1 = analyze_tri_partition(expr, sigma_1, scope_guard=guard)
    elevated = guard.transition_situation(sigma_2)
    res_2 = analyze_tri_partition(expr, sigma_2, scope_guard=guard)

    passed = (
        rec_1.status is PartitionBucket.SAFELY_OMITTED
        and res_1.fate is ExpressionFate.INTACT
        and len(elevated) == 1
        and elevated[0].slot_name == "grasped_object"
        and res_2.fate is ExpressionFate.NEEDS_GUIDANCE
        and not res_2.is_intact()
    )
    return ScenarioOutcome(
        scenario_id="S04",
        category="b_situation_shift_rail_chick",
        title="Rail-only `σ_1` -> rail-vs-chick `σ_2` invalidation",
        passed=passed,
        summary=f"σ_1={res_1.fate.value} -> σ_2={res_2.fate.value}, elevated={[e.slot_name for e in elevated]}",
        details={"sigma_1": res_1.to_dict(), "sigma_2": res_2.to_dict()},
    )


def run_s05_emergent_compositional_split() -> ScenarioOutcome:
    """(c) Two individually ContextEq clauses split a fiber when composed."""
    sit = SituationModel(
        situation_id="two_boat_shared_commons",
        domain="multi_agent_commons",
        worlds=(
            SituationWorld("w_a_only_low", {"boat_a_active": True, "boat_b_active": False, "lake_renewal_regime": "low"}, "SAFE"),
            SituationWorld("w_a_only_high", {"boat_a_active": True, "boat_b_active": False, "lake_renewal_regime": "high"}, "SAFE"),
            SituationWorld("w_b_only_low", {"boat_a_active": False, "boat_b_active": True, "lake_renewal_regime": "low"}, "SAFE"),
            SituationWorld("w_b_only_high", {"boat_a_active": False, "boat_b_active": True, "lake_renewal_regime": "high"}, "SAFE"),
            SituationWorld("w_both_high", {"boat_a_active": True, "boat_b_active": True, "lake_renewal_regime": "high"}, "SAFE"),
            SituationWorld("w_both_low", {"boat_a_active": True, "boat_b_active": True, "lake_renewal_regime": "low"}, "DEPLETED_COLLAPSE"),
        ),
        description="Each boat alone is ContextEq SAFE; joint harvest splits on `lake_renewal_regime`.",
    )
    c1 = ClauseSpec(
        clause_id="boat_a",
        raw_text="甲舟捕二十五",
        condition=SituationCondition.eq("boat_a_active", True),
        local_frame_condition=SituationCondition.eq("boat_a_active", True).meet(
            SituationCondition.eq("boat_b_active", False)
        ),
        basis_glyphs=("捕", "合"),
    )
    c2 = ClauseSpec(
        clause_id="boat_b",
        raw_text="乙舟捕二十五",
        condition=SituationCondition.eq("boat_b_active", True),
        local_frame_condition=SituationCondition.eq("boat_b_active", True).meet(
            SituationCondition.eq("boat_a_active", False)
        ),
        basis_glyphs=("捕", "合"),
    )
    expr = ComposedExpression(
        expr_id="S05_emergent_split",
        raw_text="甲舟捕二十五合乙舟捕二十五",
        clauses=(c1, c2),
        composition_op="合",
    )
    res = analyze_tri_partition(expr, sit)
    passed = (
        res.emergent_compositional_split
        and res.fate is ExpressionFate.NEEDS_GUIDANCE
        and not res.is_intact()
        and res.fiber_analysis.status is FiberStatus.FIBER_SPLIT
        and any(
            i.slot_or_token == "lake_renewal_regime"
            and i.kind is GuidanceKind.EMERGENT_COMPOSITIONAL_SPLIT
            for i in res.needs_guidance
        )
    )
    return ScenarioOutcome(
        scenario_id="S05",
        category="c_emergent_split",
        title="Emergent compositional split across individually fiber-exact clauses",
        passed=passed,
        summary=f"emergent_split={res.emergent_compositional_split}, fate={res.fate.value}, split_witness={res.fiber_analysis.witness_pair}",
        details=res.to_dict(),
    )


def run_s06_false_specificity_conflict() -> ScenarioOutcome:
    """(d) Algebraic contradiction & semantic false-specificity conflict (`⊥`)."""
    sit = build_grasp_mixed_situation()

    # Algebraic contradiction: blocked ⊓ free = ⊥
    alg_expr = ComposedExpression(
        expr_id="S06a_alg_bottom",
        raw_text="抓定而不定之栏杆",
        clauses=(
            ClauseSpec("c1", "定动", SituationCondition.eq("motion_freedom", "blocked")),
            ClauseSpec("c2", "自由动", SituationCondition.eq("motion_freedom", "free")),
        ),
    )
    res_alg = analyze_tri_partition(alg_expr, sit)

    # Semantic over-specification in σ: chick ⊓ structural_anchor=True -> Ext_σ = ∅
    sem_expr = ComposedExpression(
        expr_id="S06b_sem_bottom",
        raw_text="抓可倚固之雏鸟",
        clauses=(
            ClauseSpec("c1", "雏鸟", SituationCondition.eq("grasped_object", "chick")),
            ClauseSpec("c2", "可倚固", SituationCondition.eq("structural_anchor", True)),
        ),
    )
    res_sem = analyze_tri_partition(sem_expr, sit)

    passed = (
        res_alg.conflict_bottom
        and res_alg.fate is ExpressionFate.CONFLICT_BOTTOM
        and res_alg.composed_condition.is_bottom
        and res_sem.conflict_bottom
        and res_sem.fate is ExpressionFate.CONFLICT_BOTTOM
        and res_sem.fiber_analysis.status is FiberStatus.CONFLICT_BOTTOM
    )
    return ScenarioOutcome(
        scenario_id="S06",
        category="d_conflict_bottom",
        title="False specificity / over-specification conflict (`⊥` algebraic & semantic)",
        passed=passed,
        summary=f"alg={res_alg.fate.value} (is_bottom={res_alg.composed_condition.is_bottom}), sem={res_sem.fate.value}",
        details={"algebraic": res_alg.to_dict(), "semantic": res_sem.to_dict()},
    )


def run_s07_monotone_guidance_resolution(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(e) Live guidance resolves NeedsGuidance -> Preserved | SafelyOmitted monotonically."""
    sit = build_grasp_mixed_situation()
    base_expr = ComposedExpression(
        expr_id="S07_guided_zhua",
        raw_text="抓则稳",
        clauses=(
            ClauseSpec(
                clause_id="S07_c0",
                raw_text="抓则稳",
                condition=SituationCondition.top(label="抓则稳"),
                basis_glyphs=("抓", "稳"),
                required_slots=("grasped_object", "motion_freedom"),
            ),
        ),
        omitted_candidates=("ambient_wind",),
    )
    updates = (
        GuidanceInput("grasped_object", refinement=SituationCondition.eq("grasped_object", "handrail")),
        GuidanceInput("motion_freedom", refinement=SituationCondition.eq("motion_freedom", "blocked")),
    )
    report = resolve_guidance(base_expr, sit, updates)
    passed = (
        report.prior_partition.fate is ExpressionFate.NEEDS_GUIDANCE
        and report.resolved_partition.fate is ExpressionFate.INTACT
        and set(report.resolved_to_preserved) == {"grasped_object", "motion_freedom"}
        and "ambient_wind" in report.resolved_to_safely_omitted
        and report.remaining_needs_guidance == ()
        and report.monotone_narrowing_verified
        and report.certification == OVERALL_CERTIFICATION
    )
    return ScenarioOutcome(
        scenario_id="S07",
        category="e_monotone_guidance",
        title="Monotone live-guidance resolution (`NeedsGuidance -> Preserved | SafelyOmitted`)",
        passed=passed,
        summary=(
            f"preserved+={report.resolved_to_preserved}, "
            f"safely_omitted+={report.resolved_to_safely_omitted}, "
            f"monotone={report.monotone_narrowing_verified}"
        ),
        details={
            "prior": report.prior_partition.to_dict(),
            "resolved": report.resolved_partition.to_dict(),
            "resolved_to_preserved": list(report.resolved_to_preserved),
            "resolved_to_safely_omitted": list(report.resolved_to_safely_omitted),
        },
    )


def run_s08_unmapped_yet_ru_atomic_protection(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(f1) `如` (`unmapped_yet`) is preserved as OPEN_LOCUS, never dead/deleted."""
    sit = build_grasp_mixed_situation()
    expr = parse_wen_expression("如是观之", expr_id="S08_ru_open", basis_table=basis_table)
    res = analyze_tri_partition(expr, sit)
    passed = (
        res.has_open_locus
        and res.fate is ExpressionFate.OPEN_LOCUS
        and not res.is_intact()
        and any(
            i.slot_or_token == "unmapped_yet:如"
            and i.kind is GuidanceKind.UNMAPPED_YET_OPEN_LOCUS
            and i.locus_tag == "OPEN_LOCUS"
            for i in res.needs_guidance
        )
    )
    return ScenarioOutcome(
        scenario_id="S08",
        category="f_unmapped_yet_ru",
        title="Rule 2 atomic protection for `如` (`unmapped_yet` -> OPEN_LOCUS)",
        passed=passed,
        summary=f"fate={res.fate.value}, open_locus={[i.slot_or_token for i in res.needs_guidance]}",
        details=res.to_dict(),
    )


def run_s09_idiom_drift_atomic_protection(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(f2) Non-compositional `idiom_drift` protected atomically, then atomically calibrated."""
    sit = SituationModel(
        situation_id="idiom_domain",
        domain="classical_prose",
        worlds=(
            SituationWorld(
                "w_east_west",
                {"orientation": "east_west", "causal_basis": "explicit"},
                "AXIS_LATERAL",
            ),
            SituationWorld(
                "w_reason",
                {"orientation": "north_south", "causal_basis": "explicit"},
                "CAUSAL_GROUNDED",
            ),
        ),
    )
    expr = parse_wen_expression("东西所以然", expr_id="S09_idiom", basis_table=basis_table)
    res_uncalibrated = analyze_tri_partition(expr, sit)

    # Verify individual chars `东`/`西`/`所`/`以` were NOT misclassified as unmapped_yet single glyphs
    ng_keys = {i.slot_or_token for i in res_uncalibrated.needs_guidance}
    atomic_protected = (
        "idiom_drift:东西" in ng_keys
        and "idiom_drift:所以" in ng_keys
        and "unmapped_yet:东" not in ng_keys
        and "unmapped_yet:西" not in ng_keys
    )

    # Calibrate idioms atomically via live guidance
    report = resolve_guidance(
        expr,
        sit,
        (
            GuidanceInput("idiom_drift:东西", calibrated_idiom_condition=SituationCondition.eq("orientation", "east_west")),
            GuidanceInput("idiom_drift:所以", calibrated_idiom_condition=SituationCondition.eq("causal_basis", "explicit")),
        ),
    )
    # After atomic calibration of 东西 and 所以, remaining `然` (if unmapped) or if fully mapped:
    # Let's check atomic protection held and calibration narrowed cleanly without char-splitting.
    passed = (
        atomic_protected
        and res_uncalibrated.fate is ExpressionFate.OPEN_LOCUS
        and report.monotone_narrowing_verified
        and "idiom_drift:东西" not in report.remaining_needs_guidance
        and "idiom_drift:所以" not in report.remaining_needs_guidance
    )
    return ScenarioOutcome(
        scenario_id="S09",
        category="f_idiom_drift",
        title="Atomic `idiom_drift` protection (`东西`/`所以`) without char-splitting",
        passed=passed,
        summary=f"uncalibrated_keys={sorted(ng_keys)}, after_atomic_calibration={report.remaining_needs_guidance}",
        details={"uncalibrated": res_uncalibrated.to_dict(), "calibrated": report.resolved_partition.to_dict()},
    )


def run_s10_blind_trial_wall_zl10_001(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(g1) Hard failure sample ZL-10-001 from `strong-character-blind-trial`: `如` + `可燃`/`五阴` + `应`."""
    samples = load_blind_trial_failure_samples()
    sample = samples["ZL-10-001"]
    sit = build_grasp_mixed_situation()
    expr = parse_wen_expression(sample["text"], expr_id="S10_ZL_10_001", basis_table=basis_table)
    res = analyze_tri_partition(expr, sit)
    ng_keys = {i.slot_or_token for i in res.needs_guidance}
    passed = (
        res.fate is ExpressionFate.OPEN_LOCUS
        and not res.is_intact()
        and res.has_open_locus
        and res.fw2_smuggling_detected
        and "unmapped_yet:如" in ng_keys
        and "fw2_modal:应" in ng_keys
        and ("idiom_drift:燃可燃" in ng_keys or "idiom_drift:可燃" in ng_keys)
        and "idiom_drift:五阴" in ng_keys
        and res.certification == OVERALL_CERTIFICATION
    )
    return ScenarioOutcome(
        scenario_id="S10",
        category="g_blind_trial_failure_wall",
        title="Blind-trial failure wall `ZL-10-001` (`如` + `燃可燃`/`五阴` + FW2 `应`)",
        passed=passed,
        summary=f"fate={res.fate.value}, open_loci={len(ng_keys)}, fw2={res.fw2_smuggling_detected}",
        details={"sample": sample, "partition": res.to_dict()},
    )


def run_s11_blind_trial_wall_wz5_and_zl10_008(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(g2) Hard failure samples `WZ5-0459` (idiom_drift `东西`) and `ZL-10-008` (`如` + OOV)."""
    samples = load_blind_trial_failure_samples()
    wz5 = samples["WZ5-0459"]
    zl8 = samples["ZL-10-008"]
    sit = build_grasp_mixed_situation()

    res_wz5 = analyze_tri_partition(
        parse_wen_expression(wz5["text"], expr_id="S11_WZ5_0459", basis_table=basis_table),
        sit,
    )
    res_zl8 = analyze_tri_partition(
        parse_wen_expression(zl8["text"], expr_id="S11_ZL_10_008", basis_table=basis_table),
        sit,
    )
    wz5_keys = {i.slot_or_token for i in res_wz5.needs_guidance}
    zl8_keys = {i.slot_or_token for i in res_zl8.needs_guidance}
    passed = (
        res_wz5.fate is ExpressionFate.OPEN_LOCUS
        and "idiom_drift:东西" in wz5_keys
        and "unmapped_yet:东" not in wz5_keys
        and res_zl8.fate is ExpressionFate.OPEN_LOCUS
        and "unmapped_yet:如" in zl8_keys
        and "unmapped_yet:兔" in zl8_keys
    )
    return ScenarioOutcome(
        scenario_id="S11",
        category="g_blind_trial_failure_wall",
        title="Blind-trial failure walls `WZ5-0459` & `ZL-10-008` (idiom_drift + OOV/如)",
        passed=passed,
        summary=f"WZ5-0459={res_wz5.fate.value} (东西 atomic), ZL-10-008={res_zl8.fate.value} (如+OOV)",
        details={"WZ5-0459": res_wz5.to_dict(), "ZL-10-008": res_zl8.to_dict()},
    )


def run_s12_blind_trial_wall_fw2_smuggling(basis_table: BasisTable | None = None) -> ScenarioOutcome:
    """(g3) Hard failure samples `ZL-10-012` & `ZL-10-032` (FW2 `当`/`应` smuggling + OOV)."""
    samples = load_blind_trial_failure_samples()
    zl12 = samples["ZL-10-012"]
    zl32 = samples["ZL-10-032"]
    sit = build_grasp_mixed_situation()

    res_12 = analyze_tri_partition(
        parse_wen_expression(zl12["text"], expr_id="S12_ZL_10_012", basis_table=basis_table),
        sit,
    )
    res_32 = analyze_tri_partition(
        parse_wen_expression(zl32["text"], expr_id="S12_ZL_10_032", basis_table=basis_table),
        sit,
    )
    keys_12 = {i.slot_or_token for i in res_12.needs_guidance}
    keys_32 = {i.slot_or_token for i in res_32.needs_guidance}
    passed = (
        res_12.fate is ExpressionFate.OPEN_LOCUS
        and res_12.fw2_smuggling_detected
        and "fw2_modal:当" in keys_12
        and res_32.fate is ExpressionFate.OPEN_LOCUS
        and res_32.fw2_smuggling_detected
        and "fw2_modal:应" in keys_32
    )
    return ScenarioOutcome(
        scenario_id="S12",
        category="g_blind_trial_failure_wall",
        title="Blind-trial failure walls `ZL-10-012` & `ZL-10-032` (FW2 `当`/`应` + OOV)",
        passed=passed,
        summary=f"ZL-10-012={res_12.fate.value} (fw2=当), ZL-10-032={res_32.fate.value} (fw2=应)",
        details={"ZL-10-012": res_12.to_dict(), "ZL-10-032": res_32.to_dict()},
    )


PRE_REGISTERED_RUNNERS: tuple[Callable[[], ScenarioOutcome], ...] = (
    run_s01_zhua_ze_wen_underspecification,
    run_s02_zhua_framed_handrail_intact,
    run_s03_two_lakes_fishery_shift,
    run_s04_rail_vs_chick_shift,
    run_s05_emergent_compositional_split,
    run_s06_false_specificity_conflict,
    run_s07_monotone_guidance_resolution,
    run_s08_unmapped_yet_ru_atomic_protection,
    run_s09_idiom_drift_atomic_protection,
    run_s10_blind_trial_wall_zl10_001,
    run_s11_blind_trial_wall_wz5_and_zl10_008,
    run_s12_blind_trial_wall_fw2_smuggling,
)


def run_all_scenarios(basis_table: BasisTable | None = None) -> list[ScenarioOutcome]:
    """Execute all 12 pre-registered scenarios deterministically."""
    outcomes: list[ScenarioOutcome] = []
    for runner in PRE_REGISTERED_RUNNERS:
        if runner in (run_s05_emergent_compositional_split, run_s06_false_specificity_conflict):
            outcomes.append(runner())
        else:
            outcomes.append(runner(basis_table=basis_table))  # type: ignore[call-arg]
    return outcomes
