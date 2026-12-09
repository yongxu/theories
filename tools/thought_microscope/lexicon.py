"""Thought Microscope (`SITOP1`) — Self-Growing Cross-Script Operator Lexicon & Scenarios.

Provides:
- ``GrowingOperatorSet``: script-agnostic primitive operators across all 5
  process-cognition clusters (``化``, ``形``, ``关``, ``合``, ``界``) carrying
  isomorphic ``zh`` / ``en`` / ``sym`` skins, plus dynamic ``reify()`` growth
  enforcing ``E_S1_IMMUTABLE``, ``E_FW2_BLOCK``, and
  ``NEVER_CERTIFIED_BY_FINITE_LOGS``.
- 5 built-in flagship scenarios + 2 ``WENLI5`` synergy showcase scenarios, each
  runnable identically in ``"zh"``, ``"en"``, and ``"sym"``.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert``, ZERO ``float`` literals).
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
import re
from types import MappingProxyType
from typing import Any

from .calculus import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    OPEN_LOCUS,
    VALID_CLUSTERS,
    VALID_SCRIPTS,
    BoundarySpec,
    BranchExpansion,
    CoarsenSpec,
    EffectSpec,
    FiniteLogCertificationError,
    Firewall2Error,
    GluingConstraint,
    IdiomDelta,
    IsomorphismReport,
    MicroscopeEngine,
    OperatorSpec,
    PreconditionSpec,
    PredicateCheck,
    ResourceBudget,
    S1ImmutableError,
    Situation,
    SituationSpace,
    Stratum,
    TraceResult,
    _coerce_stratum,
    _reject_float_recursive,
    validate_operator_firewall,
)


FLAGSHIP_SCENARIO_NAMES: tuple[str, ...] = (
    "cross_script_isomorphism",
    "backward_disambiguation_da",
    "open_locus_ru_fibers",
    "two_lakes_proxy_blindness",
    "idiom_reification_growth",
)

WENLI5_SCENARIO_NAMES: tuple[str, ...] = (
    "wenli5_metafork_and_ru_wall",
    "wenli5_mobius_and_intervention",
)

_S1_PROTECTED_EFFECT_KINDS: frozenset[str] = frozenset({
    "mutate_s1",
    "promote_to_s1",
    "rewrite_s1_struct",
})

_DYNAMICAL_EFFECT_KINDS: frozenset[str] = frozenset({
    "set_attr",
    "delta_attr",
    "add_entity",
    "remove_entity",
    "add_edge",
    "remove_edge",
    "resource_delta",
    "resource_set",
    "resource_step",
    "create_boundary",
    "split_boundary",
    "merge_boundary",
    "shift_boundary",
    "prune_worlds",
})

_WHITESPACE_SPLIT_RE = re.compile(r"[\s,|]+")


# ---------------------------------------------------------------------------
# WENLI5 Defeated Prose Wall & Idiom Delta Reference Tables
# ---------------------------------------------------------------------------

DEFEATED_RU_PROSE_WALL: tuple[dict[str, Any], ...] = (
    {
        "case_id": "ru_prose_bu_ru_qi_gua_ye",
        "text_zh": "不如其寡也",
        "ru_slot": "RelPred",
        "ru_sense_id": "ru.rel_sim",
        "stratum": "S1",
        "tokens": ("不", "如[似]", "其", "寡"),
        "expected_note": "Comparative/similarity RelPred slot disambiguates 如 without collapsing bare 如.",
    },
    {
        "case_id": "ru_prose_ru_qi_yuan",
        "text_zh": "如其願",
        "ru_slot": "ActionVerb",
        "ru_sense_id": "ru.conform_wish",
        "stratum": "S3",
        "forbid_lean_anchors": True,
        "tokens": ("如[愿]", "愿[S3]"),
        "expected_note": "Wish/volition 願 carries FW2 S3 taint (lean_anchors == ()).",
    },
    {
        "case_id": "ru_prose_jia_ru_zhua_tie_suo",
        "text_zh": "假如抓鐵索則穩。",
        "ru_slot": "CondHead",
        "ru_sense_id": "ru.cond_suppose",
        "stratum": "S1",
        "tokens": ("如[假]", "抓", "界"),
        "expected_note": "Conditional supposition 假如 pins 如 to CondHead while 抓+界 stabilizes locus.",
    },
)


IDIOM_REIFICATION_SPECS: Mapping[str, dict[str, Any]] = MappingProxyType({
    "东西": {
        "op_id": "op_idiom_dongxi",
        "skins": {"zh": "东西", "en": "thing_object", "sym": "Idiom(东西)"},
        "cluster": "形",
        "literal_sequence": ("东", "西"),
        "extra_conditions": ("diachronic_market_shift_T2", "non_spatial_referent"),
        "dropped_structure": ("east_direction_axis", "west_direction_axis"),
        "added_effects": ("generic_physical_carrier_object",),
        "stratum": "S2",
        "provenance": "idiom_drift_T1_T4:DAOLI-WEN-FULL-MAP",
        "effects": (
            EffectSpec("add_entity", target="thing_carrier"),
            EffectSpec("set_attr", target="thing_carrier", key="kind", value="physical_object"),
            EffectSpec("set_view", target="idiom_registry", key="东西", value="holistic_carrier"),
        ),
        "touched_dimensions": frozenset({"thing_carrier", "idiom_registry"}),
    },
    "风流": {
        "op_id": "op_idiom_fengliu",
        "skins": {"zh": "风流", "en": "gallant_temperament", "sym": "Idiom(风流)"},
        "cluster": "形",
        "literal_sequence": ("风", "流"),
        "extra_conditions": ("cultural_persona_frame", "aesthetic_conduct_norm"),
        "dropped_structure": ("meteorological_wind_vector", "fluid_flow_rate"),
        "added_effects": ("charisma_disposition_attr",),
        "stratum": "S2",
        "provenance": "idiom_drift_T1_T4:empirical_cultural_corpus",
        "effects": (
            EffectSpec("set_attr", target="actor", key="temperament", value="gallant_refined"),
            EffectSpec("set_view", target="idiom_registry", key="风流", value="persona_disposition"),
        ),
        "touched_dimensions": frozenset({"temperament", "idiom_registry"}),
    },
    "出卖": {
        "op_id": "op_idiom_chumai",
        "skins": {"zh": "出卖", "en": "betray_sell_out", "sym": "Idiom(出卖)"},
        "cluster": "关",
        "literal_sequence": ("出", "卖"),
        "extra_conditions": ("prior_trust_obligation", "covert_defection"),
        "dropped_structure": ("ordinary_commercial_exchange_symmetry",),
        "added_effects": ("trust_breach_witness", "edge_removed:trusts"),
        "stratum": "S2",
        "provenance": "idiom_drift_T1_T4:relational_defection_corpus",
        "effects": (
            EffectSpec("remove_edge", target="actor", key="trusts", value="partner"),
            EffectSpec("add_edge", target="actor", key="betrayed", value="partner"),
            EffectSpec("set_attr", target="actor", key="trust_breach", value=True),
            EffectSpec("set_view", target="idiom_registry", key="出卖", value="relational_betrayal"),
        ),
        "touched_dimensions": frozenset({"trust_edge", "idiom_registry"}),
    },
    "所以": {
        "op_id": "op_idiom_suoyi",
        "skins": {"zh": "所以", "en": "therefore_reason", "sym": "Idiom(所以)"},
        "cluster": "合",
        "literal_sequence": ("所", "以"),
        "extra_conditions": ("antecedent_reason_clause",),
        "dropped_structure": ("patient_nominalizer_所", "instrumental_preposition_以"),
        "added_effects": ("causal_consequence_marker",),
        "stratum": "S1",
        "provenance": "wenli5_compound_reification",
        "effects": (
            EffectSpec("set_view", target="discourse", key="causal_connective", value="suoyi"),
        ),
        "touched_dimensions": frozenset({"causal_connective"}),
    },
    "自然": {
        "op_id": "op_idiom_ziran",
        "skins": {"zh": "自然", "en": "self_so_nature", "sym": "Idiom(自然)"},
        "cluster": "化",
        "literal_sequence": ("自", "然"),
        "extra_conditions": ("absence_of_external_coercion",),
        "dropped_structure": ("reflexive_pronoun_自", "assertive_particle_然"),
        "added_effects": ("endogenous_unfolding_mode",),
        "stratum": "S2",
        "provenance": "wenli5_compound_reification",
        "effects": (
            EffectSpec("set_attr", target="system", key="unfolding_mode", value="endogenous"),
        ),
        "touched_dimensions": frozenset({"unfolding_mode"}),
    },
    "众生": {
        "op_id": "op_idiom_zhongsheng",
        "skins": {"zh": "众生", "en": "all_living_beings", "sym": "Idiom(众生)"},
        "cluster": "形",
        "literal_sequence": ("众", "生"),
        "extra_conditions": ("sentient_plurality_scope",),
        "dropped_structure": ("bare_cardinality_众", "bare_generation_生"),
        "added_effects": ("sentient_ensemble_carrier",),
        "stratum": "S2",
        "provenance": "wenli5_compound_reification",
        "effects": (
            EffectSpec("add_entity", target="sentient_ensemble"),
            EffectSpec("set_attr", target="sentient_ensemble", key="scope", value="plural_living"),
        ),
        "touched_dimensions": frozenset({"sentient_ensemble"}),
    },
    "如实": {
        "op_id": "op_idiom_rushi",
        "skins": {"zh": "如实", "en": "as_it_actually_is", "sym": "Idiom(如实)"},
        "cluster": "界",
        "literal_sequence": ("如", "实"),
        "extra_conditions": ("finite_observation_calibration",),
        "dropped_structure": ("open_ru_locus", "raw_concrete_实"),
        "added_effects": ("fidelity_observation_tag",),
        "stratum": "S2",
        "provenance": "wenli5_compound_reification:FW1_bounded",
        "effects": (
            EffectSpec("set_view", target="observer", key="fidelity_mode", value="ru_shi_finite"),
        ),
        "touched_dimensions": frozenset({"fidelity_mode"}),
    },
    "生生": {
        "op_id": "op_idiom_shengsheng",
        "skins": {"zh": "生生", "en": "open_life_generation", "sym": "∅_dyn(生生)"},
        "cluster": "界",
        "literal_sequence": ("生", "生"),
        "extra_conditions": ("normative_openness_stance_FW2",),
        "dropped_structure": ("bare_biological_replication",),
        "added_effects": ("normative_orientation_shengsheng_S3",),
        "stratum": "S3",
        "provenance": "wenli5_compound_reification:FW2_isolated_S3",
        "effects": (
            EffectSpec("add_commitment", target="orient_life_open", value="S3_normative"),
            EffectSpec("set_view", target="normative", key="生生", value="open_future_stance"),
        ),
        "touched_dimensions": frozenset({"normative_stance"}),
    },
    "生命": {
        "op_id": "op_idiom_shengming",
        "skins": {"zh": "生命", "en": "life_dynamics_neutral", "sym": "Sys(生命)"},
        "cluster": "形",
        "literal_sequence": ("生", "命"),
        "extra_conditions": ("dissipative_open_persistence",),
        "dropped_structure": ("abstract_generation_生", "command_fate_命"),
        "added_effects": ("neutral_dynamical_life_carrier_S1",),
        "stratum": "S1",
        "provenance": "wenli5_compound_reification:S1_neutral_anchor",
        "lean_anchors": ("Becoming.Kernel.DissipativeOpen.DissipativeSystem",),
        "effects": (
            EffectSpec("add_entity", target="living_system"),
            EffectSpec("set_attr", target="living_system", key="neutral_dynamical_carrier", value=True),
        ),
        "touched_dimensions": frozenset({"living_system"}),
    },
})


# ---------------------------------------------------------------------------
# Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ReificationRecord:
    """Immutable ledger entry recording each ``GrowingOperatorSet.reify()`` growth."""

    op_id: str
    stratum: Stratum
    skins: Mapping[str, str]
    idiom_delta: IdiomDelta
    provenance: str
    overall_certification: str = CERTIFICATION_FIREWALL

    def __post_init__(self) -> None:
        if self.overall_certification != CERTIFICATION_FIREWALL:
            raise FiniteLogCertificationError(
                f"ReificationRecord must preserve {CERTIFICATION_FIREWALL!r}, got {self.overall_certification!r}"
            )
        object.__setattr__(
            self,
            "skins",
            MappingProxyType({str(k): str(v) for k, v in sorted(self.skins.items())}),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "op_id": self.op_id,
            "stratum": self.stratum.value,
            "skins": dict(self.skins),
            "idiom_delta": self.idiom_delta.to_dict(),
            "provenance": self.provenance,
            "overall_certification": CERTIFICATION_FIREWALL,
        }


@dataclass(frozen=True, slots=True)
class ScenarioSpec:
    """Self-contained Thought Microscope scenario runnable in ``zh``, ``en``, and ``sym``."""

    name: str
    title_zh: str
    title_en: str
    summary_zh: str
    summary_en: str
    flagship: bool
    initial_space: SituationSpace
    operators: tuple[OperatorSpec, ...]
    tokens_by_script: Mapping[str, tuple[str, ...]]
    expected_highlights: tuple[str, ...] = ()
    variants: Mapping[str, tuple[OperatorSpec, ...]] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("ScenarioSpec.name must be non-empty")
        tb = {
            str(k): tuple(str(t) for t in v)
            for k, v in sorted(self.tokens_by_script.items())
        }
        object.__setattr__(self, "tokens_by_script", MappingProxyType(tb))
        vars_norm = {
            str(k): tuple(v)
            for k, v in sorted(self.variants.items())
        }
        object.__setattr__(self, "variants", MappingProxyType(vars_norm))

    def to_dict(self, *, include_traces: bool = False) -> dict[str, Any]:
        out: dict[str, Any] = {
            "name": self.name,
            "title_zh": self.title_zh,
            "title_en": self.title_en,
            "summary_zh": self.summary_zh,
            "summary_en": self.summary_en,
            "flagship": self.flagship,
            "tokens_by_script": {k: list(v) for k, v in self.tokens_by_script.items()},
            "operator_ids": [op.op_id for op in self.operators],
            "expected_highlights": list(self.expected_highlights),
            "variants": sorted(self.variants.keys()),
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }
        if include_traces:
            engine = MicroscopeEngine()
            out["trace_zh"] = engine.run(self.initial_space, self.operators, script="zh").to_dict()
        return out


# ---------------------------------------------------------------------------
# Primitive Operator Construction
# ---------------------------------------------------------------------------


def _make_primitive_operators() -> tuple[tuple[OperatorSpec, bool], ...]:
    """Return ``((OperatorSpec, is_immutable_s1_core), ...)`` across the 5 clusters."""
    specs: list[tuple[OperatorSpec, bool]] = []

    def add(op: OperatorSpec, *, core_s1: bool = False) -> None:
        specs.append((op, core_s1))

    # --- Cluster 化: Evolution, Causation, Intervention, Dynamics ---
    add(
        OperatorSpec(
            op_id="op_transform",
            skins={"zh": "化", "en": "transform", "sym": "τ:A→B"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"phase_state"}),
            effects=(EffectSpec("set_attr", target="system", key="transformed", value=True),),
            lean_anchors=("Becoming.Kernel.Modal.Transition",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_intervene_cause",
            skins={"zh": "使", "en": "cause", "sym": "do(→)"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"coupling", "basin"}),
            effects=(
                EffectSpec("add_edge", target="agent", key="coupled_to", value="water_vessel"),
                EffectSpec("set_attr", target="water_vessel", key="intervened", value=True),
                EffectSpec("resource_step", target="basin", value={"draw": 2, "supply": 3}),
            ),
            lean_anchors=("Becoming.Kernel.DissipativeOpen.Step",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_reverse",
            skins={"zh": "反", "en": "invert", "sym": "σ⁻¹"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"polarity"}),
            effects=(EffectSpec("set_attr", target="system", key="inverted", value=True),),
            lean_anchors=("StructuralBasis.MinimalGenerators.core_not_independent",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_consume",
            skins={"zh": "耗", "en": "drain", "sym": "Δ⁻"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"reserve_balance"}),
            effects=(EffectSpec("resource_step", target="reserve", value={"draw": 4, "supply": 1}),),
            lean_anchors=("Becoming.Kernel.DissipativeOpen.DissipativeSystem",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_replenish",
            skins={"zh": "补", "en": "supply", "sym": "Δ⁺"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"basin"}),
            effects=(EffectSpec("resource_step", target="basin", value={"draw": 1, "supply": 4}),),
            lean_anchors=("Becoming.Kernel.DissipativeOpen.DissipativeSystem",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_grasp",
            skins={"zh": "抓", "en": "grasp", "sym": "Hold(x)"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"rope_coupling", "free_move"}),
            effects=(
                EffectSpec("add_edge", target="actor", key="holds", value="rope"),
                EffectSpec("set_attr", target="rope", key="stabilized", value=True),
            ),
        ),
        core_s1=True,
    )

    # --- Polymorphic 打 and Retroactive Disambiguators ---
    add(
        OperatorSpec(
            op_id="op_da_poly",
            skins={"zh": "打", "en": "da_poly", "sym": "Π_da"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "action_mode"}),
            branch_expansions=(
                BranchExpansion(
                    branch_id="draw_water",
                    label="打水",
                    token="打",
                    weight_factor=Fraction(1, 1),
                    extra_attrs={"da_context": {"sense": "draw_water"}, "well": {"water_drawn": True}},
                ),
                BranchExpansion(
                    branch_id="call_phone",
                    label="打电话",
                    token="打",
                    weight_factor=Fraction(1, 1),
                    extra_attrs={"da_context": {"sense": "call_phone"}, "phone": {"call_active": True}},
                ),
                BranchExpansion(
                    branch_id="discount_price",
                    label="打折",
                    token="打",
                    weight_factor=Fraction(1, 1),
                    extra_attrs={
                        "da_context": {"sense": "discount_price"},
                        "goods": {"price_ratio": Fraction(4, 5)},
                    },
                ),
                BranchExpansion(
                    branch_id="strike",
                    label="打击",
                    token="打",
                    weight_factor=Fraction(1, 1),
                    extra_attrs={"da_context": {"sense": "strike"}, "target": {"impact": True}},
                ),
            ),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_da_water",
            skins={"zh": "打水", "en": "draw_water", "sym": "Π_da∘water"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "well_water"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "draw_water"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="draw_water"),
                EffectSpec("add_edge", target="actor", key="draws_from", value="well"),
                EffectSpec("resource_step", target="well_water", value={"draw": 1, "supply": 2}),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_da_phone",
            skins={"zh": "打电话", "en": "call_phone", "sym": "Π_da∘phone"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "telecom_channel"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "call_phone"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="call_phone"),
                EffectSpec("add_edge", target="actor", key="calls_via", value="phone"),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_da_discount",
            skins={"zh": "打折", "en": "discount_price", "sym": "Π_da∘disc"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "pricing"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "discount_price"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="discount_price"),
                EffectSpec("set_attr", target="goods", key="price_ratio", value=Fraction(4, 5)),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_da_strike",
            skins={"zh": "打击", "en": "strike_action", "sym": "Π_da∘hit"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "impact"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "strike"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="strike"),
                EffectSpec("add_edge", target="actor", key="strikes", value="target"),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_water_obj",
            skins={"zh": "水", "en": "water", "sym": "Obj(H2O)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "well_water"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "draw_water"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="draw_water"),
                EffectSpec("add_edge", target="actor", key="draws_from", value="well"),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_phone_obj",
            skins={"zh": "电话", "en": "phone", "sym": "Obj(Tel)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "telecom_channel"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "call_phone"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="call_phone"),
                EffectSpec("add_edge", target="actor", key="calls_via", value="phone"),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_discount_obj",
            skins={"zh": "折", "en": "discount_unit", "sym": "Obj(Disc)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"da_sense", "pricing"}),
            filter_fn=lambda w: w.get_attr("da_context", "sense") in (None, "discount_price"),
            effects=(
                EffectSpec("set_attr", target="da_context", key="sense", value="discount_price"),
                EffectSpec("set_attr", target="goods", key="price_ratio", value=Fraction(4, 5)),
            ),
        )
    )

    # --- Cluster 形: Reification, Carriers, Boundaries, Coarsening ---
    add(
        OperatorSpec(
            op_id="op_reify_body",
            skins={"zh": "体", "en": "carrier", "sym": "Obj(τ)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"carrier_body"}),
            effects=(EffectSpec("add_entity", target="carrier_body"),),
            lean_anchors=("Becoming.Kernel.Modal.Carrier",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_lake_carrier",
            skins={"zh": "湖", "en": "lake_carrier", "sym": "Carrier(Lake)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"lake_carrier"}),
            # Explicitly ZERO coarsen_spec: bare carrier noun must never falsely trigger FiberSplit!
            coarsen_spec=None,
            effects=(EffectSpec("set_attr", target="lake_carrier", key="referenced", value=True),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_boundary_cut",
            skins={"zh": "界", "en": "boundary", "sym": "∂(A|B)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"boundary_partition"}),
            effects=(
                EffectSpec(
                    "create_boundary",
                    target="treatment_zone",
                    value={
                        "inside": ["water_vessel"],
                        "outside": ["env"],
                        "interface": ["sensor"],
                    },
                ),
            ),
            lean_anchors=("BoundaryCalculus.BoundaryCut",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_fix_form",
            skins={"zh": "定", "en": "stabilize", "sym": "Fix(x)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"stability"}),
            effects=(EffectSpec("set_attr", target="system", key="stabilized", value=True),),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_measure",
            skins={"zh": "量", "en": "measure", "sym": "μ(x)"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"measure_scale"}),
            effects=(EffectSpec("set_attr", target="system", key="measured", value=True),),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_catch_only_quotient",
            skins={"zh": "只看渔获量", "en": "catch_only_proxy", "sym": "π_catch"},
            cluster="形",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"boat_view"}),
            coarsen_spec=CoarsenSpec(
                observer_id="boat_observer",
                view_key="catch_summary",
                projection_attrs=(("boat", "catch_tons"),),
                monitored_predicates=("boat.catch_tons",),
                unread_predicates=(
                    PredicateCheck(
                        pred_id="mussel_survives",
                        kind="custom",
                        predicate_fn=lambda s: bool(
                            s.get_attr("lake_a", "mussel_alive", False)
                            or s.get_attr("lake_b", "mussel_alive", False)
                        ),
                    ),
                ),
                dropped_keys=("mussel_alive", "oxygen_mg_l"),
            ),
            lean_anchors=("Becoming.Kernel.Modal.FiberSplit",),
        )
    )
    add(
        OperatorSpec(
            op_id="op_drain_lakes",
            skins={"zh": "过度捕抽", "en": "drain_lakes", "sym": "P2(draw>supply)"},
            cluster="化",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"lake_a_reserve", "lake_b_reserve"}),
            effects=(
                EffectSpec("resource_step", target="lake_a_reserve", value={"draw": 3, "supply": 4}),
                EffectSpec("resource_step", target="lake_b_reserve", value={"draw": 7, "supply": 4}),
            ),
            lean_anchors=("Becoming.Kernel.DissipativeOpen.reserve_floor",),
        )
    )

    # --- Cluster 关: Observation, Relations, 如 Fibers, De Se ---
    add(
        OperatorSpec(
            op_id="op_observe_quotient",
            skins={"zh": "观", "en": "observe", "sym": "Obs(x)"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"observer_view"}),
            # Passive observation: projects vessel level, never mutates ground attrs or resources
            coarsen_spec=CoarsenSpec(
                observer_id="observer",
                view_key="level_summary",
                projection_attrs=(("water_vessel", "level"),),
                monitored_predicates=("water_vessel.level",),
                unread_predicates=(
                    PredicateCheck(
                        pred_id="water_clean",
                        kind="attr",
                        target="water_vessel",
                        key="purity",
                        expected="clean",
                    ),
                ),
                dropped_keys=("purity", "turbidity"),
            ),
            lean_anchors=("Becoming.Kernel.Modal.closed_iff_respects",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_passive_observe_clean",
            skins={"zh": "静观", "en": "passive_observe", "sym": "Obs_0(x)"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"observer_view"}),
            effects=(EffectSpec("set_view", target="observer", key="watched", value=True),),
            lean_anchors=("Becoming.Kernel.Modal.closed_iff_respects",),
        )
    )
    add(
        OperatorSpec(
            op_id="op_ru_bare",
            skins={"zh": "如", "en": "ru_open", "sym": "?op_如"},
            cluster="关",
            stratum=Stratum.S1,
            # Does NOT resolve `ru_unmapped_locus`: explicitly preserves OPEN_LOCUS per Rule 2
            touched_dimensions=frozenset(),
            unmapped_tokens=("如",),
            effects=(EffectSpec("mark_open_locus", target="ru_unmapped_locus"),),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_ru_jia",
            skins={"zh": "如[假]", "en": "if_suppose", "sym": "□_cond"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"conditional_guard"}),
            preconditions=(
                PreconditionSpec(
                    cond_id="suppose_rope_taut",
                    kind="attr",
                    target="rope",
                    key="taut",
                    expected=True,
                    mode="suspend",
                    detail="Conditional guard checks whether rope is taut before stabilizing.",
                ),
            ),
            effects=(EffectSpec("set_view", target="conditional", key="suppose_guard", value=True),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_ru_si",
            skins={"zh": "如[似]", "en": "like_analog", "sym": "≅_proj"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"analogy_projection"}),
            effects=(
                EffectSpec("add_edge", target="model_a", key="analogous_to", value="model_b"),
                EffectSpec("set_view", target="analogy", key="structural_similarity", value=True),
            ),
        )
    )
    add(
        OperatorSpec(
            op_id="op_ru_li",
            skins={"zh": "如[例]", "en": "for_example", "sym": "∃_ex"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"exemplar_witness"}),
            effects=(EffectSpec("set_view", target="exemplar", key="witness_bound", value=True),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_ru_shi",
            skins={"zh": "如[实]", "en": "as_is_fidelity", "sym": "≡_fid"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"fidelity_alignment"}),
            effects=(EffectSpec("set_view", target="fidelity", key="exact_match", value=True),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_ru_yuan",
            skins={"zh": "愿[S3]", "en": "wish_normative", "sym": "∅_dyn(愿)"},
            cluster="界",
            stratum=Stratum.S3,
            touched_dimensions=frozenset({"normative_wish"}),
            effects=(EffectSpec("add_commitment", target="wish_orientation", value="S3_normative"),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_connect",
            skins={"zh": "关", "en": "relate", "sym": "R(x,y)"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"relation_edge"}),
            effects=(EffectSpec("add_edge", target="source", key="relates_to", value="target"),),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_inflow_this",
            skins={"zh": "此", "en": "this_locus", "sym": "ι_here"},
            cluster="关",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"de_se_index"}),
            effects=(EffectSpec("set_view", target="de_se", key="anchor", value="here_now"),),
        ),
        core_s1=True,
    )

    # --- Cluster 合: Compositional Algebra, Logic, P3 Gluing ---
    add(
        OperatorSpec(
            op_id="op_compose",
            skins={"zh": "合", "en": "compose", "sym": "∘"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"composition_chain"}),
            effects=(EffectSpec("set_view", target="composer", key="composed", value=True),),
            lean_anchors=("CognitiveGrammar.wall3_k1_app_pi_independent",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_negate",
            skins={"zh": "不", "en": "not", "sym": "¬"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"polarity"}),
            effects=(EffectSpec("set_view", target="logic", key="negated", value=True),),
            lean_anchors=("StructuralBasis.MinimalGenerators.core_not_independent",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_conjoin",
            skins={"zh": "且", "en": "and", "sym": "∧"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"conjunction"}),
            effects=(EffectSpec("set_view", target="logic", key="conjoined", value=True),),
            lean_anchors=("CognitiveGrammar.wall3_k3_prod_sym_independent",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_glue_check",
            skins={"zh": "贯", "en": "glue", "sym": "Glue(P3)"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"p3_gluing"}),
            gluing_constraints=(
                GluingConstraint(
                    constraint_id="basin_joint_balance",
                    contexts=("basin",),
                    kind="joint_resource_balance",
                    resource_ids=("basin",),
                ),
            ),
            lean_anchors=("CatClosure.SheafGluing.glues_iff_compatible_family",),
        ),
        core_s1=True,
    )
    add(
        OperatorSpec(
            op_id="op_shared_lake_glue",
            skins={"zh": "联湖核", "en": "basin_glue", "sym": "Glue(Basin)"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"p3_gluing", "basin_governance"}),
            gluing_constraints=(
                GluingConstraint(
                    constraint_id="two_lakes_policy_compatibility",
                    contexts=("ctx_a", "ctx_b"),
                    kind="shared_interface_eq",
                    shared_key="policy",
                ),
                GluingConstraint(
                    constraint_id="two_lakes_joint_reserve_cap",
                    contexts=("lake_a_reserve", "lake_b_reserve"),
                    kind="joint_resource_balance",
                    shared_key="basin_cap",
                    resource_ids=("lake_a_reserve", "lake_b_reserve"),
                ),
            ),
            lean_anchors=("CatClosure.SheafGluing.glues_iff_compatible_family",),
        )
    )
    add(
        OperatorSpec(
            op_id="op_mobius_glue",
            skins={"zh": "环粘", "en": "mobius_glue", "sym": "Glue(Möbius)"},
            cluster="合",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"mobius_holonomy"}),
            gluing_constraints=(
                GluingConstraint(
                    constraint_id="mobius_tri_cycle_global_section",
                    contexts=("chart_12", "chart_23", "chart_31"),
                    kind="custom",
                    check_fn=_check_mobius_tri_cycle,
                ),
            ),
            lean_anchors=("CatClosure.SheafGluing.glues_iff_compatible_family",),
        )
    )

    # --- Cluster 界: Dual Firewalls, Monitors, MetaForks, Isolated S3/U ---
    add(
        OperatorSpec(
            op_id="op_monitor_yan",
            skins={"zh": "验", "en": "monitor", "sym": "Mon_FW1"},
            cluster="界",
            stratum=Stratum.S2,
            touched_dimensions=frozenset({"finite_monitor"}),
            effects=(EffectSpec("set_view", target="monitor", key="finite_window_verdict", value="undecided_u"),),
        )
    )
    add(
        OperatorSpec(
            op_id="op_gloss_du",
            skins={"zh": "读", "en": "reading_gloss_u", "sym": "[U]gloss"},
            cluster="界",
            stratum=Stratum.U,
            touched_dimensions=frozenset({"reading_gloss"}),
            # Stratum U cannot carry dynamical effects, transition_fn, or lean_anchors
        )
    )
    add(
        OperatorSpec(
            op_id="op_metafork_dang",
            skins={"zh": "当", "en": "dang_metafork", "sym": "Fork(当)"},
            cluster="界",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"cp1_slot_当"}),
            branch_expansions=(
                BranchExpansion(
                    branch_id="dang_at_ji",
                    label="当@即",
                    token="当",
                    weight_factor=Fraction(1, 1),
                    extra_views={"cp1_meta_fork": {"当": "即_logical_iff", "stratum": "S1"}},
                ),
                BranchExpansion(
                    branch_id="dang_at_jin",
                    label="当@今",
                    token="当",
                    weight_factor=Fraction(1, 1),
                    extra_views={"cp1_meta_fork": {"当": "今_temporal_now", "stratum": "S1"}},
                ),
            ),
            effects=(
                EffectSpec(
                    "set_view",
                    target="fw2_guard",
                    key="当@应",
                    value="blocked_from_S1_isolated_to_S3",
                ),
            ),
            lean_anchors=("StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2",),
        )
    )
    add(
        OperatorSpec(
            op_id="op_metafork_chang",
            skins={"zh": "常", "en": "chang_metafork", "sym": "Fork(常)"},
            cluster="界",
            stratum=Stratum.S1,
            touched_dimensions=frozenset({"cp1_slot_常"}),
            branch_expansions=(
                BranchExpansion(
                    branch_id="chang_freq",
                    label="常@频",
                    token="常",
                    weight_factor=Fraction(1, 1),
                    extra_views={"cp1_meta_fork": {"常": "frequent_aspect", "stratum": "S1"}},
                ),
                BranchExpansion(
                    branch_id="chang_invariant",
                    label="常@恒",
                    token="常",
                    weight_factor=Fraction(1, 1),
                    extra_views={"cp1_meta_fork": {"常": "invariant_law", "stratum": "S1"}},
                ),
            ),
        )
    )

    # --- Literal 2-glyph comparison atoms for Idiom Reification (东西, 风流, 出卖) ---
    literal_atoms: tuple[tuple[str, str, str, str, str, str, Any], ...] = (
        ("op_lit_dong", "东", "east", "Dir(E)", "关", "direction_east", "east"),
        ("op_lit_xi", "西", "west", "Dir(W)", "关", "direction_west", "west"),
        ("op_lit_feng", "风", "wind", "Air(Flow)", "化", "wind_vector", "gusting"),
        ("op_lit_liu", "流", "flow", "Flow(x)", "化", "fluid_flow", "steady"),
        ("op_lit_chu", "出", "exit", "Out(x)", "化", "outward_motion", "out"),
        ("op_lit_mai", "卖", "sell", "Trade(Sell)", "关", "commercial_sale", "exchange"),
        ("op_lit_suo", "所", "patient_rel", "K2.Patient", "合", "patient_slot", "patient"),
        ("op_lit_yi", "以", "by_means", "By(Means)", "关", "means_slot", "instrument"),
        ("op_lit_zi", "自", "self_src", "Self(x)", "关", "reflexive_src", "self"),
        ("op_lit_ran", "然", "so_assert", "Assert(so)", "合", "assertive_so", True),
        ("op_lit_zhong", "众", "plural", "Many(x)", "形", "plurality", "many"),
        ("op_lit_sheng", "生", "arise", "Gen(x)", "化", "generation", "arising"),
        ("op_lit_shi", "实", "concrete_finite", "Finite(x)", "形", "finite_concrete", True),
        ("op_lit_ming", "命", "mandate", "Fate(x)", "形", "mandate_form", "bound"),
        ("op_lit_gua", "寡", "few_scarce", "Card(Few)", "形", "scarcity", "few"),
        ("op_lit_qi", "其", "its_pron", "Pron(its)", "关", "anaphor", "its"),
    )
    for op_id, zh, en, sym, cluster, key, val in literal_atoms:
        add(
            OperatorSpec(
                op_id=op_id,
                skins={"zh": zh, "en": en, "sym": sym},
                cluster=cluster,
                stratum=Stratum.S1,
                touched_dimensions=frozenset({f"literal_{key}"}),
                effects=(EffectSpec("set_attr", target="literal_frame", key=key, value=val),),
            )
        )

    return tuple(specs)


def _check_mobius_tri_cycle(situation: Situation) -> tuple[bool, str]:
    """Check ``MobiusTriCycle``: every local chart passes, yet global 3-cycle holonomy is ``-1``."""
    c12 = situation.get_attr("chart_12", "sign", 1)
    c23 = situation.get_attr("chart_23", "sign", 1)
    c31 = situation.get_attr("chart_31", "sign", 1)
    local_ok = (
        bool(situation.get_attr("chart_12", "local_ok", True))
        and bool(situation.get_attr("chart_23", "local_ok", True))
        and bool(situation.get_attr("chart_31", "local_ok", True))
    )
    if not local_ok:
        return False, "MobiusTriCycle local chart invalidated"
    holonomy = int(c12) * int(c23) * int(c31)
    if holonomy < 0:
        return (
            False,
            f"MobiusTriCycle local charts (12,23,31) all green, but global 3-cycle holonomy={holonomy} (¬ GlobalSection)",
        )
    return True, "GlobalSection intact"


# ---------------------------------------------------------------------------
# GrowingOperatorSet
# ---------------------------------------------------------------------------


class GrowingOperatorSet:
    """Self-growing script-agnostic operator registry enforcing epistemic firewalls."""

    def __init__(self, *, include_default_primitives: bool = True) -> None:
        self._operators: dict[str, OperatorSpec] = {}
        self._core_s1_ids: set[str] = set()
        self._core_s1_skins: dict[tuple[str, str], str] = {}
        self._skin_index: dict[tuple[str, str], str] = {}
        self._reification_history: list[ReificationRecord] = []

        if include_default_primitives:
            for op, is_core in _make_primitive_operators():
                self._insert_operator(op, is_core_s1=is_core)
            self._register_builtin_idioms()

    def _insert_operator(self, op: OperatorSpec, *, is_core_s1: bool = False) -> None:
        validate_operator_firewall(op)
        self._operators[op.op_id] = op
        if is_core_s1 and op.stratum is Stratum.S1:
            self._core_s1_ids.add(op.op_id)
            for script in VALID_SCRIPTS:
                skin = op.skin_for(script)
                self._core_s1_skins[(script, skin)] = op.op_id
        for script in VALID_SCRIPTS:
            skin = op.skin_for(script)
            self._skin_index[(script, skin)] = op.op_id

    def _register_builtin_idioms(self) -> None:
        for zh_name, spec in IDIOM_REIFICATION_SPECS.items():
            self.reify(
                op_id=spec["op_id"],
                skins=spec["skins"],
                literal_sequence=spec["literal_sequence"],
                extra_conditions=spec["extra_conditions"],
                dropped_structure=spec["dropped_structure"],
                added_effects=spec["added_effects"],
                stratum=spec["stratum"],
                provenance=spec["provenance"],
                lean_anchors=spec.get("lean_anchors", ()),
                cluster=spec["cluster"],
                effects=spec.get("effects", ()),
                touched_dimensions=spec.get("touched_dimensions", ()),
            )

    @property
    def core_s1_ids(self) -> frozenset[str]:
        """Immutable ``S1`` core operator IDs protected by ``E_S1_IMMUTABLE``."""
        return frozenset(self._core_s1_ids)

    @property
    def operator_ids(self) -> tuple[str, ...]:
        """Sorted tuple of registered operator IDs."""
        return tuple(sorted(self._operators.keys()))

    @property
    def reification_history(self) -> tuple[ReificationRecord, ...]:
        """Ordered ledger of all reified compound operators."""
        return tuple(self._reification_history)

    def has(self, op_id_or_skin: str, *, script: str | None = None) -> bool:
        """Return True iff ``op_id_or_skin`` resolves in this operator set."""
        return self.get(op_id_or_skin, script=script) is not None

    def get(self, op_id_or_skin: str, *, script: str | None = None) -> OperatorSpec | None:
        """Lookup an ``OperatorSpec`` by canonical ``op_id`` or script skin."""
        if op_id_or_skin in self._operators:
            return self._operators[op_id_or_skin]
        if script is not None:
            if script not in VALID_SCRIPTS:
                raise ValueError(f"Invalid script {script!r}; expected one of {VALID_SCRIPTS!r}")
            op_id = self._skin_index.get((script, op_id_or_skin))
            if op_id is not None:
                return self._operators.get(op_id)
        for sc in VALID_SCRIPTS:
            op_id = self._skin_index.get((sc, op_id_or_skin))
            if op_id is not None:
                return self._operators.get(op_id)
        return None

    def require(self, op_id_or_skin: str, *, script: str | None = None) -> OperatorSpec:
        """Lookup an ``OperatorSpec`` or raise ``KeyError``."""
        found = self.get(op_id_or_skin, script=script)
        if found is None:
            raise KeyError(f"Unknown operator {op_id_or_skin!r} (script={script!r})")
        return found

    def list_operators(
        self,
        *,
        cluster: str | None = None,
        stratum: Stratum | str | None = None,
        reified_only: bool = False,
    ) -> tuple[OperatorSpec, ...]:
        """Return filtered operators ordered by ``op_id``."""
        target_stratum = None if stratum is None else _coerce_stratum(stratum, "stratum")
        out: list[OperatorSpec] = []
        for op_id in sorted(self._operators.keys()):
            op = self._operators[op_id]
            if cluster is not None and op.cluster != cluster:
                continue
            if target_stratum is not None and op.stratum is not target_stratum:
                continue
            if reified_only and op.idiom_delta is None:
                continue
            out.append(op)
        return tuple(out)

    def register_external(self, op: OperatorSpec, *, allow_s1: bool = False) -> OperatorSpec:
        """Register a pre-built ``OperatorSpec`` (e.g. from ``WENLI5``) with firewall enforcement."""
        validate_operator_firewall(op)
        if op.op_id in self._core_s1_ids:
            raise S1ImmutableError(f"Cannot overwrite immutable S1 core operator {op.op_id!r}")
        for script in VALID_SCRIPTS:
            skin = op.skin_for(script)
            owner = self._core_s1_skins.get((script, skin))
            if owner is not None and owner != op.op_id:
                raise S1ImmutableError(
                    f"Cannot overwrite immutable S1 skin {skin!r} ({script}) owned by {owner!r}"
                )
        if op.stratum is Stratum.S1 and not allow_s1:
            raise S1ImmutableError(
                f"External registration of S1 operator {op.op_id!r} requires explicit allow_s1=True"
            )
        self._insert_operator(op, is_core_s1=False)
        return op

    def reify(
        self,
        op_id: str,
        skins: Mapping[str, str],
        literal_sequence: Sequence[str],
        extra_conditions: Sequence[str] = (),
        dropped_structure: Sequence[str] = (),
        added_effects: Sequence[str] = (),
        stratum: Stratum | str = Stratum.S2,
        provenance: str = "",
        lean_anchors: Sequence[str] = (),
        *,
        cluster: str = "合",
        effects: Sequence[EffectSpec] = (),
        preconditions: Sequence[PreconditionSpec] = (),
        touched_dimensions: Iterable[str] = (),
        coarsen_spec: CoarsenSpec | None = None,
        gluing_constraints: Sequence[GluingConstraint] = (),
        entails_strata: Iterable[Stratum | str] = (),
        mutates_s1: bool = False,
        certify_eternal: bool = False,
        overall_certification: str = CERTIFICATION_FIREWALL,
    ) -> OperatorSpec:
        """Reify a compound sequence into a first-class operator in ``GrowingOperatorSet``.

        Enforces:
        - ``E_S1_IMMUTABLE``: never overwrites immutable ``S1`` core operators or skins.
        - ``E_FW2_BLOCK``: isolates ``S3``/``U`` operators, rejects non-empty
          ``lean_anchors`` on ``S3``/``U``, and blocks smuggling between ``S3``/``U``
          and ``S1``/``S2``.
        - ``NEVER_CERTIFIED_BY_FINITE_LOGS``: refuses any claim of eternal safety
          from finite empirical logs.
        """
        if certify_eternal or overall_certification != CERTIFICATION_FIREWALL:
            raise FiniteLogCertificationError(
                "reify() cannot certify eternal safety from finite composition logs"
            )
        if not isinstance(op_id, str) or not op_id.strip():
            raise ValueError("reify() requires a non-empty op_id")
        if cluster not in VALID_CLUSTERS:
            raise ValueError(f"Invalid cluster {cluster!r}; expected one of {VALID_CLUSTERS!r}")

        coerced_stratum = _coerce_stratum(stratum, "reify.stratum")
        anchors_tuple = tuple(str(a) for a in lean_anchors)
        entails_set = frozenset(_coerce_stratum(s, "reify.entails_strata") for s in entails_strata)

        # Normalize skins and require full zh/en/sym coverage
        _reject_float_recursive(skins, "reify.skins")
        skins_norm = {str(k): str(v) for k, v in skins.items()}
        for req_script in VALID_SCRIPTS:
            if not skins_norm.get(req_script):
                raise ValueError(f"reify({op_id!r}) requires non-empty skin for script {req_script!r}")

        # E_S1_IMMUTABLE checks
        if op_id in self._core_s1_ids:
            raise S1ImmutableError(f"Cannot overwrite immutable S1 core operator {op_id!r}")
        existing = self._operators.get(op_id)
        if existing is not None and existing.stratum is Stratum.S1:
            raise S1ImmutableError(f"Cannot overwrite existing S1 operator {op_id!r}")
        for req_script in VALID_SCRIPTS:
            skin_val = skins_norm[req_script]
            owner = self._core_s1_skins.get((req_script, skin_val))
            if owner is not None and owner != op_id:
                raise S1ImmutableError(
                    f"Skin {skin_val!r} ({req_script}) belongs to immutable S1 core operator {owner!r}"
                )
        if mutates_s1 and coerced_stratum is not Stratum.S1:
            raise S1ImmutableError(
                f"Stratum {coerced_stratum.value} reified operator {op_id!r} cannot mutate S1"
            )

        # E_FW2_BLOCK checks on stratum & provenance smuggling
        if coerced_stratum.forbid_lean_anchors and anchors_tuple:
            raise Firewall2Error(
                f"Stratum {coerced_stratum.value} reified operator {op_id!r} cannot claim lean_anchors"
            )
        if coerced_stratum in (Stratum.S3, Stratum.U):
            if Stratum.S1 in entails_set or Stratum.S2 in entails_set:
                raise Firewall2Error(
                    f"Stratum {coerced_stratum.value} operator {op_id!r} cannot entail S1/S2 dynamics"
                )
        if coerced_stratum in (Stratum.S1, Stratum.S2) and Stratum.S3 in entails_set:
            raise Firewall2Error(
                f"Stratum {coerced_stratum.value} operator {op_id!r} cannot auto-derive normative S3"
            )

        # Resolve literal sequence & block S3/U -> S1/S2 smuggling across literal constituents
        literal_op_ids: list[str] = []
        for tok in literal_sequence:
            tok_str = str(tok)
            resolved = self.get(tok_str)
            if resolved is not None:
                if coerced_stratum in (Stratum.S1, Stratum.S2) and resolved.stratum in (Stratum.S3, Stratum.U):
                    raise Firewall2Error(
                        f"Cannot smuggle {resolved.stratum.value} constituent {tok_str!r} into {coerced_stratum.value} operator {op_id!r}"
                    )
                if coerced_stratum is not Stratum.U and resolved.stratum is Stratum.U:
                    raise Firewall2Error(
                        f"Cannot import isolated U constituent {tok_str!r} into {coerced_stratum.value} operator {op_id!r}"
                    )
                literal_op_ids.append(resolved.op_id)
            else:
                literal_op_ids.append(tok_str)

        if not literal_op_ids:
            raise ValueError(f"reify({op_id!r}) requires a non-empty literal_sequence")

        # Build safe default effects appropriate to the operator's stratum
        effs_tuple = tuple(effects)
        if not effs_tuple:
            if coerced_stratum is Stratum.U:
                effs_tuple = ()
            elif coerced_stratum is Stratum.S3:
                effs_tuple = (
                    EffectSpec("add_commitment", target=f"normative:{op_id}", value="S3_normative"),
                    EffectSpec("set_view", target="normative", key=op_id, value=list(added_effects)),
                )
            else:
                effs_tuple = (
                    EffectSpec("set_attr", target="reified", key=op_id, value=True),
                    EffectSpec(
                        "set_view",
                        target="idiom_registry",
                        key=op_id,
                        value=list(added_effects) if added_effects else [op_id],
                    ),
                )

        # Enforce no S1-protected or dynamical smuggling on custom effects
        for eff in effs_tuple:
            if eff.kind in _S1_PROTECTED_EFFECT_KINDS and coerced_stratum is not Stratum.S1:
                raise S1ImmutableError(f"Reified {coerced_stratum.value} op {op_id!r} cannot emit {eff.kind!r}")
            if coerced_stratum in (Stratum.S3, Stratum.U) and eff.kind in _DYNAMICAL_EFFECT_KINDS:
                raise Firewall2Error(
                    f"Stratum {coerced_stratum.value} reified op {op_id!r} cannot emit dynamical effect {eff.kind!r}"
                )

        delta = IdiomDelta(
            literal_op_ids=tuple(literal_op_ids),
            extra_conditions=tuple(str(x) for x in extra_conditions),
            dropped_structure=tuple(str(x) for x in dropped_structure),
            added_effects=tuple(str(x) for x in added_effects),
            provenance=str(provenance) or f"reified:{CERTIFICATION_FIREWALL}",
        )

        touched = frozenset(str(d) for d in touched_dimensions)
        if not touched:
            touched = frozenset({"idiom_registry", op_id})

        new_op = OperatorSpec(
            op_id=op_id,
            skins=skins_norm,
            cluster=cluster,
            stratum=coerced_stratum,
            preconditions=tuple(preconditions),
            touched_dimensions=touched,
            effects=effs_tuple,
            coarsen_spec=coarsen_spec,
            gluing_constraints=tuple(gluing_constraints),
            lean_anchors=anchors_tuple,
            idiom_delta=delta,
            entails_strata=entails_set,
            mutates_s1=mutates_s1,
        )
        self._insert_operator(new_op, is_core_s1=False)
        self._reification_history.append(
            ReificationRecord(
                op_id=op_id,
                stratum=coerced_stratum,
                skins=skins_norm,
                idiom_delta=delta,
                provenance=delta.provenance,
            )
        )
        return new_op

    def export_reified_for_wenli_growth(
        self,
        op_id: str,
        *,
        horizon_id: str,
        target_struct_node: str = "经验展开",
        provenance_note: str = "",
        timestamp: str = "",
    ) -> dict[str, Any]:
        """Export a reified `S2` operator to the canonical `wenli_growth.py` `CalibratedEdge [S2]` schema."""
        from .wenli5_adapter import export_reified_operator_to_wenli_growth

        spec = self._operators.get(op_id)
        if spec is None:
            raise KeyError(f"Unknown operator {op_id!r} in GrowingOperatorSet")
        return export_reified_operator_to_wenli_growth(
            spec,
            horizon_id=horizon_id,
            target_struct_node=target_struct_node,
            provenance_note=provenance_note,
            timestamp=timestamp,
        )

    def tokenize(self, tokens_or_text: str | Sequence[str], script: str = "zh") -> tuple[str, ...]:
        """Normalize a token sequence or string into individual operator tokens."""
        if script not in VALID_SCRIPTS:
            raise ValueError(f"Invalid script {script!r}; expected one of {VALID_SCRIPTS!r}")
        if not isinstance(tokens_or_text, str):
            return tuple(str(t) for t in tokens_or_text if str(t).strip())

        raw = tokens_or_text.strip()
        if not raw:
            return ()
        parts = [p for p in _WHITESPACE_SPLIT_RE.split(raw) if p]
        if script != "zh":
            return tuple(parts)

        # Greedy longest-match over Chinese skins for contiguous CJK runs
        zh_skins = sorted(
            (skin for (sc, skin) in self._skin_index if sc == "zh" and skin),
            key=len,
            reverse=True,
        )
        out: list[str] = []
        for part in parts:
            if part in self._operators or ("zh", part) in self._skin_index:
                out.append(part)
                continue
            pos = 0
            while pos < len(part):
                matched = ""
                for candidate in zh_skins:
                    if part.startswith(candidate, pos):
                        matched = candidate
                        break
                if matched:
                    out.append(matched)
                    pos += len(matched)
                else:
                    out.append(part[pos])
                    pos += 1
        return tuple(out)

    def resolve_tokens(
        self,
        tokens_or_text: str | Sequence[str],
        script: str = "zh",
    ) -> tuple[OperatorSpec, ...]:
        """Resolve tokens into ``OperatorSpec``s, preserving unmapped tokens as ``OPEN_LOCUS``."""
        toks = self.tokenize(tokens_or_text, script=script)
        resolved: list[OperatorSpec] = []
        for tok in toks:
            found = self.get(tok, script=script)
            if found is not None:
                resolved.append(found)
            else:
                # Rule 2: unknown token is never discarded as dead; preserved as OPEN_LOCUS
                resolved.append(
                    OperatorSpec(
                        op_id=f"unmapped_yet:{tok}",
                        skins={"zh": tok, "en": f"unmapped:{tok}", "sym": f"?op_{tok}"},
                        cluster="关",
                        stratum=Stratum.S2,
                        touched_dimensions=frozenset(),
                        unmapped_tokens=(tok,),
                        effects=(EffectSpec("mark_open_locus", target=f"unmapped:{tok}"),),
                    )
                )
        return tuple(resolved)

    def compose_tokens(
        self,
        tokens_or_text: str | Sequence[str],
        script: str = "zh",
        *,
        initial_space: SituationSpace | None = None,
        engine: MicroscopeEngine | None = None,
    ) -> TraceResult:
        """Resolve ``tokens_or_text`` in ``script`` and execute ``MicroscopeEngine.run()``."""
        ops = self.resolve_tokens(tokens_or_text, script=script)
        space = initial_space if initial_space is not None else _default_composition_space(ops)
        eng = engine if engine is not None else MicroscopeEngine()
        return eng.run(space, ops, script=script)

    def get_scenario(self, name: str) -> ScenarioSpec:
        """Return a built-in scenario by ``name`` using operators from this set."""
        scenarios = _build_all_scenarios(self)
        if name not in scenarios:
            raise KeyError(f"Unknown scenario {name!r}; available: {sorted(scenarios.keys())}")
        return scenarios[name]

    def list_scenarios(self, *, flagship_only: bool = False) -> tuple[ScenarioSpec, ...]:
        """Return built-in scenarios in canonical order."""
        scenarios = _build_all_scenarios(self)
        ordered_names = FLAGSHIP_SCENARIO_NAMES if flagship_only else (
            FLAGSHIP_SCENARIO_NAMES + WENLI5_SCENARIO_NAMES
        )
        return tuple(scenarios[n] for n in ordered_names if n in scenarios)

    def run_scenario(
        self,
        name: str,
        script: str = "zh",
        *,
        variant: str | None = None,
        engine: MicroscopeEngine | None = None,
    ) -> TraceResult:
        """Execute a built-in scenario (or named variant) in ``script``."""
        scen = self.get_scenario(name)
        if variant is not None:
            if variant not in scen.variants:
                raise KeyError(f"Scenario {name!r} has no variant {variant!r}; available: {sorted(scen.variants)}")
            ops = scen.variants[variant]
        else:
            ops = scen.operators
        eng = engine if engine is not None else MicroscopeEngine()
        return eng.run(scen.initial_space, ops, script=script)

    def clone(self) -> GrowingOperatorSet:
        """Return an independent mutable copy preserving all primitives and reified operators."""
        copy = GrowingOperatorSet(include_default_primitives=False)
        for op_id in sorted(self._operators.keys()):
            copy._insert_operator(self._operators[op_id], is_core_s1=(op_id in self._core_s1_ids))
        copy._reification_history = list(self._reification_history)
        return copy

    def to_dict(self) -> dict[str, Any]:
        return {
            "operator_count": len(self._operators),
            "core_s1_count": len(self._core_s1_ids),
            "reification_count": len(self._reification_history),
            "operators": [self._operators[k].to_dict() for k in sorted(self._operators.keys())],
            "reification_history": [r.to_dict() for r in self._reification_history],
            "overall_certification": CERTIFICATION_FIREWALL,
        }


def _default_composition_space(ops: Sequence[OperatorSpec]) -> SituationSpace:
    """Build a domain-rich default ``SituationSpace`` for ad-hoc ``compose_tokens()`` calls."""
    all_u = bool(ops) and all(op.stratum is Stratum.U for op in ops)
    base_stratum = Stratum.U if all_u else Stratum.S1
    w0 = Situation(
        world_id="w0",
        entities=frozenset({
            "actor",
            "agent",
            "partner",
            "system",
            "water_vessel",
            "sensor",
            "well",
            "phone",
            "goods",
            "target",
            "rope",
            "model_a",
            "model_b",
            "boat",
            "lake_a",
            "lake_b",
            "chart_12",
            "chart_23",
            "chart_31",
        }),
        attrs={
            "water_vessel": {"level": 4, "purity": "clean"},
            "rope": {"taut": True},
            "boat": {"catch_tons": 12},
            "lake_a": {"mussel_alive": True},
            "chart_12": {"sign": 1, "local_ok": True},
            "chart_23": {"sign": 1, "local_ok": True},
            "chart_31": {"sign": -1, "local_ok": True},
        },
        edges=frozenset({("trusts", "actor", "partner")}),
        resources={
            "basin": ResourceBudget(storage=10, floor=3, draw=2, supply=3),
            "well_water": ResourceBudget(storage=6, floor=1, draw=0, supply=2),
            "reserve": ResourceBudget(storage=8, floor=3, draw=1, supply=1),
        },
        stratum=base_stratum,
        open_dimensions=frozenset({
            "ru_unmapped_locus",
            "unobserved_context",
            "weather",
            "observer_intent",
        }),
    )
    return SituationSpace(
        worlds=(w0,),
        open_loci=("ru_unmapped_locus", "unobserved_context", "weather", "observer_intent"),
    )


# ---------------------------------------------------------------------------
# 5 Built-in Flagship Scenarios + 2 WENLI5 Showcase Scenarios
# ---------------------------------------------------------------------------


def _build_scenario_1_cross_script(opset: GrowingOperatorSet) -> ScenarioSpec:
    w_clear = Situation(
        world_id="w_clear",
        entities=frozenset({"agent", "water_vessel", "sensor", "env"}),
        boundaries={
            "vessel_wall": BoundarySpec(
                inside=frozenset({"water_vessel"}),
                outside=frozenset({"env"}),
                interface=frozenset({"sensor"}),
            )
        },
        attrs={
            "water_vessel": {"level": 4, "purity": "clean", "turbidity": 1},
            "sensor": {"calibrated": True},
        },
        resources={"basin": ResourceBudget(storage=10, floor=3, draw=2, supply=3)},
        open_dimensions=frozenset({"weather", "observer_intent", "history"}),
    )
    w_cloudy = Situation(
        world_id="w_cloudy",
        entities=frozenset({"agent", "water_vessel", "sensor", "env"}),
        boundaries={
            "vessel_wall": BoundarySpec(
                inside=frozenset({"water_vessel"}),
                outside=frozenset({"env"}),
                interface=frozenset({"sensor"}),
            )
        },
        attrs={
            "water_vessel": {"level": 4, "purity": "cloudy", "turbidity": 5},
            "sensor": {"calibrated": True},
        },
        resources={"basin": ResourceBudget(storage=10, floor=3, draw=2, supply=3)},
        open_dimensions=frozenset({"weather", "observer_intent", "history"}),
    )
    space = SituationSpace(
        worlds=(w_clear, w_cloudy),
        weights={"w_clear": Fraction(1, 2), "w_cloudy": Fraction(1, 2)},
        open_loci=("weather", "observer_intent", "history"),
    )
    ops = (
        opset.require("op_intervene_cause"),
        opset.require("op_boundary_cut"),
        opset.require("op_observe_quotient"),
        opset.require("op_replenish"),
        opset.require("op_glue_check"),
    )
    return ScenarioSpec(
        name="cross_script_isomorphism",
        title_zh="跨文字同构链：因果干预 · 边界切割 · 商盲观测",
        title_en="Cross-Script Isomorphism: Intervention, Boundary Cut & Quotient Observation",
        summary_zh="同一因果与商投射链在中文、英文、符号三套表皮下产生完全一致的 6 通道 StepDelta 与 SHA-256。",
        summary_en="Identical 6-channel StepDelta traces and SHA-256 receipts across zh, en, and sym skins.",
        flagship=True,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "identical_sha256_zh_en_sym",
            "quotient_blindness_on_purity",
            "open_locus_weather_preserved",
        ),
    )


def _build_scenario_2_backward_da(opset: GrowingOperatorSet) -> ScenarioSpec:
    w0 = Situation(
        world_id="w0",
        entities=frozenset({"actor", "well", "phone", "goods", "target"}),
        attrs={
            "well": {"depth": 10},
            "phone": {"connected": False},
            "goods": {"price_ratio": Fraction(1, 1)},
        },
        resources={"well_water": ResourceBudget(storage=6, floor=1, draw=0, supply=2)},
        open_dimensions=frozenset({"weather", "actor_mood"}),
    )
    space = SituationSpace(worlds=(w0,), open_loci=("weather", "actor_mood"))
    op_da = opset.require("op_da_poly")
    op_water = opset.require("op_da_water")
    op_phone = opset.require("op_da_phone")
    op_disc = opset.require("op_da_discount")
    op_strike = opset.require("op_da_strike")
    ops = (op_da, op_water)
    return ScenarioSpec(
        name="backward_disambiguation_da",
        title_zh="「打」的回溯消歧：四重分支与有理数收窄率",
        title_en="Backward Disambiguation of 「打」: 4-Way Branching & Rational Narrowing",
        summary_zh="「打」先展开 4 个词义分支（打水/打电话/打折/打击），随后「打水」/「打电话」/「打折」回溯坍缩前步并输出精确 Fraction 收窄率。",
        summary_en="Polymorphic 「打」 opens 4 branches; later operators retroactively collapse it with exact Fraction narrowing_ratio.",
        flagship=True,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "4_branches_opened_by_da",
            "retroactive_collapse_to_unique",
            "exact_narrowing_ratio_1_4",
        ),
        variants={
            "draw_water": (op_da, op_water),
            "call_phone": (op_da, op_phone),
            "discount_price": (op_da, op_disc),
            "strike": (op_da, op_strike),
        },
    )


def _build_scenario_3_open_locus_ru(opset: GrowingOperatorSet) -> ScenarioSpec:
    w0 = Situation(
        world_id="w0",
        entities=frozenset({"actor", "rope", "model_a", "model_b"}),
        attrs={
            "rope": {"taut": True},
            "model_a": {"topology": "dag"},
            "model_b": {"topology": "dag"},
        },
        open_dimensions=frozenset({"ru_unmapped_locus", "domain_context", "time_horizon"}),
    )
    space = SituationSpace(
        worlds=(w0,),
        open_loci=("ru_unmapped_locus", "domain_context", "time_horizon"),
    )
    ops = (
        opset.require("op_ru_bare"),
        opset.require("op_ru_jia"),
        opset.require("op_ru_si"),
    )
    return ScenarioSpec(
        name="open_locus_ru_fibers",
        title_zh="「如」的依然未知位点 vs 槽位纤维（如[假] / 如[似]）",
        title_en="Rule 2 Bare 「如」 OPEN_LOCUS vs Slotted 「如[假]」 / 「如[似]」",
        summary_zh="裸「如」保留 OPEN_LOCUS（Rule 2 依然未知，不伪封闭）；槽位「如[假]」与「如[似]」分别触发条件守卫与结构类比。",
        summary_en="Bare 「如」 preserves OPEN_LOCUS (Rule 2 unmapped_yet) while slotted 「如[假]」 and 「如[似]」 dispatch to conditional guard and analogy.",
        flagship=True,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "bare_ru_preserves_OPEN_LOCUS",
            "ru_jia_conditional_guard",
            "ru_si_structural_analogy",
            "defeated_ru_prose_wall_preserved",
        ),
        variants={
            "bare_only": (opset.require("op_ru_bare"),),
            "defeated_prose_wall_bu_ru": (
                opset.require("op_negate"),
                opset.require("op_ru_si"),
                opset.require("op_lit_qi"),
                opset.require("op_lit_gua"),
            ),
            "defeated_prose_wall_ru_yuan": (
                opset.require("op_ru_yuan"),
            ),
            "defeated_prose_wall_jia_ru": (
                opset.require("op_ru_jia"),
                opset.require("op_grasp"),
                opset.require("op_fix_form"),
            ),
        },
    )


def _build_scenario_4_two_lakes(opset: GrowingOperatorSet) -> ScenarioSpec:
    w_lake_a = Situation(
        world_id="w_lake_a",
        entities=frozenset({"lake_a", "boat", "mussel_a"}),
        attrs={
            "boat": {"catch_tons": 12},
            "lake_a": {"mussel_alive": True, "oxygen_mg_l": 8},
            "shared": {"basin_cap": 9},
            "ctx_a": {"policy": "preserve"},
            "ctx_b": {"policy": "preserve"},
        },
        resources={
            "lake_a_reserve": ResourceBudget(storage=12, floor=5, draw=3, supply=4),
            "lake_b_reserve": ResourceBudget(storage=12, floor=5, draw=3, supply=4),
        },
        open_dimensions=frozenset({"sediment_chemistry", "seasonal_runoff"}),
    )
    w_lake_b = Situation(
        world_id="w_lake_b",
        entities=frozenset({"lake_b", "boat", "mussel_b"}),
        attrs={
            "boat": {"catch_tons": 12},
            "lake_b": {"mussel_alive": False, "oxygen_mg_l": 2},
            "shared": {"basin_cap": 9},
            "ctx_a": {"policy": "harvest_max"},
            "ctx_b": {"policy": "preserve"},
        },
        resources={
            "lake_a_reserve": ResourceBudget(storage=12, floor=5, draw=3, supply=4),
            "lake_b_reserve": ResourceBudget(storage=4, floor=5, draw=7, supply=4),
        },
        open_dimensions=frozenset({"sediment_chemistry", "seasonal_runoff"}),
    )
    space = SituationSpace(
        worlds=(w_lake_a, w_lake_b),
        weights={"w_lake_a": Fraction(1, 2), "w_lake_b": Fraction(1, 2)},
        open_loci=("sediment_chemistry", "seasonal_runoff"),
    )
    ops = (
        opset.require("op_catch_only_quotient"),
        opset.require("op_drain_lakes"),
        opset.require("op_shared_lake_glue"),
    )
    return ScenarioSpec(
        name="two_lakes_proxy_blindness",
        title_zh="双湖代理盲区（P1 纤维分裂 · P2 储耗破底 · P3 局部不可粘合）",
        title_en="Two-Lakes Proxy Blindness: P1 FiberSplit, P2 Reserve Drain & P3 Gluing Contradiction",
        summary_zh="「只看渔获量」合并湖 A/湖 B 发出 P1 FiberSplit 盲区见证；随后耗损突破储量底线（P2）并暴露跨语境粘合矛盾（P3）；裸载体名词「湖」不误报盲区。",
        summary_en="Catch-only coarsening emits concrete P1 FiberSplit (Lake A mussel survives vs Lake B collapses), P2 reserve-floor breach, and P3 gluing contradiction; bare carrier noun stays blind-free.",
        flagship=True,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "p1_fibersplit_mussel_survives",
            "p2_reserve_floor_breach_lake_b",
            "p3_gluing_contradiction",
            "bare_carrier_noun_zero_false_blindness",
        ),
        variants={
            "blindness_and_breach": ops,
            "bare_carrier_negative_control": (opset.require("op_lake_carrier"),),
        },
    )


def _build_scenario_5_idiom_growth(opset: GrowingOperatorSet) -> ScenarioSpec:
    w0 = Situation(
        world_id="w0",
        entities=frozenset({"actor", "partner", "system"}),
        edges=frozenset({("trusts", "actor", "partner")}),
        attrs={"actor": {"role": "agent"}, "partner": {"role": "counterparty"}},
        open_dimensions=frozenset({"historical_etymology", "normative_stance"}),
    )
    space = SituationSpace(worlds=(w0,), open_loci=("historical_etymology", "normative_stance"))
    ops = (
        opset.require("op_idiom_dongxi"),
        opset.require("op_idiom_fengliu"),
        opset.require("op_idiom_chumai"),
    )
    literal_ops = (
        opset.require("op_lit_dong"),
        opset.require("op_lit_xi"),
        opset.require("op_lit_feng"),
        opset.require("op_lit_liu"),
        opset.require("op_lit_chu"),
        opset.require("op_lit_mai"),
    )
    wenli5_ops = (
        opset.require("op_idiom_suoyi"),
        opset.require("op_idiom_ziran"),
        opset.require("op_idiom_zhongsheng"),
        opset.require("op_idiom_rushi"),
        opset.require("op_idiom_shengming"),
    )
    return ScenarioSpec(
        name="idiom_reification_growth",
        title_zh="习语凝固化生长：东西 / 风流 / 出卖（对比二字直合与 IdiomDelta）",
        title_en="Idiom Reification Growth: 东西 / 风流 / 出卖 vs Literal 2-Glyph Composition",
        summary_zh="将非组合习语「东西」「风流」「出卖」凝固为算子集一等成员，显式记录 extra_conditions、dropped_structure 与 added_effects，并与二字直合对照。",
        summary_en="Reifies non-compositional compounds into GrowingOperatorSet with explicit IdiomDelta compared against literal 2-glyph composition.",
        flagship=True,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "explicit_idiom_delta_dongxi_fengliu_chumai",
            "literal_2glyph_comparison_variant",
            "wenli5_compounds_shengsheng_s3_vs_shengming_s1",
        ),
        variants={
            "idioms_reified": ops,
            "literal_comparison": literal_ops,
            "wenli5_compounds": wenli5_ops,
            "shengsheng_s3": (opset.require("op_idiom_shengsheng"),),
        },
    )


def _build_scenario_6_wenli5_metafork(opset: GrowingOperatorSet) -> ScenarioSpec:
    w0 = Situation(
        world_id="w0",
        entities=frozenset({"actor", "rope", "clause"}),
        attrs={"rope": {"taut": True}},
        open_dimensions=frozenset({"ru_unmapped_locus", "normative_stance"}),
    )
    space = SituationSpace(worlds=(w0,), open_loci=("ru_unmapped_locus", "normative_stance"))
    ops = (
        opset.require("op_metafork_dang"),
        opset.require("op_metafork_chang"),
        opset.require("op_ru_jia"),
        opset.require("op_grasp"),
    )
    return ScenarioSpec(
        name="wenli5_metafork_and_ru_wall",
        title_zh="WENLI5 同槽元分叉（当/常）与败退文言墙（不如其寡也 / 假如抓铁索）",
        title_en="WENLI5 Same-Slot MetaFork (当/常) & Defeated Prose Wall",
        summary_zh="展示「当」与「常」的同槽 MetaFork 分枝（含 FW2 隔离「当@应」），以及 WENLI5 败退文言用例的槽位化拆解。",
        summary_en="Demonstrates same-slot MetaFork branching on 当 and 常 (with FW2 S3 guard) alongside WENLI5 defeated prose wall cases.",
        flagship=False,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "same_slot_meta_fork_dang_chang",
            "fw2_dang_ying_isolated_to_s3",
            "jia_ru_zhua_tie_suo",
        ),
    )


def _build_scenario_7_wenli5_mobius(opset: GrowingOperatorSet) -> ScenarioSpec:
    w0 = Situation(
        world_id="w0",
        entities=frozenset({
            "agent",
            "water_vessel",
            "observer",
            "chart_12",
            "chart_23",
            "chart_31",
        }),
        attrs={
            "water_vessel": {"level": 4, "purity": "clean"},
            "chart_12": {"sign": 1, "local_ok": True},
            "chart_23": {"sign": 1, "local_ok": True},
            "chart_31": {"sign": -1, "local_ok": True},
        },
        resources={"basin": ResourceBudget(storage=10, floor=3, draw=2, supply=3)},
        open_dimensions=frozenset({"global_orientation"}),
    )
    space = SituationSpace(worlds=(w0,), open_loci=("global_orientation",))
    ops = (
        opset.require("op_passive_observe_clean"),
        opset.require("op_intervene_cause"),
        opset.require("op_mobius_glue"),
    )
    return ScenarioSpec(
        name="wenli5_mobius_and_intervention",
        title_zh="「使」干预 vs「观」被动观测 & 莫比乌斯三环局部绿/全局受阻（P3）",
        title_en="Intervention (使) vs Passive Observation (观) & MobiusTriCycle P3 Obstruction",
        summary_zh="对比「静观」非侵入视角更新与「使」因果干预，并展示 MobiusTriCycle 局部图全绿但全局环积为 -1（¬ GlobalSection）的 P3 矛盾见证。",
        summary_en="Contrasts passive observation against active intervention, and exposes MobiusTriCycle where all local charts pass while global cycle fails ¬ GlobalSection.",
        flagship=False,
        initial_space=space,
        operators=ops,
        tokens_by_script={
            sc: tuple(op.skin_for(sc) for op in ops) for sc in VALID_SCRIPTS
        },
        expected_highlights=(
            "passive_obs_preserves_ground_state",
            "cause_intervenes_on_basin_and_edges",
            "mobius_tricycle_p3_no_global_section",
        ),
    )


def _build_all_scenarios(opset: GrowingOperatorSet) -> dict[str, ScenarioSpec]:
    items = (
        _build_scenario_1_cross_script(opset),
        _build_scenario_2_backward_da(opset),
        _build_scenario_3_open_locus_ru(opset),
        _build_scenario_4_two_lakes(opset),
        _build_scenario_5_idiom_growth(opset),
        _build_scenario_6_wenli5_metafork(opset),
        _build_scenario_7_wenli5_mobius(opset),
    )
    return {s.name: s for s in items}


# ---------------------------------------------------------------------------
# Module-level Convenience API
# ---------------------------------------------------------------------------


def default_operator_set() -> GrowingOperatorSet:
    """Return a fresh ``GrowingOperatorSet`` preloaded with primitives & canonical idioms."""
    return GrowingOperatorSet(include_default_primitives=True)


def list_scenarios(*, flagship_only: bool = False) -> tuple[ScenarioSpec, ...]:
    """Return built-in Thought Microscope scenarios."""
    return default_operator_set().list_scenarios(flagship_only=flagship_only)


def get_scenario(name: str) -> ScenarioSpec:
    """Return built-in Thought Microscope scenario by ``name``."""
    return default_operator_set().get_scenario(name)


def run_scenario(
    name: str,
    script: str = "zh",
    *,
    variant: str | None = None,
    engine: MicroscopeEngine | None = None,
) -> TraceResult:
    """Run a built-in scenario in ``script`` and return its ``TraceResult``."""
    return default_operator_set().run_scenario(name, script=script, variant=variant, engine=engine)


def compose_tokens(
    tokens_or_text: str | Sequence[str],
    script: str = "zh",
    *,
    initial_space: SituationSpace | None = None,
    operator_set: GrowingOperatorSet | None = None,
) -> TraceResult:
    """Compose ``tokens_or_text`` in ``script`` using ``operator_set`` (or a fresh default)."""
    opset = operator_set if operator_set is not None else default_operator_set()
    return opset.compose_tokens(tokens_or_text, script=script, initial_space=initial_space)


__all__ = [
    "DEFEATED_RU_PROSE_WALL",
    "FLAGSHIP_SCENARIO_NAMES",
    "GrowingOperatorSet",
    "IDIOM_REIFICATION_SPECS",
    "ReificationRecord",
    "ScenarioSpec",
    "WENLI5_SCENARIO_NAMES",
    "compose_tokens",
    "default_operator_set",
    "get_scenario",
    "list_scenarios",
    "run_scenario",
]
