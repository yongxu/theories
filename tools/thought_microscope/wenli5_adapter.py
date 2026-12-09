"""Thought Microscope (`SITOP1`) — Read-Only ``daoli`` & ``WENLI5`` Adapters.

Provides strictly read-only adapters without modifying any ``daoli/`` or
``WENLI5`` files:
1. ``relational_state_to_situation`` / ``unfolding_state_to_situation`` /
   ``daoli_situation_to_space``: converts ``daoli.semantic_compiler.situation``
   snapshots into ``tools.thought_microscope.calculus.Situation`` /
   ``SituationSpace`` with zero float coercion.
2. ``load_slot_fiber_atlas`` / ``validate_slot_fiber_atlas`` /
   ``project_atlas_to_operators``: ingests ``WENLI5``'s
   ``spec/slot_fiber_atlas.json`` (from disk if present OR an in-memory dict
   matching ``WENLI5``'s ``wenli-slot-fiber-atlas-v1`` schema) and projects its
   28 multi-fiber Chinese operators into ``OperatorSpec`` / ``GrowingOperatorSet``.
3. ``ingest_wenli_dispatch_payload``: ingests ``WENLI5`` ``op=8``
   (``wenli-slot-dispatch-v1``) and ``op=7`` (``wenli-fiber-ir-v1``) JSON
   payloads into ``(SituationSpace, tuple[OperatorSpec, ...])``.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert``, ZERO ``float`` literals).
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from types import MappingProxyType
from typing import Any

from daoli.semantic_compiler.situation import (
    RelationalState,
    Situation as DaoliSituation,
    UnfoldingState,
)

from .calculus import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    OPEN_LOCUS,
    BoundarySpec,
    BranchExpansion,
    EffectSpec,
    Firewall2Error,
    OperatorSpec,
    ResourceBudget,
    S1ImmutableError,
    Situation,
    SituationSpace,
    Stratum,
    _coerce_stratum,
    _reject_float_recursive,
    validate_operator_firewall,
)
from .lexicon import GrowingOperatorSet, default_operator_set


REPO_ROOT: Path = Path(__file__).resolve().parents[2]
DEFAULT_SLOT_FIBER_ATLAS_PATH: Path = REPO_ROOT / "spec" / "slot_fiber_atlas.json"

WENLI5_ATLAS_SCHEMA_VERSION: str = "wenli-slot-fiber-atlas-v1"
WENLI5_SLOT_DISPATCH_SCHEMA: str = "wenli-slot-dispatch-v1"
WENLI5_FIBER_IR_SCHEMA: str = "wenli-fiber-ir-v1"

SYNTACTIC_SLOT_ENUM: tuple[str, ...] = (
    "CondHead",
    "RelPred",
    "ExemplarHead",
    "AdverbMod",
    "TypeAnn",
    "TransformTarget",
    "BearerSlot",
    "ProjField",
    "AnaphorObj",
    "SubjPredNom",
    "ClauseJoin",
    "ReflexiveSource",
    "DeclHead",
    "TacticHead",
    "RegisterTag",
    "ActionVerb",
    "CarrierNoun",
    "DomainOp",
    "NormativeHead",
)

GLYPH_GROUPS: Mapping[str, tuple[str, ...]] = MappingProxyType({
    "structural_13": ("如", "以", "之", "为", "而", "所", "者", "于", "自", "则", "即", "乃", "故"),
    "content_10": ("生", "定", "观", "度", "量", "节", "衡", "界", "化", "行"),
    "cp1_fw2_5": ("当", "常", "用", "引", "反"),
})

_CLUSTER_BY_GLYPH: Mapping[str, str] = MappingProxyType({
    "如": "关",
    "以": "关",
    "之": "关",
    "为": "化",
    "而": "合",
    "所": "合",
    "者": "合",
    "于": "关",
    "自": "关",
    "则": "合",
    "即": "合",
    "乃": "合",
    "故": "合",
    "生": "化",
    "定": "形",
    "观": "关",
    "度": "形",
    "量": "形",
    "节": "界",
    "衡": "界",
    "界": "界",
    "化": "化",
    "行": "化",
    "当": "界",
    "常": "界",
    "用": "形",
    "引": "合",
    "反": "化",
})


# ---------------------------------------------------------------------------
# Strict JSON Helpers (Zero Float)
# ---------------------------------------------------------------------------


def _reject_float_token(raw: str) -> Any:
    raise TypeError(f"Float literal {raw!r} rejected; thought_microscope uses exact int or Fraction only")


def _reject_nonfinite(raw: str) -> Any:
    raise TypeError(f"Non-finite JSON constant {raw!r} rejected")


def _strict_json_loads(text: str) -> Any:
    return json.loads(
        text,
        parse_float=_reject_float_token,
        parse_constant=_reject_nonfinite,
    )


# ---------------------------------------------------------------------------
# Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class AtlasProjectionReport:
    """Summary of projecting ``WENLI5``'s 28 multi-fiber glyphs into Thought Microscope."""

    schema_version: str
    source: str
    glyph_count: int
    sense_count: int
    projected_glyph_ops: tuple[OperatorSpec, ...]
    projected_sense_ops: tuple[OperatorSpec, ...]
    meta_fork_glyphs: tuple[str, ...]
    open_locus_glyphs: tuple[str, ...]
    fw2_isolated_senses: tuple[str, ...]
    overall_certification: str = CERTIFICATION_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "source": self.source,
            "glyph_count": self.glyph_count,
            "sense_count": self.sense_count,
            "projected_glyph_op_ids": [op.op_id for op in self.projected_glyph_ops],
            "projected_sense_op_ids": [op.op_id for op in self.projected_sense_ops],
            "meta_fork_glyphs": list(self.meta_fork_glyphs),
            "open_locus_glyphs": list(self.open_locus_glyphs),
            "fw2_isolated_senses": list(self.fw2_isolated_senses),
            "overall_certification": CERTIFICATION_FIREWALL,
        }


@dataclass(frozen=True, slots=True)
class DispatchProjectionResult:
    """Projected ``SituationSpace`` and ``OperatorSpec`` sequence from ``WENLI5`` ``op=8``/``op=7``."""

    schema_version: str
    initial_space: SituationSpace
    operators: tuple[OperatorSpec, ...]
    meta_forks: tuple[dict[str, Any], ...]
    unmapped_loci: tuple[str, ...]
    compounds_preserved: tuple[str, ...]
    fw2_taint: str
    fiber_ir: Mapping[str, Any]
    overall_certification: str = CERTIFICATION_FIREWALL

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "initial_space": self.initial_space.to_dict(),
            "operator_ids": [op.op_id for op in self.operators],
            "meta_forks": list(self.meta_forks),
            "unmapped_loci": list(self.unmapped_loci),
            "compounds_preserved": list(self.compounds_preserved),
            "fw2_taint": self.fw2_taint,
            "fiber_ir": dict(self.fiber_ir),
            "overall_certification": CERTIFICATION_FIREWALL,
        }


# ---------------------------------------------------------------------------
# 1. Read-Only RelationalState / UnfoldingState -> Situation Adapters
# ---------------------------------------------------------------------------


def relational_state_to_situation(
    rel_state: RelationalState,
    *,
    stratum: Stratum | str = Stratum.S1,
    open_dimensions: Iterable[str] = ("unobserved_context", "normative_stance"),
    world_id: str | None = None,
) -> Situation:
    """Convert a ``daoli.semantic_compiler.situation.RelationalState`` into ``Situation``."""
    if not isinstance(rel_state, RelationalState):
        raise TypeError(f"Expected RelationalState, got {type(rel_state).__name__}")

    coerced_stratum = _coerce_stratum(stratum, "relational_state_to_situation.stratum")
    attrs_map: dict[str, dict[str, Any]] = {}
    for (ent, key), val in rel_state.attrs:
        _reject_float_recursive(val, f"RelationalState.attrs[({ent!r}, {key!r})]")
        attrs_map.setdefault(str(ent), {})[str(key)] = val

    views_map: dict[str, dict[str, Any]] = {}
    for (viewer, target, key), val in rel_state.views:
        _reject_float_recursive(val, f"RelationalState.views[({viewer!r}, {target!r}, {key!r})]")
        views_map.setdefault(str(viewer), {})[f"{target}.{key}"] = val

    commitments: dict[str, Any] = {}
    blocked_members: set[str] = set()
    allowed_members: set[str] = set()
    for ent, action, status in sorted(rel_state.transitions):
        attrs_map.setdefault(str(ent), {})[f"transition:{action}"] = str(status)
        if status == "blocked":
            blocked_members.add(str(ent))
        elif status == "allowed":
            allowed_members.add(str(ent))
        commitments[f"transition:{ent}:{action}"] = str(status)

    boundaries: dict[str, BoundarySpec] = {}
    if allowed_members or blocked_members:
        boundaries["transition_gate"] = BoundarySpec(
            inside=frozenset(allowed_members),
            outside=frozenset(blocked_members),
            interface=frozenset(rel_state.entities - allowed_members - blocked_members),
        )

    resources: dict[str, ResourceBudget] = {}
    for ent, kv in sorted(attrs_map.items()):
        if any(k in kv for k in ("storage", "floor", "draw", "supply")):
            storage = kv.get("storage", 0)
            floor = kv.get("floor", 0)
            draw = kv.get("draw", 0)
            supply = kv.get("supply", 0)
            if all(isinstance(x, (int, Fraction)) and not isinstance(x, bool) for x in (storage, floor, draw, supply)):
                resources[ent] = ResourceBudget(
                    storage=storage,
                    floor=floor,
                    draw=draw,
                    supply=supply,
                )

    return Situation(
        world_id=world_id or rel_state.state_id,
        entities=frozenset(rel_state.entities),
        boundaries=boundaries,
        attrs=attrs_map,
        edges=frozenset(rel_state.edges),
        views=views_map,
        resources=resources,
        commitments=commitments,
        stratum=coerced_stratum,
        open_dimensions=frozenset(str(d) for d in open_dimensions),
    )


def unfolding_state_to_situation(
    unf_state: UnfoldingState,
    *,
    stratum: Stratum | str = Stratum.S1,
    open_dimensions: Iterable[str] = ("unobserved_context", "normative_stance"),
    world_id: str | None = None,
) -> Situation:
    """Convert an ``UnfoldingState`` into ``Situation``, preserving ``SupportFlow``s and ``Coupling``s."""
    if not isinstance(unf_state, UnfoldingState):
        raise TypeError(f"Expected UnfoldingState, got {type(unf_state).__name__}")

    base = relational_state_to_situation(
        unf_state.to_relational_state(),
        stratum=stratum,
        open_dimensions=open_dimensions,
        world_id=world_id or unf_state.state_id,
    )

    res_map = dict(base.resources)
    for flow in unf_state.support_flows:
        rid = f"{flow.source_locus}->{flow.sink_locus}:{flow.channel}"
        res_map[rid] = ResourceBudget(
            storage=0 if flow.depleted else flow.capacity,
            floor=0,
            draw=0,
            supply=flow.flow_rate,
        )

    b_map = dict(base.boundaries)
    for idx, coupling in enumerate(unf_state.couplings):
        b_map[f"coupling:{coupling.observer_locus}->{coupling.observed_locus}#{idx}"] = BoundarySpec(
            inside=frozenset({coupling.observed_locus}),
            outside=frozenset(),
            interface=frozenset({coupling.observer_locus}),
        )

    return Situation(
        world_id=base.world_id,
        entities=base.entities,
        boundaries=b_map,
        attrs=base.attrs,
        edges=base.edges,
        views=base.views,
        resources=res_map,
        commitments=base.commitments,
        stratum=base.stratum,
        open_dimensions=base.open_dimensions,
    )


def daoli_situation_to_space(
    daoli_sit: DaoliSituation,
    *,
    stratum: Stratum | str = Stratum.S1,
    open_dimensions: Iterable[str] = ("unobserved_context", "normative_stance"),
) -> SituationSpace:
    """Convert a ``daoli.semantic_compiler.situation.Situation`` into ``SituationSpace``."""
    if not isinstance(daoli_sit, DaoliSituation):
        raise TypeError(f"Expected daoli Situation, got {type(daoli_sit).__name__}")
    worlds = tuple(
        relational_state_to_situation(st, stratum=stratum, open_dimensions=open_dimensions)
        for st in daoli_sit.states
    )
    open_loci = tuple(sorted({str(d) for d in open_dimensions} | {str(m) for m in daoli_sit.missing_observations}))
    return SituationSpace(worlds=worlds, open_loci=open_loci)


# ---------------------------------------------------------------------------
# 2. WENLI5 Reference Schema Builder & Validator (28 glyphs x 19 slots x 83 senses)
# ---------------------------------------------------------------------------


def _sense(
    slot: str,
    sense_id: str,
    stratum: str,
    operator: str,
    desugar_kind: str,
    example_zh: str,
    *,
    lean_anchors: Sequence[str] = (),
) -> dict[str, Any]:
    forbid = stratum in ("S3", "U")
    return {
        "slot": slot,
        "sense_id": sense_id,
        "stratum": stratum,
        "operator": operator,
        "desugar_kind": desugar_kind,
        "forbid_lean_anchors": forbid,
        "lean_anchors": [] if forbid else list(lean_anchors),
        "example_zh": example_zh,
    }


def build_reference_slot_fiber_atlas() -> dict[str, Any]:
    """Return an exact float-free in-memory ``wenli-slot-fiber-atlas-v1`` dict (28 glyphs, 19 slots, 83 senses)."""
    glyphs: dict[str, dict[str, Any]] = {}

    def add_glyph(
        glyph: str,
        group: str,
        bare_fallback: str,
        senses: Sequence[dict[str, Any]],
        *,
        same_slot_meta_fork: bool = False,
    ) -> None:
        glyphs[glyph] = {
            "glyph": glyph,
            "group": group,
            "bare_fallback": bare_fallback,
            "same_slot_meta_fork": same_slot_meta_fork,
            "senses": list(senses),
        }

    # --- structural_13 (40 senses) ---
    add_glyph(
        "如",
        "structural_13",
        "unmapped_yet:?op_如",
        (
            _sense("CondHead", "ru.cond_suppose", "S1", "if_suppose", "cond_guard", "假如抓铁索则稳"),
            _sense("RelPred", "ru.rel_sim", "S1", "like_analog", "structural_sim", "不如其寡也"),
            _sense("ExemplarHead", "ru.exemplar_witness", "S1", "for_example", "exemplar_witness", "如东西风流"),
            _sense("AdverbMod", "ru.adv_fidelity", "S1", "as_is_fidelity", "fidelity_mod", "如实观之"),
        ),
    )
    add_glyph(
        "以",
        "structural_13",
        "unmapped_yet:?op_以",
        (
            _sense("ClauseJoin", "yi.means_clause", "S1", "by_means", "means_connective", "以证其理"),
            _sense("ActionVerb", "yi.use_instrument", "S1", "apply_means", "instrumental_op", "以器测之"),
            _sense("NormativeHead", "yi.normative_regard", "S3", "normative_yi", "fw2_isolated_s3", "以生生为向"),
        ),
    )
    add_glyph(
        "之",
        "structural_13",
        "unmapped_yet:?op_之",
        (
            _sense("AnaphorObj", "zhi.patient_anaphor", "S1", "patient_pron", "role_patient", "生之"),
            _sense("ProjField", "zhi.genitive_proj", "S1", "proj_of", "projection_attr", "水之性"),
            _sense("ClauseJoin", "zhi.subord_link", "S1", "subord_link", "clause_nominalize", "道之行"),
        ),
    )
    add_glyph(
        "为",
        "structural_13",
        "unmapped_yet:?op_为",
        (
            _sense("ActionVerb", "wei.enact_act", "S1", "enact", "process_act", "化而为用"),
            _sense("SubjPredNom", "wei.constitute_as", "S1", "constitute", "copula_constitute", "界之为分"),
            _sense("NormativeHead", "wei.ought_deem", "S3", "normative_wei", "fw2_isolated_s3", "当为而不勿"),
        ),
    )
    add_glyph(
        "而",
        "structural_13",
        "unmapped_yet:?op_而",
        (
            _sense("ClauseJoin", "er.seq_join", "S1", "and_then", "clause_seq", "观而知"),
            _sense("AdverbMod", "er.manner_join", "S1", "in_manner", "adverbial_link", "顺而行"),
            _sense("NormativeHead", "er.norm_contrast", "S3", "normative_er", "fw2_isolated_s3", "愿而守生"),
        ),
    )
    add_glyph(
        "所",
        "structural_13",
        "unmapped_yet:?op_所",
        (
            _sense("BearerSlot", "suo.patient_nom", "S1", "patient_rel", "k2_patient_subtype", "所生"),
            _sense("TransformTarget", "suo.locus_target", "S1", "locus_target", "locus_binding", "所在之域"),
            _sense("ProjField", "suo.means_nominal", "S1", "means_nom", "projection_slot", "所以然"),
        ),
    )
    add_glyph(
        "者",
        "structural_13",
        "unmapped_yet:?op_者",
        (
            _sense("SubjPredNom", "zhe.subject_nom", "S1", "subject_nom", "k2_subject_subtype", "观者"),
            _sense("BearerSlot", "zhe.carrier_nom", "S1", "carrier_nom", "carrier_subtype", "守核者"),
            _sense("TypeAnn", "zhe.def_topic", "S1", "def_topic", "def_eq_head", "道者理也"),
        ),
    )
    add_glyph(
        "于",
        "structural_13",
        "unmapped_yet:?op_于",
        (
            _sense("ProjField", "yu.locative_at", "S1", "at_locus", "locus_at", "生于境"),
            _sense("ClauseJoin", "yu.dative_to", "S1", "rel_toward", "relational_dst", "归于一"),
            _sense("RelPred", "yu.compare_than", "S1", "compare_than", "comparative_rel", "多于此"),
        ),
    )
    add_glyph(
        "自",
        "structural_13",
        "unmapped_yet:?op_自",
        (
            _sense("ReflexiveSource", "zi.reflexive_self", "S1", "self_src", "reflexive_agent", "自反"),
            _sense("AdverbMod", "zi.spontaneous", "S1", "spontaneous", "endogenous_mod", "自化"),
            _sense("ClauseJoin", "zi.from_origin", "S1", "from_src", "source_preposition", "自始至终"),
        ),
    )
    add_glyph(
        "则",
        "structural_13",
        "unmapped_yet:?op_则",
        (
            _sense("ClauseJoin", "ze.then_entail", "S1", "then_impl", "implication_join", "抓铁索则稳"),
            _sense("CondHead", "ze.when_cond", "S1", "cond_then", "cond_consequent", "若耗过补则亏"),
            _sense("NormativeHead", "ze.rule_norm", "S3", "normative_ze", "fw2_isolated_s3", "宜以为则"),
        ),
    )
    add_glyph(
        "即",
        "structural_13",
        "unmapped_yet:?op_即",
        (
            _sense("ClauseJoin", "ji.iff_immediate", "S1", "iff_link", "biconditional_join", "闭即不漏"),
            _sense("SubjPredNom", "ji.is_identical", "S1", "id_copula", "definitional_id", "此即本"),
            _sense("AdverbMod", "ji.at_once", "S1", "immediately", "temporal_immediate", "即刻"),
        ),
    )
    add_glyph(
        "乃",
        "structural_13",
        "unmapped_yet:?op_乃",
        (
            _sense("ClauseJoin", "nai.consequent", "S1", "thereupon", "sequential_conseq", "乃得其真"),
            _sense("SubjPredNom", "nai.copula", "S1", "copula_nai", "predicative_copula", "此乃实证"),
            _sense("AdverbMod", "nai.only_then", "S1", "only_then", "aspectual_mod", "乃止"),
        ),
    )
    add_glyph(
        "故",
        "structural_13",
        "unmapped_yet:?op_故",
        (
            _sense("ClauseJoin", "gu.therefore", "S1", "therefore", "causal_join", "故知其然"),
            _sense("SubjPredNom", "gu.reason_cause", "S1", "cause_noun", "causal_factor", "有故"),
            _sense("NormativeHead", "gu.intentional_norm", "S3", "normative_gu", "fw2_isolated_s3", "故愿护生"),
        ),
    )

    # --- content_10 (30 senses) ---
    add_glyph(
        "生",
        "content_10",
        "unmapped_yet:?op_生",
        (
            _sense("ActionVerb", "sheng.arise_mech", "S1", "arise", "mechanistic_gen", "相生", lean_anchors=("Becoming.Kernel.DissipativeOpen.Step",)),
            _sense("CarrierNoun", "sheng.life_carrier", "S1", "life_carrier", "neutral_carrier", "生命", lean_anchors=("Becoming.Kernel.DissipativeOpen.DissipativeSystem",)),
            _sense("NormativeHead", "sheng.shengsheng_s3", "S3", "open_life_s3", "fw2_isolated_s3", "生生"),
        ),
    )
    add_glyph(
        "定",
        "content_10",
        "unmapped_yet:?op_定",
        (
            _sense("ActionVerb", "ding.stabilize", "S1", "stabilize", "fixed_point_stabilize", "定其位"),
            _sense("DeclHead", "ding.define_const", "S1", "define_decl", "decl_definition", "定 名"),
            _sense("TacticHead", "ding.close_goal", "S1", "exact_tactic", "tactic_exact", "定证"),
        ),
    )
    add_glyph(
        "观",
        "content_10",
        "unmapped_yet:?op_观",
        (
            _sense("ActionVerb", "guan.observe_passive", "S1", "observe", "non_mutating_view", "观水", lean_anchors=("Becoming.Kernel.Modal.closed_iff_respects",)),
            _sense("DomainOp", "guan.quotient_proj", "S1", "quotient_view", "quotient_projection", "观象"),
            _sense("RegisterTag", "guan.u_contemplation", "U", "reading_gloss_u", "isolated_reading_u", "观读"),
        ),
    )
    add_glyph(
        "度",
        "content_10",
        "unmapped_yet:?op_度",
        (
            _sense("DomainOp", "du.measure_metric", "S1", "metric_degree", "g2_measure", "度量"),
            _sense("CarrierNoun", "du.horizon_extent", "S1", "extent_carrier", "extent_noun", "尺度"),
            _sense("ActionVerb", "du.cross_scale", "S1", "cross_scale", "scale_transition", "度界"),
        ),
    )
    add_glyph(
        "量",
        "content_10",
        "unmapped_yet:?op_量",
        (
            _sense("DomainOp", "liang.quantify", "S1", "measure", "presburger_quantity", "渔获量"),
            _sense("CarrierNoun", "liang.capacity", "S1", "capacity_carrier", "capacity_noun", "储量"),
            _sense("ActionVerb", "liang.weigh_gauge", "S1", "gauge_action", "gauge_op", "量度"),
        ),
    )
    add_glyph(
        "节",
        "content_10",
        "unmapped_yet:?op_节",
        (
            _sense("DomainOp", "jie.regulate_rate", "S1", "regulate_flow", "dissipative_rate_cap", "节耗"),
            _sense("CarrierNoun", "jie.joint_node", "S1", "articulation_joint", "boundary_joint", "关节"),
            _sense("ActionVerb", "jie.conserve_draw", "S2", "conserve_draw", "empirical_throttle", "节取"),
        ),
    )
    add_glyph(
        "衡",
        "content_10",
        "unmapped_yet:?op_衡",
        (
            _sense("DomainOp", "heng.balance_check", "S1", "balance_law", "dissipative_balance", "储耗衡"),
            _sense("CarrierNoun", "heng.equilibrium", "S1", "equilibrium_carrier", "balance_state", "失衡"),
            _sense("ActionVerb", "heng.weigh_compare", "S1", "weigh_compare", "comparative_eval", "权衡"),
        ),
    )
    add_glyph(
        "界",
        "content_10",
        "unmapped_yet:?op_界",
        (
            _sense("DomainOp", "jie2.boundary_cut", "S1", "boundary", "boundary_partition", "界分", lean_anchors=("BoundaryCalculus.BoundaryCut",)),
            _sense("CarrierNoun", "jie2.domain_horizon", "S1", "horizon_domain", "domain_carrier", "试界场"),
            _sense("DeclHead", "jie2.firewall_decl", "S1", "firewall_gate", "firewall_declaration", "双界门"),
        ),
    )
    add_glyph(
        "化",
        "content_10",
        "unmapped_yet:?op_化",
        (
            _sense("ActionVerb", "hua.transform_step", "S1", "transform", "state_transition", "化用", lean_anchors=("Becoming.Kernel.Modal.Transition",)),
            _sense("TransformTarget", "hua.into_target", "S1", "become_target", "target_state", "化为新态"),
            _sense("DomainOp", "hua.coarse_morph", "S1", "coarse_morph", "functor_morph", "化简"),
        ),
    )
    add_glyph(
        "行",
        "content_10",
        "unmapped_yet:?op_行",
        (
            _sense("ActionVerb", "xing.execute_move", "S1", "free_move", "transition_step", "行步"),
            _sense("DomainOp", "xing.policy_flow", "S1", "flow_trajectory", "trajectory_op", "运行"),
            _sense("CarrierNoun", "xing.conduct_s3", "S3", "conduct_norm", "fw2_isolated_s3", "德行"),
        ),
    )

    # --- cp1_fw2_5 (13 senses) ---
    add_glyph(
        "当",
        "cp1_fw2_5",
        "meta_fork",
        (
            _sense("ClauseJoin", "dang.at_ji_iff", "S1", "dang_at_ji", "desugar_to_即", "当@即", lean_anchors=("StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2",)),
            _sense("ClauseJoin", "dang.at_jin_now", "S1", "dang_at_jin", "desugar_to_今", "当@今", lean_anchors=("StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2",)),
            _sense("NormativeHead", "dang.at_ying_ought", "S3", "dang_at_ying", "fw2_isolated_s3", "当@应"),
        ),
        same_slot_meta_fork=True,
    )
    add_glyph(
        "常",
        "cp1_fw2_5",
        "meta_fork",
        (
            _sense("AdverbMod", "chang.frequent_aspect", "S1", "chang_freq", "aspect_frequent", "常@频"),
            _sense("AdverbMod", "chang.invariant_law", "S1", "chang_invariant", "invariant_aspect", "常@恒"),
            _sense("NormativeHead", "chang.eternal_norm_s3", "S3", "chang_norm", "fw2_isolated_s3", "常道[S3]"),
        ),
        same_slot_meta_fork=True,
    )
    add_glyph(
        "用",
        "cp1_fw2_5",
        "unmapped_yet:?op_用",
        (
            _sense("RegisterTag", "yong.empirical_register", "S2", "register_yong", "empirical_register_s2", "用 ▷"),
            _sense("ActionVerb", "yong.interface_use", "S1", "use_interface", "tier_b0_use", "体用"),
        ),
    )
    add_glyph(
        "引",
        "cp1_fw2_5",
        "unmapped_yet:?op_引",
        (
            _sense("TacticHead", "yin.tactic_apply", "S1", "tactic_yin", "tactic_apply", "引律"),
            _sense("DomainOp", "yin.guide_channel", "S1", "guide_flow", "domain_derived_lead", "引导"),
            _sense("DeclHead", "yin.import_module", "S1", "import_decl", "module_import", "引 模"),
        ),
    )
    add_glyph(
        "反",
        "cp1_fw2_5",
        "unmapped_yet:?op_反",
        (
            _sense("ActionVerb", "fan.invert_op", "S1", "invert", "involutive_invert", "反演", lean_anchors=("StructuralBasis.MinimalGenerators.core_not_independent",)),
            _sense("TacticHead", "fan.counterexample", "S2", "counterexample_split", "empirical_refutation", "反例"),
        ),
    )

    return {
        "schema_version": WENLI5_ATLAS_SCHEMA_VERSION,
        "syntactic_slot_enum": list(SYNTACTIC_SLOT_ENUM),
        "glyph_groups": {k: list(v) for k, v in GLYPH_GROUPS.items()},
        "glyph_count": len(glyphs),
        "slot_count": len(SYNTACTIC_SLOT_ENUM),
        "sense_count": sum(len(v["senses"]) for v in glyphs.values()),
        "glyphs": glyphs,
        "overall_certification": CERTIFICATION_FIREWALL,
    }


def validate_slot_fiber_atlas(atlas: Mapping[str, Any]) -> None:
    """Validate ``WENLI5`` ``slot_fiber_atlas.json`` schema & Firewall-2 invariants."""
    _reject_float_recursive(atlas, "slot_fiber_atlas")
    if atlas.get("schema_version") != WENLI5_ATLAS_SCHEMA_VERSION:
        raise ValueError(
            f"Expected schema_version {WENLI5_ATLAS_SCHEMA_VERSION!r}, got {atlas.get('schema_version')!r}"
        )
    slots = tuple(atlas.get("syntactic_slot_enum", ()))
    if not slots:
        raise ValueError("slot_fiber_atlas.syntactic_slot_enum must be non-empty")
    slot_set = set(slots)
    glyphs_map = atlas.get("glyphs")
    if not isinstance(glyphs_map, Mapping) or not glyphs_map:
        raise ValueError("slot_fiber_atlas.glyphs must be a non-empty mapping")

    for glyph_key, entry in glyphs_map.items():
        if not isinstance(entry, Mapping):
            raise ValueError(f"Atlas glyph entry {glyph_key!r} must be a mapping")
        senses = entry.get("senses", ())
        if not senses:
            raise ValueError(f"Atlas glyph {glyph_key!r} must declare at least 1 sense")
        for s in senses:
            slot = str(s.get("slot", ""))
            if slot not in slot_set:
                raise ValueError(f"Glyph {glyph_key!r} references unknown slot {slot!r}")
            st = _coerce_stratum(str(s.get("stratum", "S1")), f"atlas[{glyph_key!r}].stratum")
            anchors = tuple(s.get("lean_anchors", ()))
            forbid = bool(s.get("forbid_lean_anchors", False))
            if st.forbid_lean_anchors:
                if not forbid or anchors:
                    raise Firewall2Error(
                        f"WENLI5 atlas {glyph_key!r} ({s.get('sense_id')!r}) in {st.value} "
                        f"violates FW2 (forbid_lean_anchors={forbid}, lean_anchors={anchors!r})"
                    )


def load_slot_fiber_atlas(
    atlas_or_path: Mapping[str, Any] | str | Path | None = None,
) -> tuple[dict[str, Any], str]:
    """Load and validate ``WENLI5`` ``slot_fiber_atlas.json`` (disk, dict, or reference fallback)."""
    if isinstance(atlas_or_path, Mapping):
        _reject_float_recursive(atlas_or_path, "atlas_dict")
        data = dict(atlas_or_path)
        validate_slot_fiber_atlas(data)
        return data, "in_memory_dict"

    if atlas_or_path is not None:
        path = Path(atlas_or_path)
        if not path.exists():
            raise FileNotFoundError(f"WENLI5 slot_fiber_atlas.json not found at {path}")
        raw = _strict_json_loads(path.read_text(encoding="utf-8"))
        if not isinstance(raw, Mapping):
            raise ValueError("slot_fiber_atlas.json root must be a JSON object")
        data = dict(raw)
        validate_slot_fiber_atlas(data)
        return data, f"disk:{path.name}"

    if DEFAULT_SLOT_FIBER_ATLAS_PATH.exists():
        raw = _strict_json_loads(DEFAULT_SLOT_FIBER_ATLAS_PATH.read_text(encoding="utf-8"))
        if not isinstance(raw, Mapping):
            raise ValueError("slot_fiber_atlas.json root must be a JSON object")
        data = dict(raw)
        validate_slot_fiber_atlas(data)
        return data, "disk:spec/slot_fiber_atlas.json"

    ref = build_reference_slot_fiber_atlas()
    validate_slot_fiber_atlas(ref)
    return ref, "builtin_reference_schema"


# ---------------------------------------------------------------------------
# 3. Project WENLI5 28 Multi-Fiber Operators into GrowingOperatorSet
# ---------------------------------------------------------------------------


def _sense_to_operator(glyph: str, cluster: str, sense: Mapping[str, Any]) -> OperatorSpec:
    slot = str(sense["slot"])
    sense_id = str(sense["sense_id"])
    st = _coerce_stratum(str(sense["stratum"]), f"{glyph}.{sense_id}.stratum")
    op_label = str(sense.get("operator") or sense_id)
    anchors = tuple(str(a) for a in sense.get("lean_anchors", ()))
    if st.forbid_lean_anchors and anchors:
        raise Firewall2Error(f"WENLI5 sense {sense_id!r} ({st.value}) cannot claim lean_anchors")

    if st is Stratum.U:
        effects: tuple[EffectSpec, ...] = ()
    elif st is Stratum.S3:
        effects = (
            EffectSpec("add_commitment", target=f"wenli5:{sense_id}", value="S3_normative"),
            EffectSpec("set_view", target="wenli5_slot", key=f"{glyph}[{slot}]", value=op_label),
        )
    else:
        effects = (
            EffectSpec("set_view", target="wenli5_slot", key=f"{glyph}[{slot}]", value=op_label),
        )

    return OperatorSpec(
        op_id=f"wenli5:{glyph}:{slot}:{sense_id}",
        skins={
            "zh": f"{glyph}[{slot}]#{sense_id}",
            "en": f"{op_label}@{slot}",
            "sym": f"W5({glyph}:{slot}:{op_label})",
        },
        cluster=cluster,
        stratum=st,
        touched_dimensions=frozenset({f"slot:{glyph}:{slot}"}),
        effects=effects,
        lean_anchors=anchors,
    )


def _glyph_entry_to_operator(glyph: str, entry: Mapping[str, Any]) -> OperatorSpec:
    cluster = _CLUSTER_BY_GLYPH.get(glyph, "关")
    senses = list(entry.get("senses", ()))
    bare_fallback = str(entry.get("bare_fallback", f"unmapped_yet:?op_{glyph}"))
    same_slot_fork = bool(entry.get("same_slot_meta_fork", False))

    non_isolated = [s for s in senses if _coerce_stratum(str(s["stratum"])) in (Stratum.S1, Stratum.S2)]
    all_s3 = bool(senses) and all(_coerce_stratum(str(s["stratum"])) is Stratum.S3 for s in senses)
    all_u = bool(senses) and all(_coerce_stratum(str(s["stratum"])) is Stratum.U for s in senses)

    if all_u:
        st = Stratum.U
    elif all_s3:
        st = Stratum.S3
    elif any(_coerce_stratum(str(s["stratum"])) is Stratum.S2 for s in non_isolated):
        st = Stratum.S2
    else:
        st = Stratum.S1

    branches: list[BranchExpansion] = []
    if len(non_isolated) > 1 or same_slot_fork:
        for s in non_isolated:
            branches.append(
                BranchExpansion(
                    branch_id=str(s["sense_id"]),
                    label=f"{glyph}[{s['slot']}]",
                    token=glyph,
                    weight_factor=Fraction(1, 1),
                    extra_views={
                        "wenli5_fiber": {
                            "glyph": glyph,
                            "slot": str(s["slot"]),
                            "sense_id": str(s["sense_id"]),
                            "operator": str(s.get("operator", "")),
                        }
                    },
                )
            )

    unmapped: tuple[str, ...] = ()
    effects: list[EffectSpec] = []
    touched: set[str] = set()
    if bare_fallback.startswith("unmapped_yet:"):
        unmapped = (glyph,)
        if st is not Stratum.U:
            effects.append(EffectSpec("mark_open_locus", target=f"wenli5_unmapped:{glyph}"))
    else:
        touched.add(f"wenli5_glyph:{glyph}")
        if st is Stratum.S3:
            effects.append(EffectSpec("add_commitment", target=f"wenli5:{glyph}", value="S3_normative"))
        elif st is not Stratum.U:
            effects.append(EffectSpec("set_view", target="wenli5_glyph", key=glyph, value=bare_fallback))

    anchors: tuple[str, ...] = ()
    if not st.forbid_lean_anchors and len(non_isolated) == 1:
        anchors = tuple(str(a) for a in non_isolated[0].get("lean_anchors", ()))

    return OperatorSpec(
        op_id=f"wenli5_glyph:{glyph}",
        skins={
            "zh": f"文理:{glyph}",
            "en": f"wenli5_{glyph}",
            "sym": f"Φ5({glyph})",
        },
        cluster=cluster,
        stratum=st,
        touched_dimensions=frozenset(touched),
        branch_expansions=tuple(branches),
        effects=tuple(effects),
        unmapped_tokens=unmapped,
        lean_anchors=anchors,
    )


def project_atlas_to_operators(
    atlas_or_path: Mapping[str, Any] | str | Path | None = None,
    *,
    operator_set: GrowingOperatorSet | None = None,
    register: bool = False,
) -> tuple[AtlasProjectionReport, GrowingOperatorSet]:
    """Project ``WENLI5``'s 28 multi-fiber operators into ``OperatorSpec`` / ``GrowingOperatorSet``."""
    atlas, source = load_slot_fiber_atlas(atlas_or_path)
    glyphs_map: Mapping[str, Mapping[str, Any]] = atlas["glyphs"]

    glyph_ops: list[OperatorSpec] = []
    sense_ops: list[OperatorSpec] = []
    meta_fork_glyphs: list[str] = []
    open_locus_glyphs: list[str] = []
    fw2_isolated_senses: list[str] = []

    target_set = operator_set if operator_set is not None else default_operator_set()

    for glyph in sorted(glyphs_map.keys()):
        entry = glyphs_map[glyph]
        cluster = _CLUSTER_BY_GLYPH.get(glyph, "关")
        g_op = _glyph_entry_to_operator(glyph, entry)
        glyph_ops.append(g_op)
        if register:
            target_set.register_external(g_op, allow_s1=True)

        if bool(entry.get("same_slot_meta_fork", False)):
            meta_fork_glyphs.append(glyph)
        if str(entry.get("bare_fallback", "")).startswith("unmapped_yet:"):
            open_locus_glyphs.append(glyph)

        for sense in entry.get("senses", ()):
            s_op = _sense_to_operator(glyph, cluster, sense)
            sense_ops.append(s_op)
            if register:
                target_set.register_external(s_op, allow_s1=True)
            if s_op.stratum in (Stratum.S3, Stratum.U):
                fw2_isolated_senses.append(s_op.op_id)

    report = AtlasProjectionReport(
        schema_version=str(atlas["schema_version"]),
        source=source,
        glyph_count=len(glyph_ops),
        sense_count=len(sense_ops),
        projected_glyph_ops=tuple(glyph_ops),
        projected_sense_ops=tuple(sense_ops),
        meta_fork_glyphs=tuple(meta_fork_glyphs),
        open_locus_glyphs=tuple(open_locus_glyphs),
        fw2_isolated_senses=tuple(fw2_isolated_senses),
    )
    return report, target_set


# ---------------------------------------------------------------------------
# 4. Ingest WENLI5 op=8 (slot-dispatch) & op=7 (fiber-ir) Payloads
# ---------------------------------------------------------------------------


def ingest_wenli_dispatch_payload(
    payload: Mapping[str, Any],
    *,
    atlas: Mapping[str, Any] | str | Path | None = None,
) -> DispatchProjectionResult:
    """Ingest a ``WENLI5`` ``op=8`` (``wenli-slot-dispatch-v1``) + ``op=7`` payload."""
    _reject_float_recursive(payload, "wenli_dispatch_payload")
    schema = str(payload.get("schema_version", WENLI5_SLOT_DISPATCH_SCHEMA))
    tokens_raw = payload.get("tokens", ())
    if not isinstance(tokens_raw, Sequence):
        raise ValueError("wenli_dispatch_payload.tokens must be a sequence")

    meta_forks = tuple(dict(mf) for mf in payload.get("meta_forks", ()))
    unmapped_loci = tuple(str(x) for x in payload.get("unmapped_loci", ()))
    compounds_preserved = tuple(str(x) for x in payload.get("compounds_preserved", ()))
    fw2_taint = str(payload.get("fw2_taint", "S1"))
    fiber_ir = dict(payload.get("fiber_ir", {}))

    if atlas is not None:
        load_slot_fiber_atlas(atlas)

    projected_ops: list[OperatorSpec] = []
    open_dims: set[str] = set(unmapped_loci)

    for idx, tok in enumerate(tokens_raw):
        if not isinstance(tok, Mapping):
            raise ValueError(f"tokens[{idx}] must be a mapping")
        glyph = str(tok.get("glyph", ""))
        slot = str(tok.get("slot", "CarrierNoun"))
        status = str(tok.get("status", "mapped"))
        sense_id = str(tok.get("sense_id") or f"{glyph}.{slot}")
        st = _coerce_stratum(str(tok.get("stratum", "S1")), f"tokens[{idx}].stratum")
        op_name = str(tok.get("operator") or sense_id)
        desugar_kind = str(tok.get("desugar_kind", ""))
        forbid_anchors = bool(tok.get("forbid_lean_anchors", st.forbid_lean_anchors))
        locus = str(tok.get("locus") or f"wenli_locus_{idx}")
        candidates = tuple(str(c) for c in tok.get("candidates", ()))
        cluster = _CLUSTER_BY_GLYPH.get(glyph, "关")

        if st.forbid_lean_anchors and not forbid_anchors:
            raise Firewall2Error(
                f"Dispatch token {glyph!r} ({sense_id!r}) in {st.value} must set forbid_lean_anchors=True"
            )

        if status in ("unmapped_yet", "open_locus") or locus in unmapped_loci:
            open_dims.add(locus)
            projected_ops.append(
                OperatorSpec(
                    op_id=f"w5_dispatch:{idx}:{glyph}:unmapped",
                    skins={"zh": glyph, "en": f"unmapped:{glyph}", "sym": f"?op_{glyph}"},
                    cluster=cluster,
                    stratum=st,
                    touched_dimensions=frozenset(),
                    unmapped_tokens=(glyph,),
                    effects=() if st is Stratum.U else (EffectSpec("mark_open_locus", target=locus),),
                )
            )
            continue

        branches: tuple[BranchExpansion, ...] = ()
        if status == "meta_fork" and len(candidates) > 1:
            branches = tuple(
                BranchExpansion(
                    branch_id=cand,
                    label=f"{glyph}[{slot}]::{cand}",
                    token=glyph,
                    weight_factor=Fraction(1, 1),
                    extra_views={"wenli5_dispatch": {"sense": cand, "slot": slot}},
                )
                for cand in candidates
            )

        if st is Stratum.U:
            effs: tuple[EffectSpec, ...] = ()
        elif st is Stratum.S3:
            effs = (
                EffectSpec("add_commitment", target=f"w5:{sense_id}", value="S3_normative"),
                EffectSpec("set_view", target="wenli5_dispatch", key=locus, value=op_name),
            )
        else:
            effs = (
                EffectSpec(
                    "set_view",
                    target="wenli5_dispatch",
                    key=locus,
                    value={"sense_id": sense_id, "operator": op_name, "desugar_kind": desugar_kind},
                ),
            )

        projected_ops.append(
            OperatorSpec(
                op_id=f"w5_dispatch:{idx}:{sense_id}",
                skins={"zh": f"{glyph}[{slot}]", "en": op_name, "sym": f"D({glyph}:{slot})"},
                cluster=cluster,
                stratum=st,
                touched_dimensions=frozenset({locus}),
                branch_expansions=branches,
                effects=effs,
            )
        )

    all_u = bool(projected_ops) and all(op.stratum is Stratum.U for op in projected_ops)
    init_stratum = Stratum.U if all_u else Stratum.S1
    init_world = Situation(
        world_id="wenli5_dispatch_w0",
        entities=frozenset({"discourse", "observer"}),
        attrs={"fiber_ir": fiber_ir} if fiber_ir else {},
        stratum=init_stratum,
        open_dimensions=frozenset(open_dims or {"unobserved_context"}),
    )
    space = SituationSpace(
        worlds=(init_world,),
        open_loci=tuple(sorted(open_dims or {"unobserved_context"})),
    )

    return DispatchProjectionResult(
        schema_version=schema,
        initial_space=space,
        operators=tuple(projected_ops),
        meta_forks=meta_forks,
        unmapped_loci=unmapped_loci,
        compounds_preserved=compounds_preserved,
        fw2_taint=fw2_taint,
        fiber_ir=fiber_ir,
    )


def ingest_unified_pipeline_payload(
    payload: Mapping[str, Any],
    *,
    atlas: Mapping[str, Any] | str | Path | None = None,
) -> DispatchProjectionResult:
    """Ingest a `wenli-unified-pipeline-v1` payload into `Thought Microscope` cleanly via `ingest_wenli_dispatch_payload`."""
    _reject_float_recursive(payload, "unified_pipeline_payload")
    slot_dispatch = payload.get("slot_dispatch") if isinstance(payload.get("slot_dispatch"), Mapping) else {}
    fiber_ir = payload.get("fiber_ir") if isinstance(payload.get("fiber_ir"), Mapping) else {}
    raw_dispatches = (
        slot_dispatch.get("dispatches")
        or fiber_ir.get("slot_dispatches")
        or payload.get("tokens")
        or ()
    )
    tokens: list[dict[str, Any]] = []
    for idx, d in enumerate(raw_dispatches):
        if not isinstance(d, Mapping):
            continue
        glyph = str(d.get("glyph", ""))
        slot = str(d.get("slot") or "CarrierNoun")
        res_kind = str(d.get("resolution_kind", "slotted"))
        status = "unmapped_yet" if d.get("rule2_empirical_boundary") or res_kind == "unmapped_yet" else (
            "meta_fork" if res_kind == "meta_fork" else "mapped"
        )
        tokens.append({
            "glyph": glyph,
            "slot": slot,
            "status": status,
            "sense_id": d.get("sense_id") or f"{glyph}.{slot}",
            "stratum": str(d.get("stratum", "S1")),
            "operator": str(d.get("operator") or f"{glyph}[{slot}]"),
            "desugar_kind": str(d.get("desugar_kind", "")),
            "forbid_lean_anchors": bool(d.get("forbid_lean_anchors", False)),
            "locus": str(d.get("locus") or f"wenli_locus_{idx}"),
            "candidates": list(d.get("candidates", ())),
        })

    unmapped_loci: list[str] = []
    for u in payload.get("unmapped_yet", ()) or ():
        s = f"?op_{u}" if not str(u).startswith("?op_") else str(u)
        if s not in unmapped_loci:
            unmapped_loci.append(s)
    for u in slot_dispatch.get("unmapped_ru", ()) or ():
        s = f"?op_{u}" if not str(u).startswith("?op_") else str(u)
        if s not in unmapped_loci:
            unmapped_loci.append(s)

    meta_forks = [
        mf if isinstance(mf, Mapping) else {"locus": str(mf)}
        for mf in (slot_dispatch.get("meta_forks") or fiber_ir.get("meta_forks") or ())
    ]
    fw2_taint = str(payload.get("unified_stratum") or fiber_ir.get("mode_stratum") or "S1")
    normalized = {
        "schema_version": WENLI5_SLOT_DISPATCH_SCHEMA,
        "tokens": tokens,
        "meta_forks": meta_forks,
        "unmapped_loci": unmapped_loci,
        "compounds_preserved": list(slot_dispatch.get("atomic_guards", ())),
        "fw2_taint": fw2_taint,
        "fiber_ir": dict(fiber_ir),
    }
    return ingest_wenli_dispatch_payload(normalized, atlas=atlas)


def export_reified_operator_to_wenli_growth(
    op_spec: OperatorSpec,
    *,
    horizon_id: str,
    target_struct_node: str = "经验展开",
    provenance_note: str = "",
    timestamp: str = "",
) -> dict[str, Any]:
    """Export a reified `S2` `OperatorSpec` into the canonical `wenli_growth.py` `CalibratedEdge [S2]` schema."""
    validate_operator_firewall(op_spec)
    _reject_float_recursive(horizon_id, "horizon_id")
    clean_horizon = str(horizon_id).strip()
    if not clean_horizon:
        raise ValueError("export_reified_operator_to_wenli_growth requires non-empty horizon_id")
    if op_spec.stratum in (Stratum.S3, Stratum.U):
        raise Firewall2Error(
            f"E_FW2_BLOCK: cannot export {op_spec.stratum.value} operator {op_spec.op_id!r} to wenli_growth"
        )
    if op_spec.stratum is Stratum.S1:
        raise S1ImmutableError(
            f"E_S1_IMMUTABLE: S1 core operator {op_spec.op_id!r} cannot be exported as an empirical S2 growth patch"
        )
    if op_spec.lean_anchors:
        raise Firewall2Error("E_FW2_BLOCK: empirical S2 growth candidate must have lean_anchors == []")

    node_name = op_spec.skin_for("zh") or op_spec.op_id
    target_node = str(target_struct_node).strip() or "经验展开"
    note_str = provenance_note.strip() or f"reified:{op_spec.op_id}:{op_spec.cluster}"
    guard_payload = {
        "kind": "LueV",
        "scope": f"境:{clean_horizon}",
        "predicate": f"{node_name} -> {target_node}",
        "requires_probe": True,
        "invalidated_by_horizons": [],
    }
    edge_id = f"sitop_cal_{op_spec.op_id.replace(':', '_')}_{clean_horizon}"
    prov_basis = {
        "edge_id": edge_id,
        "node_name": node_name,
        "target_struct_node": target_node,
        "horizon": clean_horizon,
        "literal": list(op_spec.idiom_delta.literal_op_ids) if op_spec.idiom_delta is not None else [op_spec.op_id],
        "notes": [note_str],
    }

    try:
        from daoli.semantic_compiler import wenli_growth

        prov_sha = wenli_growth._canonical_sha256(prov_basis)  # type: ignore[attr-defined]
        patch = wenli_growth.GrowthCandidatePatch(
            edge_id=edge_id,
            node_name=node_name,
            target_struct_node=target_node,
            horizon_guard=guard_payload,
            provenance_sha256=prov_sha,
            observation_count=1,
            distinct_days=1,
            timestamps=(timestamp,) if timestamp else (),
            notes=(note_str,),
        )
        return patch.to_dict()
    except Exception:
        raw = json.dumps(prov_basis, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        prov_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        return {
            "tier": 3,
            "edge_kind": "CalibratedEdge",
            "edge_id": edge_id,
            "node_name": node_name,
            "target_struct_node": target_node,
            "mode_base": "yan",
            "stratum": "S2",
            "status": "unmapped_yet_candidate",
            "horizon_guard": guard_payload,
            "provenance_sha256": prov_sha,
            "observation_count": 1,
            "distinct_days": 1,
            "timestamps": [timestamp] if timestamp else [],
            "notes": [note_str],
            "outside_dcert": True,
            "mutates_s1": False,
            "lean_anchors": [],
            "refines_edge": None,
            "split_into": [],
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }


__all__ = [
    "AtlasProjectionReport",
    "DEFAULT_SLOT_FIBER_ATLAS_PATH",
    "DispatchProjectionResult",
    "GLYPH_GROUPS",
    "SYNTACTIC_SLOT_ENUM",
    "WENLI5_ATLAS_SCHEMA_VERSION",
    "WENLI5_FIBER_IR_SCHEMA",
    "WENLI5_SLOT_DISPATCH_SCHEMA",
    "build_reference_slot_fiber_atlas",
    "daoli_situation_to_space",
    "export_reified_operator_to_wenli_growth",
    "ingest_unified_pipeline_payload",
    "ingest_wenli_dispatch_payload",
    "load_slot_fiber_atlas",
    "project_atlas_to_operators",
    "relational_state_to_situation",
    "unfolding_state_to_situation",
    "validate_slot_fiber_atlas",
]
