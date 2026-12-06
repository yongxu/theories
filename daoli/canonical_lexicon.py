"""Canonical Single-Source-of-Truth Lexicon for Seeing the Way (见道).

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).

Serves as the authoritative lexical, relational-unfolding, role-contraction,
Wall 3 combinator, dual-firewall split, and school-normalization spine shared
across:
  - ``daoli.zh_grammar`` (lossless surface compatibility, 23 -> 11 -> 8 roles)
  - ``daoli.semantic_compiler.lexicon``
  - ``daoli.semantic_compiler.bridge_zh_grammar``
  - ``daoli.semantic_compiler.bridge_cgg`` / ``daoli-cgg`` (ConstId 1..23)
  - ``daoli.lsp`` / ``daoli.semantic_compiler.cli`` / VS Code extension
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum
from typing import Any


# ---------------------------------------------------------------------------
# 1. Eight Relational Unfolding Modes & Positional Specializations
# ---------------------------------------------------------------------------


class UnfoldingMode(str, Enum):
    """Eight relational unfolding modes grounding glyphs in causal unfolding."""

    COUPLING_BEARING = "coupling_bearing"
    HALTING_CLOSING = "halting_closing"
    OPENING_PASSTHROUGH = "opening_passthrough"
    SPLITTING_MERGING = "splitting_merging"
    FEEDBACK_FIXPOINT = "feedback_fixpoint"
    PROJECTING_NAMING = "projecting_naming"
    TURNING_REVERSING = "turning_reversing"
    SUSTAINING_DISSIPATING = "sustaining_dissipating"


class PositionalShiftMode(str, Enum):
    """Classical positional unfolding specializations over a base lexical entry.

    Models ``名动`` / ``意动`` / ``使动`` as positional unfolding specializations
    over a single relational entry rather than Indo-European POS exceptions.
    """

    NONE = "none"
    MING_DONG = "ming_dong"  # 名动: carrier/noun in predicate position -> Bearer/unfold
    YI_DONG = "yi_dong"      # 意动: putative Coupling(observer, observed, fiber_map, ())
    SHI_DONG = "shi_dong"    # 使动: causative TransitionStep moving target toward V


@dataclass(frozen=True, slots=True)
class UnfoldingModeSpec:
    """Metadata binding an ``UnfoldingMode`` to exemplars, semantics, and Wall 3."""

    mode: UnfoldingMode
    zh_label: str
    exemplars: tuple[str, ...]
    unfolding_semantics: str
    combinator_symbols: tuple[str, ...]
    const_ids: tuple[int, ...]


UNFOLDING_MODE_SPECS: dict[UnfoldingMode, UnfoldingModeSpec] = {
    UnfoldingMode.COUPLING_BEARING: UnfoldingModeSpec(
        mode=UnfoldingMode.COUPLING_BEARING,
        zh_label="缘承系",
        exemplars=("缘", "承", "系", "附", "及"),
        unfolding_semantics="Establishes or reads Coupling or dependency Edge",
        combinator_symbols=("K4.FiberPin", "K1.App"),
        const_ids=(15, 4),
    ),
    UnfoldingMode.HALTING_CLOSING: UnfoldingModeSpec(
        mode=UnfoldingMode.HALTING_CLOSING,
        zh_label="止闭塞",
        exemplars=("止", "闭", "塞", "绝", "息"),
        unfolding_semantics="RestrictTransitions / closes causal pass-through / fixes Blocked",
        combinator_symbols=("K2.Restrict",),
        const_ids=(7,),
    ),
    UnfoldingMode.OPENING_PASSTHROUGH: UnfoldingModeSpec(
        mode=UnfoldingMode.OPENING_PASSTHROUGH,
        zh_label="开通贯",
        exemplars=("开", "通", "贯", "放", "释"),
        unfolding_semantics="AllowTransitions / restores SupportFlow / opens future (x + f(x))",
        combinator_symbols=("K5.Reach",),
        const_ids=(20,),
    ),
    UnfoldingMode.SPLITTING_MERGING: UnfoldingModeSpec(
        mode=UnfoldingMode.SPLITTING_MERGING,
        zh_label="分合归",
        exemplars=("分", "离", "合", "同", "归"),
        unfolding_semantics="SplitEntity / MergeEntities with part/seam invariance",
        combinator_symbols=("K2.ProjDom", "K3.Prod"),
        const_ids=(8, 10),
    ),
    UnfoldingMode.FEEDBACK_FIXPOINT: UnfoldingModeSpec(
        mode=UnfoldingMode.FEEDBACK_FIXPOINT,
        zh_label="复常循",
        exemplars=("复", "常", "生生", "自", "循"),
        unfolding_semantics="Cyclic feedback / renewal vs capture fixpoint",
        combinator_symbols=("K5.Gfp", "K5.Lfp"),
        const_ids=(18, 17),
    ),
    UnfoldingMode.PROJECTING_NAMING: UnfoldingModeSpec(
        mode=UnfoldingMode.PROJECTING_NAMING,
        zh_label="名指观",
        exemplars=("名", "指", "观", "谓", "以为"),
        unfolding_semantics="Coupling fiber projection (PERSPECTIVE), tracking disturbance",
        combinator_symbols=("K4.ExactSummary", "K4.ContextEq"),
        const_ids=(14, 13),
    ),
    UnfoldingMode.TURNING_REVERSING: UnfoldingModeSpec(
        mode=UnfoldingMode.TURNING_REVERSING,
        zh_label="反化返",
        exemplars=("反", "化", "变", "移", "返"),
        unfolding_semantics="Flow/direction reversal or pre-collapse turn",
        combinator_symbols=("K3.Swap", "K4.OpSeq"),
        const_ids=(12, 16),
    ),
    UnfoldingMode.SUSTAINING_DISSIPATING: UnfoldingModeSpec(
        mode=UnfoldingMode.SUSTAINING_DISSIPATING,
        zh_label="养损竭",
        exemplars=("养", "损", "竭", "亏", "益"),
        unfolding_semantics="Exact Fraction positive/negative DeltaAttr & SupportFlow budget",
        combinator_symbols=("K2.SigmaRefine", "K4.OpSeq"),
        const_ids=(6, 16),
    ),
}


@dataclass(frozen=True, slots=True)
class PositionalShiftSpec:
    """Specification of how a base entry specializes in a syntactic position."""

    mode: PositionalShiftMode
    zh_name: str
    role_transform: str
    coupling_effect: str
    description: str


POSITIONAL_SHIFT_SPECS: dict[PositionalShiftMode, PositionalShiftSpec] = {
    PositionalShiftMode.NONE: PositionalShiftSpec(
        mode=PositionalShiftMode.NONE,
        zh_name="本位",
        role_transform="direct",
        coupling_effect="direct_predicate_unfolding",
        description="Direct predicate unfolding at head position.",
    ),
    PositionalShiftMode.MING_DONG: PositionalShiftSpec(
        mode=PositionalShiftMode.MING_DONG,
        zh_name="名动",
        role_transform="bearer_to_domain_unfolding",
        coupling_effect="locus_config_coupling",
        description="Noun/carrier N in predicate position unfolds Bearer coupling locus X to N-typed role.",
    ),
    PositionalShiftMode.YI_DONG: PositionalShiftSpec(
        mode=PositionalShiftMode.YI_DONG,
        zh_name="意动",
        role_transform="observer_observed_fiber",
        coupling_effect="immanent_zero_disturbance_coupling",
        description="Putative Coupling(observer, X, fiber_map, disturbance=()) without mutating X unless declared.",
    ),
    PositionalShiftMode.SHI_DONG: PositionalShiftSpec(
        mode=PositionalShiftMode.SHI_DONG,
        zh_name="使动",
        role_transform="agent_to_causative_target",
        coupling_effect="transition_step_intervention",
        description="Causative TransitionStep driving target X toward V with DO_INTERVENE counterfactual witness.",
    ),
}


# ---------------------------------------------------------------------------
# 2. Surface-Compatibility Role Enums, Strata & Contraction Tables (23->11->8)
# ---------------------------------------------------------------------------


class RoleKind(str, Enum):
    ENTITY = "entity"
    COUNT_MEASURE = "count_measure"
    SCALE_MEASURE = "scale_measure"
    STATE = "state"
    RESULT_STATE = "result_state"
    ACTION = "action"
    RELATION = "relation"
    PROPOSITION = "proposition"
    OTHER = "other"


class RoleSlot(str, Enum):
    SUBJECT = "subject"
    AGENT = "agent"
    PATIENT = "patient"
    MEANS = "means"
    TARGET = "target"
    LIVE = "live"
    SUMMARY = "summary"
    CTX = "ctx"
    REL = "rel"
    STEP_REL = "step_rel"
    SRC = "src"
    DST = "dst"
    SCALE = "scale"
    LEFT = "left"
    RIGHT = "right"
    HEAD = "head"
    MOD = "mod"
    PRED = "pred"
    DOMAIN = "domain"
    BODY = "body"
    ARG = "arg"
    RESULT = "result"
    VALUE = "value"


class ConstructionKind(str, Enum):
    MODIFY = "modify"
    OBJECT = "object"
    SUBJECT_PRED = "subject_pred"
    RESULTATIVE = "resultative"
    COORDINATE = "coordinate"


class ParticleKind(str, Enum):
    ZHI = "zhi"
    SUO = "suo"
    ZHE = "zhe"
    KE = "ke"
    SHOU = "shou"
    YI = "yi"
    YU = "yu"
    YU_CHI = "yu_chi"
    YAN = "yan"
    ZI = "zi"
    ZHI_DST = "zhi_dst"
    RUO = "ruo"
    ZE = "ze"
    JI = "ji"
    BU = "bu"
    FEI = "fei"
    WU = "wu"
    MI = "mi"
    FAN = "fan"
    YOU = "you"
    ER = "er"
    QIE = "qie"
    HUO = "huo"
    YU_WITH = "yu_with"
    IFF_END = "iff_end"
    IFF_INFIX = "iff_infix"
    BU_YU = "bu_yu"
    YU_GT = "yu_gt"
    BU_JI = "bu_ji"
    TONG_YU = "tong_yu"
    XIANG_TONG = "xiang_tong"
    BI_HE = "bi_he"
    JU = "ju"
    BU_JU = "bu_ju"


class Totality(str, Enum):
    TOTAL = "total"
    PARTIAL = "partial"


class Wall3Generator(str, Enum):
    LEAF = "leaf"
    K_1 = "K_1"
    K_2 = "K_2"
    K_3 = "K_3"
    K_4 = "K_4"
    K_5 = "K_5"
    K_6A = "K_6a"
    K_6B = "K_6b"
    K_6C = "K_6c"


class CggRoleSlot(str, Enum):
    AGENT = "agent"
    PATIENT = "patient"
    SUBJECT = "subject"
    MEANS = "means"
    TARGET = "target"
    CONTEXT = "context"
    REL = "rel"
    SCALE = "scale"
    DOMAIN = "domain"
    RESULT = "result"
    BODY = "body"


class KernelRoleSlot(str, Enum):
    ANY = "Any"
    PREMISE = "Premise"
    WITNESS = "Witness"
    DOMAIN = "Domain"
    VALUE = "Value"
    PROOF = "Proof"
    MOTIVE = "Motive"
    ELIM = "Elim"


class RoleSubTag(str, Enum):
    PRIMARY = "primary"
    SUBJECT_SUB = "subjectSub"
    REL_SUB = "relSub"
    SCALE_SUB = "scaleSub"


class KernelStratum(str, Enum):
    S1 = "S1"
    S2 = "S2"
    S3 = "S3"
    U = "U"


_KERNEL_STRATUM_RANK: dict[KernelStratum, int] = {
    KernelStratum.S1: 1,
    KernelStratum.S2: 2,
    KernelStratum.S3: 3,
}


def stratum_le(a: KernelStratum | str, b: KernelStratum | str) -> bool:
    """Partial stratum order: S1 <= S2 <= S3 and U <= U, with U strictly isolated."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return sa is sb
    return _KERNEL_STRATUM_RANK[sa] <= _KERNEL_STRATUM_RANK[sb]


def stratum_join_isolated(a: KernelStratum | str, b: KernelStratum | str) -> KernelStratum | None:
    """Join-semilattice on {S1, S2, S3}; joining U with any non-U returns None."""
    sa = a if isinstance(a, KernelStratum) else KernelStratum(a)
    sb = b if isinstance(b, KernelStratum) else KernelStratum(b)
    if sa is KernelStratum.U and sb is KernelStratum.U:
        return KernelStratum.U
    if sa is KernelStratum.U or sb is KernelStratum.U:
        return None
    return sa if _KERNEL_STRATUM_RANK[sa] >= _KERNEL_STRATUM_RANK[sb] else sb


ZH23_TO_CGG11: dict[RoleSlot, CggRoleSlot] = {
    RoleSlot.SUBJECT: CggRoleSlot.SUBJECT,
    RoleSlot.AGENT: CggRoleSlot.AGENT,
    RoleSlot.PATIENT: CggRoleSlot.PATIENT,
    RoleSlot.MEANS: CggRoleSlot.MEANS,
    RoleSlot.TARGET: CggRoleSlot.TARGET,
    RoleSlot.LIVE: CggRoleSlot.CONTEXT,
    RoleSlot.SUMMARY: CggRoleSlot.RESULT,
    RoleSlot.CTX: CggRoleSlot.CONTEXT,
    RoleSlot.REL: CggRoleSlot.REL,
    RoleSlot.STEP_REL: CggRoleSlot.REL,
    RoleSlot.SRC: CggRoleSlot.AGENT,
    RoleSlot.DST: CggRoleSlot.PATIENT,
    RoleSlot.SCALE: CggRoleSlot.SCALE,
    RoleSlot.LEFT: CggRoleSlot.AGENT,
    RoleSlot.RIGHT: CggRoleSlot.PATIENT,
    RoleSlot.HEAD: CggRoleSlot.SUBJECT,
    RoleSlot.MOD: CggRoleSlot.CONTEXT,
    RoleSlot.PRED: CggRoleSlot.BODY,
    RoleSlot.DOMAIN: CggRoleSlot.DOMAIN,
    RoleSlot.BODY: CggRoleSlot.BODY,
    RoleSlot.ARG: CggRoleSlot.PATIENT,
    RoleSlot.RESULT: CggRoleSlot.RESULT,
    RoleSlot.VALUE: CggRoleSlot.PATIENT,
}

KERNEL8_TO_CGG11: dict[KernelRoleSlot, CggRoleSlot] = {
    KernelRoleSlot.ANY: CggRoleSlot.BODY,
    KernelRoleSlot.PREMISE: CggRoleSlot.CONTEXT,
    KernelRoleSlot.WITNESS: CggRoleSlot.AGENT,
    KernelRoleSlot.DOMAIN: CggRoleSlot.DOMAIN,
    KernelRoleSlot.VALUE: CggRoleSlot.PATIENT,
    KernelRoleSlot.PROOF: CggRoleSlot.MEANS,
    KernelRoleSlot.MOTIVE: CggRoleSlot.TARGET,
    KernelRoleSlot.ELIM: CggRoleSlot.RESULT,
}

CGG11_TO_KERNEL8: dict[CggRoleSlot, KernelRoleSlot] = {
    CggRoleSlot.BODY: KernelRoleSlot.ANY,
    CggRoleSlot.CONTEXT: KernelRoleSlot.PREMISE,
    CggRoleSlot.AGENT: KernelRoleSlot.WITNESS,
    CggRoleSlot.DOMAIN: KernelRoleSlot.DOMAIN,
    CggRoleSlot.PATIENT: KernelRoleSlot.VALUE,
    CggRoleSlot.MEANS: KernelRoleSlot.PROOF,
    CggRoleSlot.TARGET: KernelRoleSlot.MOTIVE,
    CggRoleSlot.RESULT: KernelRoleSlot.ELIM,
    CggRoleSlot.SUBJECT: KernelRoleSlot.DOMAIN,
    CggRoleSlot.REL: KernelRoleSlot.PREMISE,
    CggRoleSlot.SCALE: KernelRoleSlot.DOMAIN,
}

CGG11_TO_SEMANTIC_ROLE: dict[CggRoleSlot, str] = {
    CggRoleSlot.AGENT: "agent",
    CggRoleSlot.PATIENT: "target",
    CggRoleSlot.SUBJECT: "subject",
    CggRoleSlot.MEANS: "means",
    CggRoleSlot.TARGET: "recipient",
    CggRoleSlot.CONTEXT: "context",
    CggRoleSlot.REL: "rel",
    CggRoleSlot.SCALE: "scale",
    CggRoleSlot.DOMAIN: "domain",
    CggRoleSlot.RESULT: "effect",
    CggRoleSlot.BODY: "body",
}

FINE_ROLE_SLOT_OVERRIDES: dict[RoleSlot, str] = {
    RoleSlot.TARGET: "target",
    RoleSlot.PATIENT: "target",
    RoleSlot.SRC: "source",
    RoleSlot.DST: "recipient",
    RoleSlot.LEFT: "lhs",
    RoleSlot.RIGHT: "rhs",
    RoleSlot.HEAD: "head",
    RoleSlot.MOD: "modifier",
    RoleSlot.PRED: "predicate",
    RoleSlot.LIVE: "live",
    RoleSlot.SUMMARY: "summary",
    RoleSlot.ARG: "arg",
    RoleSlot.VALUE: "value",
    RoleSlot.STEP_REL: "step_rel",
}

ROLE_KIND_TO_SEMANTIC_SLOT: dict[RoleKind, str] = {
    RoleKind.ENTITY: "target",
    RoleKind.COUNT_MEASURE: "scale",
    RoleKind.SCALE_MEASURE: "scale",
    RoleKind.STATE: "view",
    RoleKind.RESULT_STATE: "effect",
    RoleKind.ACTION: "action",
    RoleKind.RELATION: "rel",
    RoleKind.PROPOSITION: "body",
    RoleKind.OTHER: "context",
}


def project_zh23_to_cgg11(slot: RoleSlot | str) -> CggRoleSlot:
    s = slot if isinstance(slot, RoleSlot) else RoleSlot(slot)
    return ZH23_TO_CGG11[s]


def project_cgg11_to_kernel8(slot: CggRoleSlot | str) -> KernelRoleSlot:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    return CGG11_TO_KERNEL8[s]


def embed_kernel8_to_cgg11(slot: KernelRoleSlot | str) -> CggRoleSlot:
    s = slot if isinstance(slot, KernelRoleSlot) else KernelRoleSlot(slot)
    return KERNEL8_TO_CGG11[s]


def project_zh23_to_kernel8(slot: RoleSlot | str) -> KernelRoleSlot:
    return project_cgg11_to_kernel8(project_zh23_to_cgg11(slot))


def role_sub_tag(slot: CggRoleSlot | str) -> RoleSubTag:
    s = slot if isinstance(slot, CggRoleSlot) else CggRoleSlot(slot)
    if s is CggRoleSlot.SUBJECT:
        return RoleSubTag.SUBJECT_SUB
    if s is CggRoleSlot.REL:
        return RoleSubTag.REL_SUB
    if s is CggRoleSlot.SCALE:
        return RoleSubTag.SCALE_SUB
    return RoleSubTag.PRIMARY


def restore_role_slot_11(kernel_slot: KernelRoleSlot | str, sub_tag: RoleSubTag | str) -> CggRoleSlot:
    k = kernel_slot if isinstance(kernel_slot, KernelRoleSlot) else KernelRoleSlot(kernel_slot)
    tag = sub_tag if isinstance(sub_tag, RoleSubTag) else RoleSubTag(sub_tag)
    if k is KernelRoleSlot.DOMAIN:
        if tag is RoleSubTag.SUBJECT_SUB:
            return CggRoleSlot.SUBJECT
        if tag is RoleSubTag.SCALE_SUB:
            return CggRoleSlot.SCALE
        return KERNEL8_TO_CGG11[k]
    if k is KernelRoleSlot.PREMISE:
        if tag is RoleSubTag.REL_SUB:
            return CggRoleSlot.REL
        return KERNEL8_TO_CGG11[k]
    return KERNEL8_TO_CGG11[k]


ROLE_CONTRACTION_TABLE: tuple[dict[str, Any], ...] = (
    {
        "zh23": (RoleSlot.BODY, RoleSlot.PRED),
        "cgg11": CggRoleSlot.BODY,
        "kernel8": KernelRoleSlot.ANY,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("body", "predicate"),
    },
    {
        "zh23": (RoleSlot.CTX, RoleSlot.LIVE, RoleSlot.MOD),
        "cgg11": CggRoleSlot.CONTEXT,
        "kernel8": KernelRoleSlot.PREMISE,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("context", "live", "modifier"),
    },
    {
        "zh23": (RoleSlot.AGENT, RoleSlot.SRC, RoleSlot.LEFT),
        "cgg11": CggRoleSlot.AGENT,
        "kernel8": KernelRoleSlot.WITNESS,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("agent", "source", "lhs"),
    },
    {
        "zh23": (RoleSlot.DOMAIN,),
        "cgg11": CggRoleSlot.DOMAIN,
        "kernel8": KernelRoleSlot.DOMAIN,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("domain",),
    },
    {
        "zh23": (RoleSlot.PATIENT, RoleSlot.DST, RoleSlot.RIGHT, RoleSlot.ARG, RoleSlot.VALUE),
        "cgg11": CggRoleSlot.PATIENT,
        "kernel8": KernelRoleSlot.VALUE,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("target", "recipient", "rhs", "arg", "value"),
    },
    {
        "zh23": (RoleSlot.MEANS,),
        "cgg11": CggRoleSlot.MEANS,
        "kernel8": KernelRoleSlot.PROOF,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("means",),
    },
    {
        "zh23": (RoleSlot.TARGET,),
        "cgg11": CggRoleSlot.TARGET,
        "kernel8": KernelRoleSlot.MOTIVE,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("target",),
    },
    {
        "zh23": (RoleSlot.RESULT, RoleSlot.SUMMARY),
        "cgg11": CggRoleSlot.RESULT,
        "kernel8": KernelRoleSlot.ELIM,
        "sub_tag": RoleSubTag.PRIMARY,
        "semantic_slots": ("effect", "summary"),
    },
    {
        "zh23": (RoleSlot.SUBJECT, RoleSlot.HEAD),
        "cgg11": CggRoleSlot.SUBJECT,
        "kernel8": KernelRoleSlot.DOMAIN,
        "sub_tag": RoleSubTag.SUBJECT_SUB,
        "semantic_slots": ("subject", "head"),
    },
    {
        "zh23": (RoleSlot.REL, RoleSlot.STEP_REL),
        "cgg11": CggRoleSlot.REL,
        "kernel8": KernelRoleSlot.PREMISE,
        "sub_tag": RoleSubTag.REL_SUB,
        "semantic_slots": ("rel", "step_rel"),
    },
    {
        "zh23": (RoleSlot.SCALE,),
        "cgg11": CggRoleSlot.SCALE,
        "kernel8": KernelRoleSlot.DOMAIN,
        "sub_tag": RoleSubTag.SCALE_SUB,
        "semantic_slots": ("scale",),
    },
)


# ---------------------------------------------------------------------------
# 3. Wall 3 Algebra & ConstId 1..23 Combinators
# ---------------------------------------------------------------------------


CONSTRUCTION_TO_WALL3_GENERATOR: dict[ConstructionKind, Wall3Generator] = {
    ConstructionKind.MODIFY: Wall3Generator.K_2,
    ConstructionKind.OBJECT: Wall3Generator.K_1,
    ConstructionKind.SUBJECT_PRED: Wall3Generator.K_1,
    ConstructionKind.RESULTATIVE: Wall3Generator.K_4,
    ConstructionKind.COORDINATE: Wall3Generator.K_3,
}

WALL3_ALGEBRA_SPEC: dict[str, dict[str, Any]] = {
    "K_1": {
        "name": "Predicative Role-Typed Abstraction & Application",
        "symbol": "Pi / Lam / App (Let derived)",
        "padoa_theorem": "wall3_k1_app_pi_independent",
        "subsumes": ("C5_extract", "C8_valence"),
    },
    "K_2": {
        "name": "Single-Carrier Subtype & Asymmetric Fiber Refinement",
        "symbol": "Subtype / Restrict / Sigma",
        "padoa_theorem": "wall3_k2_sigma_refine_independent",
        "subsumes": ("C1_modify", "C2_fiber", "C5_bearer"),
    },
    "K_3": {
        "name": "Cartesian Product & Conjunction (Swap derived)",
        "symbol": "Prod / Meet / Swap",
        "padoa_theorem": "wall3_k3_prod_sym_independent",
        "subsumes": ("C6_mutual", "COORDINATE"),
    },
    "K_4": {
        "name": "Quotient, Contextual Summary & Fiber-Pin",
        "symbol": "ContextEq / ExactSummary / FiberPin",
        "padoa_theorem": "wall3_k4_quotient_fiber_independent",
        "subsumes": ("C3_quotient_blindness", "C4_frame", "C8_fiber_pin"),
    },
    "K_5": {
        "name": "Inductive / Coinductive Fixed Point (Reach & Box derived)",
        "symbol": "Lfp / Gfp / Box / Reach",
        "padoa_theorem": "wall3_k5_fixpoint_independent",
        "subsumes": ("C7_redup_iter",),
    },
    "K_6a": {
        "name": "Firewall 1 Empirical Finite-Window Gate",
        "symbol": "WindowClosed / finiteWindow",
        "padoa_theorem": "wall3_k6a_fw1_gate_independent",
        "stratum": "S2",
    },
    "K_6b": {
        "name": "Firewall 2 Normative Taint & ParamIndep Gate",
        "symbol": "ParamIndep / TaintEffect / empty_dyn",
        "padoa_theorem": "wall3_k6b_fw2_gate_independent",
        "stratum": "S3",
    },
    "K_6c": {
        "name": "Wall 4 Stratified Meta-Reference Gate",
        "symbol": "Quote_n / L_{n+1} / Level",
        "padoa_theorem": "wall3_k6c_wall4_gate_independent",
        "stratum": "U",
    },
}


@dataclass(frozen=True, slots=True)
class CombinatorSpec:
    """Canonical ``ConstId 1..=23`` combinator matching ``daoli-cgg::ir::CombinatorSymbol``."""

    const_id: int
    symbol: str
    kernel_decl: str
    group: str
    binary: bool
    stratum: str = "S1"


CONST_ID_COMBINATORS: dict[str, CombinatorSpec] = {
    "Core.Root": CombinatorSpec(1, "Core.Root", "Core_Root", "leaf", False, "S1"),
    "K1.Pi": CombinatorSpec(2, "K1.Pi", "K1_Pi", "K_1", True, "S1"),
    "K1.Lam": CombinatorSpec(3, "K1.Lam", "K1_Lam", "K_1", True, "S1"),
    "K1.App": CombinatorSpec(4, "K1.App", "K1_App", "K_1", True, "S1"),
    "K1.Let": CombinatorSpec(5, "K1.Let", "K1_Let", "K_1", True, "S1"),
    "K2.SigmaRefine": CombinatorSpec(6, "K2.SigmaRefine", "K2_SigmaRefine", "K_2", True, "S1"),
    "K2.Restrict": CombinatorSpec(7, "K2.Restrict", "K2_Restrict", "K_2", True, "S1"),
    "K2.ProjDom": CombinatorSpec(8, "K2.ProjDom", "K2_ProjDom", "K_2", False, "S1"),
    "K2.ProjCod": CombinatorSpec(9, "K2.ProjCod", "K2_ProjCod", "K_2", False, "S1"),
    "K3.Prod": CombinatorSpec(10, "K3.Prod", "K3_Prod", "K_3", True, "S1"),
    "K3.Meet": CombinatorSpec(11, "K3.Meet", "K3_Meet", "K_3", True, "S1"),
    "K3.Swap": CombinatorSpec(12, "K3.Swap", "K3_Swap", "K_3", False, "S1"),
    "K4.ContextEq": CombinatorSpec(13, "K4.ContextEq", "K4_ContextEq", "K_4", False, "S1"),
    "K4.ExactSummary": CombinatorSpec(14, "K4.ExactSummary", "K4_ExactSummary", "K_4", False, "S1"),
    "K4.FiberPin": CombinatorSpec(15, "K4.FiberPin", "K4_FiberPin", "K_4", False, "S1"),
    "K4.OpSeq": CombinatorSpec(16, "K4.OpSeq", "K4_OpSeq", "K_4", True, "S1"),
    "K5.Lfp": CombinatorSpec(17, "K5.Lfp", "K5_Lfp", "K_5", False, "S1"),
    "K5.Gfp": CombinatorSpec(18, "K5.Gfp", "K5_Gfp", "K_5", False, "S1"),
    "K5.Box": CombinatorSpec(19, "K5.Box", "K5_Box", "K_5", True, "S1"),
    "K5.Reach": CombinatorSpec(20, "K5.Reach", "K5_Reach", "K_5", False, "S1"),
    "K6a.MonitorFW1": CombinatorSpec(21, "K6a.MonitorFW1", "K6a_MonitorFW1", "K_6a", False, "S2"),
    "K6b.OfferFW2": CombinatorSpec(22, "K6b.OfferFW2", "K6b_OfferFW2", "K_6b", False, "S3"),
    "K6c.QuoteWall4": CombinatorSpec(23, "K6c.QuoteWall4", "K6c_QuoteWall4", "K_6c", False, "S1"),
}

CONST_ID_BY_NUMBER: dict[int, CombinatorSpec] = {
    spec.const_id: spec for spec in CONST_ID_COMBINATORS.values()
}


# ---------------------------------------------------------------------------
# 4. Unified Wall 3, Dual-Firewall & Rule 2 Tables
# ---------------------------------------------------------------------------


IDIOM_DRIFT_CRITERIA: tuple[tuple[str, str], ...] = (
    ("T1", "Non-compositionality: meaning(AB) != eval(K_k(A, B))"),
    ("T2", "Diachronic irreversibility: historical shift severed synchronic trace"),
    ("T3", "Atomic holistic binding: bound as Term.Const(holistic_id)"),
    ("T4", "Rule 2 & Firewall honesty: explicit idiom_drift tag, never erases unmapped_yet"),
)

IDIOM_DRIFT_LEXICON: dict[str, dict[str, Any]] = {
    "东西": {
        "word": "东西",
        "tag": "idiom_drift",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "domain_entity_carrier",
        "literal_parts": ("东", "西"),
    },
    "马上": {
        "word": "马上",
        "tag": "idiom_drift",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "temporal_immediate",
        "literal_parts": ("马", "上"),
    },
    "左右": {
        "word": "左右",
        "tag": "idiom_drift_when_approx",
        "criteria": ("T1", "T2", "T3", "T4"),
        "target_coord": "approx_neighborhood",
        "compositional_coord": "chiral_pair",
        "compositional_generator": "K_3",
        "literal_parts": ("左", "右"),
    },
}

UNMAPPED_YET_GLYPHS: frozenset[str] = frozenset({"如"})
UNMAPPED_YET_FRAMES: dict[str, tuple[str, ...]] = {
    "假如": ("假", "如"),
    "如果": ("如", "果"),
    "如何": ("如", "何"),
}

CLASSICAL_REDUCTIONS_WALL3: dict[str, tuple[str, ...]] = {
    "否则": ("不", "然", "则"),
}

CLASSICAL_REDUCTION_LEAN_ANCHORS: dict[str, str] = {
    "否则": "StructuralBasis.MinimalGenerators.fouze_iff_not_then",
}

DANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    "当[↔]": {"glyph": "即", "substrate_group": "logic_combinators", "stratum": "S1"},
    "当[now]": {"glyph": "今", "substrate_group": "aspect_and_degree_operators", "stratum": "S1"},
    "当[O]": {"glyph": "应", "substrate_group": "normative_modals_fw2", "stratum": "S3"},
}

DANG_SPLIT_TAGS: dict[str, dict[str, Any]] = {
    "即": {
        "school": "iff",
        "replacement": "即",
        "category": "PARTICLE_COND",
        "fiber": "LogicCombinator",
        "erlangen": "G0_LOGIC",
        "stratum": "S1",
        "gloss": "当且仅当 (↔)",
    },
    "iff": {
        "school": "iff",
        "replacement": "即",
        "category": "PARTICLE_COND",
        "fiber": "LogicCombinator",
        "erlangen": "G0_LOGIC",
        "stratum": "S1",
        "gloss": "当且仅当 (↔)",
    },
    "今": {
        "school": "now",
        "replacement": "今",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G0_LOGIC",
        "stratum": "S1",
        "gloss": "当际 (t = now)",
    },
    "now": {
        "school": "now",
        "replacement": "今",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G0_LOGIC",
        "stratum": "S1",
        "gloss": "当际 (t = now)",
    },
    "应": {
        "school": "deontic",
        "replacement": "应",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": "S3",
        "gloss": "当为/应当 (FW2 deontic O)",
    },
    "deontic": {
        "school": "deontic",
        "replacement": "应",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": "S3",
        "gloss": "当为/应当 (FW2 deontic O)",
    },
}

CHANG_THREE_WAY_SPLIT: dict[str, dict[str, str]] = {
    "常[恒]": {"glyph": "恒", "substrate_group": "aspect_and_degree_operators", "stratum": "S1", "time_atom": "dao"},
    "常[频]": {"glyph": "频", "substrate_group": "finite_empirical_monitor", "stratum": "S2", "time_atom": "ji"},
    "常[纲]": {"glyph": "纲", "substrate_group": "normative_modals_fw2", "stratum": "S3", "time_atom": "wei"},
}

CHANG_SPLIT_TAGS: dict[str, dict[str, Any]] = {
    "恒": {
        "school": "heng",
        "replacement": "恒",
        "category": "PROPERTY",
        "fiber": "PropertyAdj",
        "erlangen": "G2_INV",
        "stratum": "S1",
        "time_atom": "dao",
        "gloss": "恒常/跨全步不变 (eternal invariant)",
    },
    "heng": {
        "school": "heng",
        "replacement": "恒",
        "category": "PROPERTY",
        "fiber": "PropertyAdj",
        "erlangen": "G2_INV",
        "stratum": "S1",
        "time_atom": "dao",
        "gloss": "恒常/跨全步不变 (eternal invariant)",
    },
    "频": {
        "school": "pin",
        "replacement": "频",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G1_PROJ",
        "stratum": "S2",
        "time_atom": "ji",
        "gloss": "有限窗频次经验规律 (S2 empirical frequency)",
    },
    "pin": {
        "school": "pin",
        "replacement": "频",
        "category": "ASPECT_TIME",
        "fiber": "TemporalAnchor",
        "erlangen": "G1_PROJ",
        "stratum": "S2",
        "time_atom": "ji",
        "gloss": "有限窗频次经验规律 (S2 empirical frequency)",
    },
    "纲": {
        "school": "gang",
        "replacement": "纲",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": "S3",
        "time_atom": "wei",
        "gloss": "伦理常纲 (FW2 S3 normative precept)",
    },
    "gang": {
        "school": "gang",
        "replacement": "纲",
        "category": "MODAL_DEONTIC",
        "fiber": "NormativeFW2",
        "erlangen": "G5_FW2",
        "stratum": "S3",
        "time_atom": "wei",
        "gloss": "伦理常纲 (FW2 S3 normative precept)",
    },
}

F5_TEMPORAL_LEXICON: dict[str, dict[str, str]] = {
    "永": {"time_atom": "dao", "stratum": "S1", "role": "eternal_invariant"},
    "恒": {"time_atom": "dao", "stratum": "S1", "role": "constant_invariant"},
    "常@恒": {"time_atom": "dao", "stratum": "S1", "role": "constant_invariant"},
    "始": {"time_atom": "dao", "stratum": "S1", "role": "initial_boundary_t0"},
    "终": {"time_atom": "dao", "stratum": "S1", "role": "terminal_boundary"},
    "尽": {"time_atom": "dao", "stratum": "S1", "role": "exhaustion_bound"},
    "已": {"time_atom": "ji", "stratum": "S2", "role": "closed_past"},
    "既": {"time_atom": "ji", "stratum": "S2", "role": "perfective_past"},
    "曾": {"time_atom": "ji", "stratum": "S2", "role": "experiential_past"},
    "常@频": {"time_atom": "ji", "stratum": "S2", "role": "empirical_frequency"},
    "先": {"time_atom": "ji", "stratum": "S1", "role": "prior_predecessor"},
    "早": {"time_atom": "ji", "stratum": "S1", "role": "early_phase"},
    "仍": {"time_atom": "ji", "stratum": "S2", "role": "persistence_from_past"},
    "今": {"time_atom": "jin", "stratum": "S1", "role": "present_pt_anchor"},
    "当@今": {"time_atom": "jin", "stratum": "S1", "role": "present_pt_anchor"},
    "乃": {"time_atom": "jin", "stratum": "S1", "role": "consequent_transition"},
    "遂": {"time_atom": "jin", "stratum": "S1", "role": "顺势遂行_sequential_now"},
    "渐": {"time_atom": "jin", "stratum": "S1", "role": "continuous_drift"},
    "顿": {"time_atom": "jin", "stratum": "S1", "role": "abrupt_phase_jump"},
    "愈": {"time_atom": "jin", "stratum": "S1", "role": "accelerating_gradient"},
    "将": {"time_atom": "wei", "stratum": "S1", "role": "future_projection"},
    "未": {"time_atom": "wei", "stratum": "S1", "role": "not_yet_open_future"},
    "暂": {"time_atom": "wei", "stratum": "S1", "role": "transient_window"},
    "后": {"time_atom": "wei", "stratum": "S1", "role": "posterior_successor"},
    "晚": {"time_atom": "wei", "stratum": "S1", "role": "late_phase"},
    "待": {"time_atom": "wei", "stratum": "S1", "role": "weak_until_open"},
    "再": {"time_atom": "wei", "stratum": "S1", "role": "recurrence_step"},
    "常@纲": {"time_atom": "wei", "stratum": "S3", "role": "normative_precept"},
}

DANG_SAFE_WORDS: tuple[str, ...] = (
    "当@即", "当@今", "当@应", "当下", "当前", "当时", "适当", "恰当", "相当", "应当", "当然", "当选", "当做", "当作", "当成", "担当",
)
CHANG_SAFE_WORDS: tuple[str, ...] = (
    "常@恒", "常@频", "常@纲", "正常", "异常", "非常", "日常", "通常", "寻常", "经常", "常常", "常见", "常用", "常驻", "常态",
)
TEMPORAL_CLAUSE_MARKERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("ji", ("过去", "曾经", "以前", "历史", "先前", "去年", "前年", "三年", "多年", "向来", "一向", "早已", "已经", "常@频", "经常", "常常", "陈读", "冻符", "已", "曾", "既")),
    ("jin", ("现在", "当下", "目前", "此刻", "当前", "正在", "如今", "眼前", "今天", "今日", "当@今", "马上", "序读", "活柄", "今")),
    ("wei", ("未来", "以后", "今后", "将来", "即将", "快要", "将会", "当@应", "常@纲", "应当", "应该", "必须", "愿", "将", "未", "暂")),
    ("dao", ("永远", "永恒", "始终", "永不", "一直", "总是", "必然", "必定", "常@恒", "永证", "恒", "永", "必")),
)
NORMATIVE_MARKERS: tuple[str, ...] = ("应当", "应该", "必须", "当@应", "常@纲", "愿", "勿", "应")
META_DENIAL_MARKERS: tuple[str, ...] = (
    "并非", "绝非", "不能说", "不意味着", "推不出", "无法推出", "不等于",
    "并不是", "并不代表", "并不能说明", "不能由", "不能从",
)

CANONICAL_TOKEN_DISAMBIGUATION_ROWS: tuple[tuple[str, str, str], ...] = (
    ("而", "core.and", "relation composition in relation grammar"),
    ("非", "core.not", "relational complement in relation grammar"),
    ("不及", "core.lt", "及 is not a separate reach token here"),
    ("同于", "core.eq", "同[R] and 界同[L] have separate typed signatures"),
    ("不逾", "core.le", "逾 alone is strict greater-than"),
    ("闭", "闭[R] selects core.closed", "bare 闭 selects the scoped concept glyph"),
    ("核", "核[F] selects core.gfp", "bare 核 selects the scoped concept glyph"),
    ("通", "通[summary, live] selects core.exact_summary", "拟确[live, summary] uses canonical role order"),
    ("策", "cmd:策 introduces a policy", "glyph:策 names a concept"),
    ("读", "cmd:读 introduces a reading", "glyph:读 names a concept"),
)
CULTURAL_COLLISION_SPELLINGS: tuple[str, ...] = ("自闭", "机心", "守信", "无常", "折足")


def detect_unsplit_homographs(clause: str) -> list[dict[str, Any]]:
    """Detect bare unsplit ``当`` / ``常`` homographs in a Chinese clause."""
    leaks: list[dict[str, Any]] = []
    masked_dang = clause
    for w in DANG_SAFE_WORDS:
        masked_dang = masked_dang.replace(w, "")
    if "当且仅当" in masked_dang:
        leaks.append({
            "code": "E-CGG-FW2-DANG-LEAK",
            "token": "当且仅当",
            "allowed_splits": ("当@即", "当@今", "当@应"),
        })
        masked_dang = masked_dang.replace("当且仅当", "")
    if "当" in masked_dang:
        leaks.append({
            "code": "E-CGG-FW2-DANG-LEAK",
            "token": "当",
            "allowed_splits": ("当@即", "当@今", "当@应"),
        })

    masked_chang = clause
    for w in CHANG_SAFE_WORDS:
        masked_chang = masked_chang.replace(w, "")
    if "常" in masked_chang:
        leaks.append({
            "code": "E-CGG-FW2-CHANG-LEAK",
            "token": "常",
            "allowed_splits": ("常@恒", "常@频", "常@纲"),
        })
    return leaks


def classify_surface_token_rule2(token: str, *, context_tag: str = "") -> dict[str, Any]:
    """Classify Rule 2 boundary tokens (idiom_drift, unmapped_yet, 当/常 split, 否则)."""
    if token in UNMAPPED_YET_GLYPHS:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet",
            "stratum": "S1",
            "preserved": True,
            "note": "依然未知 (Rule 2: zero hits != deadwood)",
        }
    if token in UNMAPPED_YET_FRAMES:
        return {
            "token": token,
            "rule2_tag": "unmapped_yet_frame",
            "parts": UNMAPPED_YET_FRAMES[token],
            "unmapped_part": "如",
            "stratum": "S1",
        }
    if token in IDIOM_DRIFT_LEXICON:
        entry = dict(IDIOM_DRIFT_LEXICON[token])
        if token == "左右" and context_tag == "chiral_pair":
            return {
                "token": token,
                "rule2_tag": "compositional",
                "algebra_ctor": "K_3",
                "target_coord": "chiral_pair",
                "stratum": "S1",
            }
        return {
            "token": token,
            "rule2_tag": entry["tag"],
            "criteria": entry["criteria"],
            "target_coord": entry["target_coord"],
            "stratum": "S1",
        }
    if token in CLASSICAL_REDUCTIONS_WALL3:
        return {
            "token": token,
            "rule2_tag": "closed_reduction",
            "expansion": CLASSICAL_REDUCTIONS_WALL3[token],
            "lean_anchor": CLASSICAL_REDUCTION_LEAN_ANCHORS[token],
            "stratum": "S1",
        }
    if token == "当":
        if context_tag in DANG_THREE_WAY_SPLIT:
            split = DANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "dang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(DANG_THREE_WAY_SPLIT.values()),
        }
    if token == "常":
        if context_tag in CHANG_THREE_WAY_SPLIT:
            split = CHANG_THREE_WAY_SPLIT[context_tag]
            return {
                "token": token,
                "rule2_tag": "chang_split_resolved",
                "resolved_glyph": split["glyph"],
                "substrate_group": split["substrate_group"],
                "stratum": split["stratum"],
                "time_atom": split["time_atom"],
            }
        return {
            "token": token,
            "rule2_tag": "homograph_requires_split",
            "error_code": "COMPILE_ERROR:HOMOGRAPH_AMBIGUITY",
            "allowed_splits": tuple(CHANG_THREE_WAY_SPLIT.values()),
        }
    return {"token": token, "rule2_tag": "compositional"}


# ---------------------------------------------------------------------------
# 5. Canonical School Alias Normalization
# ---------------------------------------------------------------------------


CANONICAL_SCHOOLS: frozenset[str] = frozenset({
    "neutral",
    "daoist",
    "mozi",
    "cgg",
    "legalist",
    "zuozhuan",
    "paleography",
})

SCHOOL_ALIASES: dict[str, str] = {
    "": "neutral",
    "neutral": "neutral",
    "中立": "neutral",
    "daodejing": "daoist",
    "daoist": "daoist",
    "道德经": "daoist",
    "道家": "daoist",
    "mozi": "mozi",
    "mohist": "mozi",
    "墨子": "mozi",
    "墨家": "mozi",
    "zhidao": "cgg",
    "shengsheng": "cgg",
    "cgg": "cgg",
    "直道": "cgg",
    "生生": "cgg",
    "legalist": "legalist",
    "法家": "legalist",
    "zuozhuan": "zuozhuan",
    "左传": "zuozhuan",
    "paleography": "paleography",
    "古文字": "paleography",
}


def normalize_school_name(school: str | None) -> str:
    """Normalize school names across VS Code ``package.json``, ``cli.py``, and ``lexicon.py``.

    Reconciles:
      - ``""`` / ``"neutral"`` -> ``"neutral"``
      - ``"daodejing"`` / ``"daoist"`` -> ``"daoist"``
      - ``"mozi"`` / ``"mohist"`` -> ``"mozi"``
      - ``"zhidao"`` / ``"shengsheng"`` / ``"cgg"`` -> ``"cgg"``
      - Preserves explicit sense/school tags (``"legalist"``, ``"zuozhuan"``,
        ``"paleography"``, etc.) cleanly.
    """
    if school is None:
        return "neutral"
    cleaned = school.strip().lower()
    if not cleaned:
        return "neutral"
    return SCHOOL_ALIASES.get(cleaned, cleaned)


# ---------------------------------------------------------------------------
# 6. Canonical Core Glyph Lexicon Tagged with UnfoldingMode & Positional Shifts
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CanonicalLexEntry:
    """Canonical lexical entry carrying epistemic stratum, UnfoldingMode, and shifts."""

    glyph: str
    category: str
    fiber: str
    erlangen: str
    stratum: str
    senses: tuple[dict[str, Any], ...]
    unfolding_mode: UnfoldingMode | None = None
    supported_shifts: tuple[PositionalShiftMode, ...] = (PositionalShiftMode.NONE,)


POLYSEMOUS_GLYPHS: frozenset[str] = frozenset({"止", "若", "者", "能", "循"})

GRADABLE_PUTATIVE_ADJS: frozenset[str] = frozenset({
    "老", "幼", "小", "大", "贤", "亲", "重", "轻", "高", "卑",
    "远", "近", "美", "丑", "善", "恶", "尊", "贵", "贱", "少",
    "多", "弱", "强", "实", "虚", "新", "旧", "明", "广", "窄",
})

CAUSATIVE_CHANGE_VERBS: frozenset[str] = frozenset({
    "断", "绝", "盲", "锁", "闭", "开", "动", "静", "弱", "强",
    "兴", "灭", "安", "乱", "止", "退", "生", "立", "坏", "成",
    "通", "枯", "失", "得", "存", "亡", "治",
})

ROLE_NOUNS: frozenset[str] = frozenset({
    "君", "臣", "父", "子", "人", "民", "名", "物", "体", "道",
})

PAIRED_POLES: tuple[tuple[str, str], ...] = (
    ("物", "己"),
    ("内", "外"),
    ("彼", "此"),
    ("上", "下"),
    ("先", "后"),
    ("名", "实"),
    ("表", "底"),
    ("言", "行"),
    ("生", "灭"),
    ("兴", "衰"),
    ("秦", "汉"),
    ("天", "地"),
    ("君", "臣"),
    ("父", "子"),
)


def _s(sense: str, gloss: str, **extra: Any) -> dict[str, Any]:
    out: dict[str, Any] = {"sense": sense, "gloss": gloss}
    out.update(extra)
    return out


def _infer_shifts(glyph: str, category: str) -> tuple[PositionalShiftMode, ...]:
    shifts: list[PositionalShiftMode] = [PositionalShiftMode.NONE]
    if glyph in ROLE_NOUNS or category in ("NOUN", "CARRIER"):
        shifts.append(PositionalShiftMode.MING_DONG)
    if glyph in GRADABLE_PUTATIVE_ADJS or category in ("VERB_PUTATIVE",):
        shifts.append(PositionalShiftMode.YI_DONG)
    if glyph in CAUSATIVE_CHANGE_VERBS or category in ("VERB_CAUS", "DO_INTERVENE"):
        shifts.append(PositionalShiftMode.SHI_DONG)
    return tuple(dict.fromkeys(shifts))


def _ce(
    glyph: str,
    category: str,
    fiber: str,
    erlangen: str,
    stratum: str,
    unfolding_mode: UnfoldingMode | None,
    *senses: dict[str, Any],
    shifts: tuple[PositionalShiftMode, ...] | None = None,
) -> CanonicalLexEntry:
    resolved_shifts = shifts if shifts is not None else _infer_shifts(glyph, category)
    return CanonicalLexEntry(
        glyph=glyph,
        category=category,
        fiber=fiber,
        erlangen=erlangen,
        stratum=stratum,
        senses=senses,
        unfolding_mode=unfolding_mode,
        supported_shifts=resolved_shifts,
    )


def specialize_positional_unfolding(
    entry: Any,
    mode: PositionalShiftMode,
) -> Any:
    """Specialize a lexical entry under a ``PositionalShiftMode`` without POS bolts."""
    if mode is PositionalShiftMode.NONE:
        return entry
    spec = POSITIONAL_SHIFT_SPECS[mode]
    if mode is PositionalShiftMode.MING_DONG:
        new_cat = "NOUN_UNFOLD"
        new_mode = entry.unfolding_mode or UnfoldingMode.COUPLING_BEARING
    elif mode is PositionalShiftMode.YI_DONG:
        new_cat = "VERB_PUTATIVE"
        new_mode = UnfoldingMode.PROJECTING_NAMING
    else:
        new_cat = "DO_INTERVENE"
        new_mode = entry.unfolding_mode or UnfoldingMode.TURNING_REVERSING
    senses = tuple(
        {**s, "positional_shift": spec.zh_name, "coupling_effect": spec.coupling_effect}
        for s in entry.senses
    )
    return replace(
        entry,
        category=new_cat,
        unfolding_mode=new_mode,
        senses=senses,
    )


_U = UnfoldingMode

CANONICAL_LEX_ENTRIES: tuple[CanonicalLexEntry, ...] = (
    # --- 1. Structural & Classical Grammar Particles ---
    _ce("之", "PARTICLE_GEN", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("genitive", "领属/关系修饰 (A of B)"),
        _s("object_pronoun", "宾格代词 (him/her/it)")),
    _ce("以", "PARTICLE_MEANS", "GrammarParticle", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("means", "工具/凭据/途径 (by means of)"),
        _s("reason", "原因/依据 (because of)")),
    _ce("于", "PARTICLE_LOC", "GrammarParticle", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("domain", "域/处所/比较基准 (in/at/within/than)")),
    _ce("自", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT,
        _s("reflexive", "反身施受合一 (self)"),
        _s("source", "起点/来源 (from)")),
    _ce("从", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("source", "来源/依从 (from/follow)")),
    _ce("由", "PARTICLE_SRC", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("origin", "由来/经由 (from/via)")),
    _ce("至", "PARTICLE_DST", "GrammarParticle", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("destination", "终点/到达 (to/reach)")),
    _ce("而", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("seq_conj", "顺承/转折连接 (and/yet)")),
    _ce("且", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("conj", "并列合取 (and/moreover)")),
    _ce("与", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("with_and", "并立/协同 (and/with)")),
    _ce("及", "PARTICLE_CONJ", "LogicCombinator", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("reach_and", "及于/并及 (reach/and)")),
    _ce("以及", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("extend_and", "推及/以及 (and extending to)")),
    _ce("或", "PARTICLE_DISJ", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("disj", "析取 (or)")),
    _ce("则", "PARTICLE_COND", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("then", "条件推出 (then / →)")),
    _ce("即", "PARTICLE_COND", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("iff_then", "当即蕴涵/充要 (then / ↔)")),
    _ce("当且仅当", "PARTICLE_IFF", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("iff", "双向充要等价 (↔)")),
    _ce("凡", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("forall", "全称量化 (for all)")),
    _ce("皆", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("all", "全称总括 (all)")),
    _ce("每", "QUANT_ALL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("each", "逐一全称 (every/each)")),
    _ce("所", "PARTICLE_NOM", "GrammarParticle", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("cod_proj", "受事/客体名词化 (what is V-ed)")),
    _ce("可", "MODAL_POSS", "ModalOp", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH,
        _s("possible_expressible", "可及/可言/可能 (◇ / expressible)")),
    _ce("必", "MODAL_NEC", "ModalOp", "G1_PROJ", "S1", _U.FEEDBACK_FIXPOINT,
        _s("necessary", "必然/必致 (□ / must-follow)")),
    _ce("无", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("no_exists", "不存在/匮缺 (¬∃)")),
    _ce("非", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.TURNING_REVERSING,
        _s("not_eq", "判断/命题否定 (is not / ¬)")),
    _ce("不", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.TURNING_REVERSING,
        _s("not", "谓词否定 (not / ¬)")),
    _ce("未", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.OPENING_PASSTHROUGH,
        _s("not_yet", "尚未 (not yet)")),
    _ce("莫", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("none", "无有/莫能 (none)")),
    _ce("靡", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("no_exists", "无/靡不 (¬∃)")),
    _ce("罔", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("no_exists", "无 (¬∃)")),
    _ce("蔑", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("no_exists", "无 (¬∃)")),
    _ce("匪", "NEG", "LogicCombinator", "G0_LOGIC", "S1", _U.TURNING_REVERSING,
        _s("not_eq", "非 (¬)")),
    _ce("厥", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("poss_pronoun", "其 (its/their)")),
    _ce("攸", "PARTICLE_NOM", "GrammarParticle", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("cod_proj", "所 (what is V-ed)")),
    _ce("叵", "MODAL_NEG", "ModalOp", "G1_PROJ", "S1", _U.HALTING_CLOSING,
        _s("impossible", "不可 (¬◇)")),
    _ce("也", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", "S1", _U.PROJECTING_NAMING,
        _s("equational_end", "判断煞尾 (is/definition marker)")),
    _ce("矣", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("perfective_end", "已然/断定煞尾 (already/certainly)")),
    _ce("焉", "PARTICLE_END", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("loc_pronoun_end", "于是/于此 (therein/end)")),
    _ce("仅", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", "S1", _U.HALTING_CLOSING,
        _s("only", "唯限/局限于 (only/restricted to)")),
    _ce("唯", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", "S1", _U.HALTING_CLOSING,
        _s("only", "唯独 (only)")),
    _ce("独", "ADV_RESTRICT", "LogicCombinator", "G1_PROJ", "S1", _U.SPLITTING_MERGING,
        _s("alone", "单独/独立 (alone/independent)")),
    _ce("强", "ADV_DEGREE", "PropertyAdj", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING,
        _s("force_degree", "强力/强制/高强度 (forceful/strong)")),
    _ce("使", "VERB_CAUS", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING,
        _s("causative", "使动导致 (cause X to V)")),
    _ce("令", "VERB_CAUS", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING,
        _s("causative", "令/使 (cause)")),
    _ce("愈", "ADV_DEGREE", "LogicCombinator", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING,
        _s("escalate", "愈发/递进 (the more ... the more ...)")),
    _ce("越", "ADV_DEGREE", "LogicCombinator", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING,
        _s("escalate", "越发 (the more ...)")),
    _ce("诚", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.PROJECTING_NAMING,
        _s("truly", "诚然/确属 (truly/indeed)")),
    _ce("乃", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("then_copula", "乃/于是 (then/is)")),
    _ce("既", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.HALTING_CLOSING,
        _s("since_already", "既然/已经 (since/already)")),
    _ce("故", "PARTICLE_ASSESS", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("therefore", "因此/推论 (therefore)")),
    _ce("因", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("because", "因由 (because/follow)")),
    _ce("虽", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("although", "虽然 (although)")),
    _ce("然", "PARTICLE_ASSESS", "GrammarParticle", "G0_LOGIC", "S1", _U.TURNING_REVERSING,
        _s("however", "然而/如此 (yet/so)")),
    _ce("亦", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("also", "亦/也 (also)")),
    _ce("互", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("mutual", "相互 (mutually)")),
    _ce("相", "PARTICLE_CONJ", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("mutual", "互相 (reciprocally)")),
    _ce("为", "VERB_COPULA", "EmbodiedVerb", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("copula_act", "为/作/成为 (be/act-as/deem)")),
    _ce("不如", "PARTICLE_COMP", "LogicCombinator", "G2_INV", "S1", _U.PROJECTING_NAMING,
        _s("less_than", "不及/不如 (is surpassed by)")),
    _ce("非常", "PRED_COMP", "LogicCombinator", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT,
        _s("not_eternal", "非常住/非恒常 (not invariant across all steps)")),
    _ce("以为", "VERB_PUTATIVE", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING,
        _s("putative", "认为/视作 (regard as)")),
    _ce("推", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING,
        _s("push", "施力推移 (push along direction)"),
        _s("entails", "推出/蕴涵推演 (entails / derives)", school="entails", category="VERB_SMUGGLE", erlangen="G5_FW2")),

    # --- 2. Multi-School Polysemous Entries ---
    _ce("止", "VERB_ACTION", "PolysemousRoot", "G2_INV", "S1", _U.HALTING_CLOSING,
        _s("duration", "历久不移 (durational persistence)",
           school="mozi", sense_tag="止@Mozi", category="VERB_ACTION", erlangen="G2_INV",
           hint_glyphs=("久", "墨", "不移", "体", "常")),
        _s("disarm", "止戈息争 (cease/disarm conflict)",
           school="zuozhuan", sense_tag="止@ZuoZhuan", category="DO_INTERVENE", erlangen="G3_DYN",
           hint_glyphs=("戈", "武", "兵", "左传", "战")),
        _s("foot", "足趾本字 (marching foot)",
           school="paleography", sense_tag="止@Paleo", category="CARRIER", erlangen="G0_LOGIC",
           hint_glyphs=("趾", "足"))),
    _ce("若", "PARTICLE_COND", "PolysemousRoot", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("conditional", "条件蕴涵 若…则… (if ... then ...)",
           school="cond", sense_tag="若@Cond", category="PARTICLE_COND", erlangen="G0_LOGIC",
           hint_glyphs=("则", "即", "必", "推")),
        _s("simile", "譬喻类比 (like / resembles)",
           school="simile", sense_tag="若@Simile", category="PARTICLE_SIMILE", erlangen="G4_PERSP",
           hint_glyphs=("蛙", "鹑", "似", "犹"))),
    _ce("者", "PARTICLE_TOPIC", "PolysemousRoot", "G0_LOGIC", "S1", _U.PROJECTING_NAMING,
        _s("equational", "话题判断标记 X者Y也 (topic marker)",
           school="equational", sense_tag="者@Equational", category="PARTICLE_TOPIC", erlangen="G0_LOGIC",
           hint_glyphs=("也", "矣", "非")),
        _s("agent", "施事者名词化 V者 (agent/bearer nominalizer)",
           school="agent", sense_tag="者@Agent", category="PARTICLE_AGENT", erlangen="G1_PROJ",
           hint_glyphs=("守", "能", "行", "知", "学", "凡"))),
    _ce("能", "MODAL_CAP", "PolysemousRoot", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH,
        _s("capacity", "主体能为力 vs 不为 (agentive capacity)",
           school="capacity", sense_tag="能@Agent", category="MODAL_CAP", erlangen="G1_PROJ",
           hint_glyphs=("不为", "孟子", "守", "行", "为")),
        _s("domain", "关系定义域投影 Dom(R) (domain projection)",
           school="domain", sense_tag="能@Rel", category="PARTICLE_DOM", erlangen="G1_PROJ",
           hint_glyphs=("久", "及", "道", "通", "域"))),
    _ce("循", "VERB_ACTION", "PolysemousRoot", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT,
        _s("loop_invariance", "循环流不变 (loop invariance)",
           school="cgg", sense_tag="循@CGG", category="VERB_ACTION", erlangen="G2_INV",
           hint_glyphs=("环", "流", "常", "久")),
        _s("office_audit", "循名责实 (office audit match)",
           school="legalist", sense_tag="循@Legalist", category="OBSERVE", erlangen="G2_INV",
           hint_glyphs=("名", "实", "法", "责"))),

    # --- 3. Firewall 2 Dual-Guard & Normative Isolation ---
    _ce("当", "FW2_DUAL_GUARD", "FW2_DualGuard", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("iff", "当且仅当 (↔)", school="iff", replacement="即", stratum="S1"),
        _s("now", "当际 (t = now)", school="now", replacement="今", stratum="S1"),
        _s("deontic", "当为/应当 (FW2 deontic O)", school="deontic", replacement="应", stratum="S3")),
    _ce("应", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("ought", "规范义务应当 (FW2 deontic O)")),
    _ce("宜", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("fitting", "规范合宜 (FW2 deontic)")),
    _ce("勿", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", "S3", _U.HALTING_CLOSING,
        _s("forbid", "规范禁止 (FW2 deontic F)")),
    _ce("欲", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("desire", "规范欲求 (FW2 volition)")),
    _ce("敢", "MODAL_DEONTIC", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("dare", "规范敢行 (FW2 volition)")),
    _ce("义", "VALUATION", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("normative_ought", "规范立义参量 (evaluative orientation / ought)")),
    _ce("愿", "ORIENTATION", "NormativeFW2", "G5_FW2", "S3", _U.PROJECTING_NAMING,
        _s("normative_offer", "规范愿向 (normative offer)")),

    # --- 4. Rule 2 `unmapped_yet` ---
    _ce("如", "UNMAPPED_YET", "UnmappedYet", "UNMAPPED", "S1", None,
        _s("unmapped_yet", "依然未知 (Rule 2: zero-hit item preserved, never deadwood)", status="依然未知"),
        shifts=(PositionalShiftMode.NONE,)),

    # --- 5. Classical & Modern Carriers / Nouns / Domains / Properties / Verbs ---
    _ce("道", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.OPENING_PASSTHROUGH,
        _s("way_unfolding", "大化流行之关系展开 (the Way / unfolding)"),
        _s("speak_express", "言说/名状 (articulate/express in finite tokens)")),
    _ce("名", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("name_token", "名言/符号称谓 (name/label)"),
        _s("name_act", "命名/指称 (to name)")),
    _ce("物", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("external_thing", "外物/客体对象 (thing/object)")),
    _ce("体", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("carrier_body", "载体/系统本体 (carrier/system body)")),
    _ce("兼", "DOMAIN", "DomainCarrier", "G0_LOGIC", "S1", _U.SPLITTING_MERGING,
        _s("whole_aggregate", "兼体/整体合集 (totality/aggregate)")),
    _ce("戈", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING,
        _s("conflict_arms", "干戈/冲突消耗 (conflict/arms)")),
    _ce("久", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT,
        _s("duration", "历久不变 (duration/persistence)")),
    _ce("表", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("surface", "表面读数/外显界面 (surface projection)", scope="surface")),
    _ce("底", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.PROJECTING_NAMING,
        _s("deep_reserve", "底层真实状态/储底 (deep/foundation)", scope="deep")),
    _ce("源", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH,
        _s("source_inflow", "外源/生发源头 (source/inflow)")),
    _ce("外源", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH,
        _s("external_source", "外部供给源 (external inflow)", scope="external")),
    _ce("果", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING,
        _s("consequence", "结果/果效 (effect/outcome)")),
    _ce("退路", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.OPENING_PASSTHROUGH,
        _s("retreat_path", "可撤出退路/余地 (revocable retreat path)")),
    _ce("旧绩", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("past_score", "既往旧绩摘要 (stale past metrics)", scope="self")),
    _ce("外察", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING,
        _s("external_probe", "外部独立察验 (external witness/observation)", scope="external")),
    _ce("自盲", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.PROJECTING_NAMING,
        _s("self_blindness", "自盲吸锁 (self-sealing blindness)", scope="self")),
    _ce("君", "NOUN", "DomainCarrier", "G4_PERSP", "S1", _U.COUPLING_BEARING, _s("ruler", "君位角色 (ruler)")),
    _ce("臣", "NOUN", "DomainCarrier", "G4_PERSP", "S1", _U.COUPLING_BEARING, _s("minister", "臣位角色 (minister)")),
    _ce("父", "NOUN", "DomainCarrier", "G4_PERSP", "S1", _U.COUPLING_BEARING, _s("father", "父位角色 (father)")),
    _ce("子", "NOUN", "DomainCarrier", "G4_PERSP", "S1", _U.COUPLING_BEARING, _s("child", "子位角色 (child/son)")),
    _ce("老", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("elder", "年老/尊老 (elder/aged)")),
    _ce("幼", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("young", "年幼/慈幼 (young)")),
    _ce("人", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("human", "他人/人类 (person/human)")),
    _ce("民", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("people", "民众/群体 (people)")),
    _ce("心", "CARRIER", "DomainCarrier", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("mind", "心识/主体内省 (mind/heart)")),
    _ce("己", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("self", "己身 (oneself)", scope="self")),
    _ce("我", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("ego", "我 (I/me)", scope="self")),
    _ce("吾", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("my_i", "吾/我之 (I/my)", scope="self")),
    _ce("他", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("other", "他人/他者 (other)")),
    _ce("此", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("this", "此 (this)")),
    _ce("彼", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("that", "彼 (that)")),
    _ce("其", "PRONOUN", "DeixisPronoun", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("its", "其 (its/his/their)")),
    _ce("律", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("law_dynamics", "动力学规律 (dynamical law)")),
    _ce("理", "CARRIER", "RegisterTag", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("formal_theory", "形式理域 (formal invariant)")),
    _ce("用", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING,
        _s("use_channel", "施用/运用 (use / apply)"),
        _s("empirical_contact", "经验接触/施用 (empirical contact / use)", school="register", category="CARRIER", erlangen="G1_PROJ", stratum="S2")),
    _ce("向", "CARRIER", "RegisterTag", "G5_FW2", "S3", _U.PROJECTING_NAMING, _s("orientation", "生生立向 (normative orientation)")),
    _ce("公", "CARRIER", "RegisterTag", "G0_LOGIC", "S1", _U.PROJECTING_NAMING, _s("commons", "无主公域 (arbiter-free common ground)")),
    _ce("实", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("real_state", "实存状态 (actual/real)")),
    _ce("虚", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("open_empty", "虚空/开放余地 (open/unclosed)")),
    _ce("小", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("small", "小/局部 (small/narrow)")),
    _ce("大", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("large", "大/广博 (large/great)")),
    _ce("全", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("whole", "全/全局 (whole/all)")),
    _ce("据", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("evidence", "依据/凭据 (evidence/basis)")),
    _ce("病", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("pathology", "病态/失调 (pathology/failure)")),
    _ce("尚", "ADV_DEGREE", "PropertyAdj", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("still_yet", "尚且 (still/yet)")),
    _ce("历", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("undergo", "历经/跨步 (undergo across steps)")),
    _ce("时", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("time_horizon", "时程/视界 (time/horizon)")),
    _ce("弱", "PROPERTY", "PropertyAdj", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("weak", "虚弱/衰弱 (weak/weaken)")),
    _ce("动", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("move_change", "变动/演化步 (move/change)")),
    _ce("静", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.HALTING_CLOSING, _s("still", "静止不动 (still/invariant)")),
    _ce("天下", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("world", "天下全域 (the whole world)")),
    _ce("验", "OBSERVE", "ObserverAction", "G1_PROJ", "S2", _U.PROJECTING_NAMING, _s("monitor", "有限实证检验 (Rule 2 finite monitor)")),
    _ce("生", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH,
        _s("arise_generate", "生发/产生 (arise/generate)"),
        _s("shengsheng", "向〔生〕生生 (open future for life)", school="shengsheng", stratum="S3")),

    # --- 6. Core Embodied Verbs, Observers, Interventions, Properties ---
    _ce("观", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("observe_flow", "随流静观 (observe)")),
    _ce("照", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("mirror_observe", "如镜映照 (mirror/reflect)")),
    _ce("识", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("discern", "辨识分类 (discern)")),
    _ce("拿", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("acquire_handle", "取用边界柄 (acquire handle)")),
    _ce("取", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("take_interface", "择取接口柄 (take interface)")),
    _ce("持", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING, _s("hold_pivot", "稳持边界之枢 (hold revocably)")),
    _ce("放", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("release_handle", "松释所持柄把 (release)")),
    _ce("舍", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("relinquish", "主动舍去 (relinquish)")),
    _ce("交", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING, _s("handoff", "可撤回移交 (revocable handoff)")),
    _ce("留", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("keep_margin", "留有退路与裕度 (keep margin)")),
    _ce("撤", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("withdraw_revoke", "可逆回撤 (revoke/withdraw)")),
    _ce("抓", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("grasp_collapse", "强攥缩减自由度 (grasp/collapse)", effect_kind="lock")),
    _ce("束", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("bind_constrict", "捆束令路径坍缩 (constrict)", effect_kind="lock")),
    _ce("控", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("control", "单向操控 (control)", effect_kind="lock")),
    _ce("耗", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("consume_draw", "消耗存量 (draw/consume)")),
    _ce("竭", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("exhaust", "涸竭耗尽 (exhaust)")),
    _ce("扶", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("support_pool", "合流扶持 (support/pool)")),
    _ce("移", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.TURNING_REVERSING, _s("transfer", "跨层迁移 (transfer)")),
    _ce("盈", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("overshoot_fill", "过盈饱和 (overshoot/fill)")),
    _ce("已", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.HALTING_CLOSING, _s("cease_on_guard", "知止而止 (stop at guard)")),
    _ce("分", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("partition", "切分/分解 (partition/split)")),
    _ce("合", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("compose", "交会/组合 (compose/merge)")),
    _ce("入", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", "S1", _U.OPENING_PASSTHROUGH, _s("enter", "落入/进入 (enter)")),
    _ce("出", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", "S1", _U.OPENING_PASSTHROUGH, _s("exit", "越出/离开 (exit)")),
    _ce("守", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("guard_keep", "持守/保闭 (guard/preserve)")),
    _ce("保", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("preserve", "保持不失 (preserve)")),
    _ce("闭", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("close_seal", "封闭/闭锁 (close/seal)", effect_kind="lock")),
    _ce("开", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("open", "开放/开启 (open)", effect_kind="open_interface")),
    _ce("断", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("sever", "切断/断绝 (sever)", effect_kind="sever_inflow")),
    _ce("绝", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("cut_off", "绝断/阻绝 (cut off)", effect_kind="sever_inflow")),
    _ce("盲", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("blind", "致盲/遮蔽 (blind)", effect_kind="blind_external")),
    _ce("锁", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("lock", "吸锁/锁死 (lock)", effect_kind="lock")),
    _ce("校", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("calibrate", "校验/校对 (calibrate/check)")),
    _ce("察", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("probe_observe", "察验/探察 (probe/observe)")),
    _ce("读", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("readout", "读取坐标 (readout)")),
    _ce("重读", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("reread", "新鲜重读 (fresh post-commit reread)")),
    _ce("选", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SPLITTING_MERGING, _s("select", "择取/选择 (select)")),
    _ce("指", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("point_refer", "指涉/指向 (point/refer)")),
    _ce("概", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("generalize", "概括/以偏概全 (generalize)")),
    _ce("代", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("substitute", "替代/代换 (substitute)")),
    _ce("喜", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("rejoice", "喜悦/因物而喜 (rejoice)")),
    _ce("悲", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("grieve", "悲伤/因己而悲 (grieve)")),
    _ce("知", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("know", "知晓/辨知 (know/discern)")),
    _ce("行", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("act_run", "践行/运行 (act/execute)")),
    _ce("言", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("speak", "言说/表达 (speak/articulate)")),
    _ce("思", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("think", "思索 (think)")),
    _ce("学", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("learn", "学习/共学 (learn)")),
    _ce("立", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING, _s("establish", "确立/建构 (establish)")),
    _ce("成", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.FEEDBACK_FIXPOINT, _s("form", "生成/成就 (become/form)")),
    _ce("坏", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("decay", "崩坏/失稳 (decay/break)")),
    _ce("化", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("transform", "跨载体转化 (transform)")),
    _ce("反", "VERB_ACTION", "EmbodiedVerb", "G0_LOGIC", "S1", _U.TURNING_REVERSING, _s("invert_counter", "反演/负反馈/反例 (invert/counter)")),
    _ce("续", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("continue", "延续/接续 (continue)")),
    _ce("返", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.TURNING_REVERSING, _s("return", "返回/可逆折返 (return)")),
    _ce("展", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH, _s("unfold", "展开 (unfold)")),
    _ce("退", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.TURNING_REVERSING, _s("retreat", "撤退/保留退路 (retreat/withdraw)")),
    _ce("进", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("advance", "推进/前进 (advance)")),
    _ce("护", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("guard", "护持/防偏 (guard)")),
    _ce("防", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("prevent", "防范 (prevent)")),
    _ce("探", "OBSERVE", "ObserverAction", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("probe", "探查/探测 (probe)")),
    _ce("转", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("switch_turn", "转向/切换 (switch/turn)")),
    _ce("通", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("pass_through", "贯通/通达 (pass through)")),
    _ce("贯", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("thread_through", "贯通/因果穿透 (causal pass-through)")),
    _ce("兴", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("flourish", "兴起 (flourish)")),
    _ce("衰", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("decline", "衰落 (decline)")),
    _ce("盛", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("abundant", "丰盛 (abundant)")),
    _ce("灭", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("extinguish", "灭绝 (extinguish)")),
    _ce("息", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.HALTING_CLOSING, _s("rest_cease", "止息/休复 (cease/recover)")),
    _ce("枯", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("deplete", "枯竭 (deplete)")),
    _ce("失", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("lose", "失去/损失 (lose)")),
    _ce("得", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("obtain", "获得 (obtain)")),
    _ce("有", "VERB_ACTION", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("exists_have", "存在/拥有 (exists/have)")),
    _ce("是", "VERB_COPULA", "LogicCombinator", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("is", "系词是 (is)")),
    _ce("在", "VERB_LOC", "GrammarParticle", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("located_at", "在于 (located at)")),
    _ce("同", "PRED", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("same", "同一/对易一致 (same/commute)")),
    _ce("异", "PRED", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("distinct", "相异/可分 (distinct)")),
    _ce("等", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT,
        _s("wait", "等待/待机 (wait/await)"),
        _s("equal", "相等 (equal)", school="logic", category="PRED", erlangen="G0_LOGIC")),
    _ce("拉", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("pull", "牵拉位移 (pull along direction)")),
    _ce("切", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SPLITTING_MERGING, _s("cut_split", "切分整体 (cut/split)")),
    _ce("拼", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SPLITTING_MERGING, _s("assemble_merge", "拼接合拢 (assemble/merge)")),
    _ce("借", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING, _s("borrow", "借取并立约偿还 (borrow)")),
    _ce("还", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.TURNING_REVERSING, _s("return_repay", "归还清偿 (return/repay)")),
    _ce("给", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING, _s("give", "给予移交 (give/transfer)")),
    _ce("夺", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("seize_deprive", "强夺并阻返还 (seize/deprive)", effect_kind="lock")),
    _ce("说", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("say_state", "陈述言说 (say/state)")),
    _ce("问", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("ask_inquire", "询问探求 (ask/inquire)")),
    _ce("答", "VERB_ACTION", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("answer_reply", "应答回应 (answer/reply)")),
    _ce("藏", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("hide_conceal", "藏匿遮蔽 (hide/conceal)")),
    _ce("隐", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("conceal_withhold", "隐匿/有所隐 (conceal/withhold)")),
    _ce("骗", "DO_INTERVENE", "InterventionAction", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("deceive", "欺骗误导 (deceive/mislead)", effect_kind="blind_external")),
    _ce("停", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.HALTING_CLOSING, _s("stop_halt", "停止运动 (stop/halt)")),
    _ce("溢", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("overflow", "盈满外溢 (overflow)")),
    _ce("毁", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("destroy", "毁坏移除 (destroy)", effect_kind="sever_inflow")),
    _ce("破", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("break_breach", "破损突破 (break/breach)", effect_kind="sever_inflow")),
    _ce("存", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("persist", "存续 (persist)")),
    _ce("亡", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("perish", "消亡 (perish)")),
    _ce("流", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("flow", "因果流/流动 (flow)")),
    _ce("核", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("kernel", "不变核 (kernel)")),
    _ce("界", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("boundary", "接口划分境 (boundary/partition)")),
    _ce("态", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("state", "系统状态 (state)")),
    _ce("步", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("step", "演化步 (step)")),
    _ce("层", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("layer", "层级/尺度 (layer/scale)")),
    _ce("际", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("transition_edge", "耦合关系步 (transition relation)")),
    _ce("量", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("amount", "量度 (amount)")),
    _ce("序", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("order", "序结构 (order)")),
    _ce("储", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("reserve", "储量/安全垫 (reserve/storage)")),
    _ce("补", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("supply", "外源补给 (supply)")),
    _ce("限", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.HALTING_CLOSING, _s("horizon", "有界视界/上限 (horizon/limit)")),
    _ce("正", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("positive", "正锥/非负 (positive)")),
    _ce("距", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("distance", "分辨距 (distance)")),
    _ce("率", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("rate", "概率/比率 (rate/probability)")),
    _ce("熵", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("entropy", "相对熵 (relative entropy)")),
    _ce("害", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("harm", "单向不可逆损害 (irreversible harm)")),
    _ce("常", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("eternal_invariant", "恒常/跨全步不变 (eternal/invariant)")),
    _ce("新", "PROPERTY", "PropertyAdj", "G3_DYN", "S1", _U.OPENING_PASSTHROUGH, _s("fresh_new", "新近/新鲜 (fresh/new)")),
    _ce("旧", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.FEEDBACK_FIXPOINT, _s("stale_old", "既往/陈旧 (stale/old)")),
    _ce("绩", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("score_record", "绩效摘要 (score/metric)")),
    _ce("内", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("internal", "内部/界内 (internal)", scope="self")),
    _ce("外", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH, _s("external", "外部/界外 (external)", scope="external")),
    _ce("上", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("upper", "上界/上方 (upper)")),
    _ce("下", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("lower", "下界/下方 (lower)")),
    _ce("多", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("many", "多/高量 (many)")),
    _ce("少", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("few", "少/低量 (few)")),
    _ce("长", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("long", "长久 (long)")),
    _ce("短", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("short", "短暂 (short)")),
    _ce("今", "CARRIER", "TemporalAnchor", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("now", "当际/此刻 (now)")),
    _ce("昔", "CARRIER", "TemporalAnchor", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("past", "昔日 (past)")),
    _ce("先", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("prior", "先序 (prior)")),
    _ce("后", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("later", "后续 (later)")),
    _ce("本", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("root_basis", "根本/不变量本位 (basis/invariant)")),
    _ce("末", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("derivative_end", "枝末 (secondary/surface)")),
    _ce("真", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("true_actual", "真实 (true/actual)")),
    _ce("假", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.PROJECTING_NAMING, _s("suppose_false", "假如/虚假 (suppose/false)")),
    _ce("伪", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.PROJECTING_NAMING, _s("falsehood", "伪妄 (falsehood)")),
    _ce("善", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("good_adept", "善/良 (good/adept)")),
    _ce("恶", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("bad_averse", "恶/劣 (bad/averse)")),
    _ce("贤", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("worthy", "贤能 (worthy)")),
    _ce("亲", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.COUPLING_BEARING, _s("close_kin", "亲近 (close/kin)")),
    _ce("重", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("heavy_weight", "厚重/看重 (heavy/value)")),
    _ce("轻", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("light_slight", "轻薄/轻视 (light/slight)")),
    _ce("高", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("high", "高 (high)")),
    _ce("卑", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("low", "卑下 (low)")),
    _ce("远", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("far", "远 (far)")),
    _ce("近", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.COUPLING_BEARING, _s("near", "近 (near)")),
    _ce("美", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("beauty", "美 (fair/admirable)")),
    _ce("丑", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("ugly", "丑 (ill/ugly)")),
    _ce("尊", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("honor", "尊崇 (honor)")),
    _ce("贵", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("precious", "贵重 (precious)")),
    _ce("贱", "PROPERTY", "PropertyAdj", "G4_PERSP", "S1", _U.PROJECTING_NAMING, _s("lowly", "轻贱 (lowly)")),
    _ce("蛙", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("frog", "井蛙 (frog)")),
    _ce("鹑", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("quail", "鹌鹑 (quail)")),
    _ce("趾", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("foot_toe", "足趾 (foot)")),
    _ce("武", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.HALTING_CLOSING, _s("martial_virtue", "止戈之武 (true martial restraint)")),
    _ce("天", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("heaven_nature", "天道/自然全域 (nature/sky)")),
    _ce("地", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("earth_ground", "大地/基底 (ground)")),
    _ce("水", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.OPENING_PASSTHROUGH, _s("water", "水 (water)")),
    _ce("火", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.TURNING_REVERSING, _s("fire", "火 (fire)")),
    _ce("山", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.FEEDBACK_FIXPOINT, _s("mountain", "山 (mountain)")),
    _ce("门", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH, _s("gate", "门限/接口关口 (gate)")),
    _ce("路", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("path", "路径 (path)")),
    _ce("环", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("cycle", "闭环/循环 (cycle/loop)")),
    _ce("余", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("headroom", "余量 (headroom/margin)")),
    _ce("裕", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("slack", "裕度 (slack/reserve)")),
    _ce("稳", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("stable", "稳健 (stable)")),
    _ce("危", "PROPERTY", "PropertyAdj", "G3_DYN", "S1", _U.HALTING_CLOSING, _s("peril", "危殆 (perilous)")),
    _ce("安", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("safe", "安稳 (safe)")),
    _ce("治", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("order_govern", "治序 (bring to order)")),
    _ce("乱", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("disorder", "失序/混乱 (disorder)")),
    _ce("明", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("clear", "明晰/可见 (clear/discerning)")),
    _ce("暗", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("opaque", "昏暗/不可分 (dark/opaque)")),
    _ce("广", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.OPENING_PASSTHROUGH, _s("broad", "宽广 (broad)")),
    _ce("窄", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.HALTING_CLOSING, _s("narrow", "狭窄 (narrow)")),
    _ce("缓", "ADV_DEGREE", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("gradual", "缓慢 (gradual)")),
    _ce("渐", "ADV_DEGREE", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("incrementally", "渐进 (incrementally)")),
    _ce("永", "ADV_DEGREE", "PropertyAdj", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("perpetual", "永续 (perpetual)")),
    _ce("复", "ADV_DEGREE", "LogicCombinator", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("again_restore", "复又/再次 (again/restore)")),
    _ce("仍", "ADV_DEGREE", "LogicCombinator", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("still_persist", "仍然/依旧 (still)")),
    _ce("一", "NUMERAL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("one", "一 (one)")),
    _ce("二", "NUMERAL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("two", "二 (two)")),
    _ce("两", "NUMERAL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("both", "两 (both/two)")),
    _ce("三", "NUMERAL", "LogicCombinator", "G0_LOGIC", "S1", _U.SPLITTING_MERGING, _s("three", "三 (three)")),
    _ce("白", "PROPERTY", "PropertyAdj", "G0_LOGIC", "S1", _U.PROJECTING_NAMING, _s("white", "白 (white)")),
    _ce("马", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("horse", "马 (horse)")),
    _ce("秦", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("qin", "秦 (Qin)")),
    _ce("汉", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("han", "汉 (Han)")),
    _ce("关", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.HALTING_CLOSING, _s("pass_gate", "关隘 (border gate)")),
    _ce("独立", "PRED", "LogicCombinator", "G2_INV", "S1", _U.SPLITTING_MERGING, _s("independent", "独立正交 (independent)")),
    _ce("盲区", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("blind_spot", "对角盲区 (blind spot)", scope="self")),
    _ce("余量", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.OPENING_PASSTHROUGH, _s("headroom", "转向余量 (headroom)")),
    _ce("内储", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("internal_reserve", "内部储量 (internal reserve)", scope="self")),
    _ce("外补", "CARRIER", "DomainCarrier", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("external_supply", "外部补给 (external supply)", scope="external")),
    _ce("闭环", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.HALTING_CLOSING, _s("closed_loop", "自锁闭环 (closed loop)")),
    _ce("系统", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("system", "系统 (system)")),
    _ce("接口", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("interface", "观测接口 (interface)")),
    _ce("边界", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("boundary", "边界 (boundary)")),
    _ce("规则", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.FEEDBACK_FIXPOINT, _s("rule", "动力学规则 (rule)")),
    _ce("信号", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("signal", "信号 (signal)")),
    _ce("证据", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("evidence", "有限证据 (evidence)")),
    _ce("局部", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("local", "局部 (local)")),
    _ce("全局", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SPLITTING_MERGING, _s("global", "全局 (global)")),
    _ce("表面", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("surface", "表面 (surface)", scope="surface")),
    _ce("底层", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("underlying", "底层 (deep)", scope="deep")),
    _ce("足", "PROPERTY", "PropertyAdj", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING, _s("sufficient", "足够/足以 (sufficient)")),
    _ce("杯", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("cup", "杯子/容器载体 (cup)")),
    _ce("桌", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("table", "桌面/支承面 (table)")),
    _ce("边", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("edge", "边缘边界 (edge/boundary)")),
    _ce("桌边", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.SPLITTING_MERGING, _s("table_edge", "桌边边界 (table edge)")),
    _ce("扶手", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.COUPLING_BEARING, _s("handrail", "扶手支撑柄 (handrail/support)")),
    _ce("栏杆", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.COUPLING_BEARING, _s("railing", "栏杆支撑物 (handrail/railing)")),
    _ce("急", "ADV_DEGREE", "PropertyAdj", "G1_PROJ", "S1", _U.SUSTAINING_DISSIPATING, _s("urgent_rapid", "急迫/迅速 (urgently/rapidly)")),
    _ce("鸟", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("bird", "活体飞鸟 (bird)")),
    _ce("雏鸟", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("fledgling_bird", "脆弱雏鸟 (fragile fledgling)")),
    _ce("羽", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("feather_wing", "羽翼 (feather/wing)")),
    _ce("伤", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING, _s("injured", "损伤/伤害 (injure/harm)")),
    _ce("坠", "PROPERTY", "PropertyAdj", "G3_DYN", "S1", _U.TURNING_REVERSING, _s("fall_drop", "坠落跌落 (fall/drop)")),
    _ce("信", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.COUPLING_BEARING, _s("trust_credit", "信用/信约 (trust/credit)")),
    _ce("原体", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.COUPLING_BEARING, _s("original_body", "完整原体 (original intact body)")),
    _ce("无知", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("ignorant", "不知/无知 (uninformed/ignorant)")),
    _ce("有所隐", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("withholding", "有所隐匿 (withholding/concealing)")),
    _ce("向外", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.TURNING_REVERSING, _s("outward", "向外方向 (outward)", direction="outward", scope="external")),
    _ce("向内", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.TURNING_REVERSING, _s("inward", "向内方向 (inward)", direction="inward", scope="self")),
    _ce("误", "PROPERTY", "PropertyAdj", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("mistaken", "谬误/错误 (mistaken/false)")),
    _ce("甲", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("party_a", "主体甲 (party A)")),
    _ce("乙", "NOUN", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("party_b", "主体乙 (party B)")),
    _ce("真底", "CARRIER", "DomainCarrier", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("true_bottom", "真实底层 (true bottom)", scope="deep")),
    _ce("伪名", "CARRIER", "DomainCarrier", "G1_PROJ", "S1", _U.PROJECTING_NAMING, _s("false_name", "虚假名号 (false label)", scope="surface")),
    _ce("新系统", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING, _s("new_system", "新系统 (new system)")),
    _ce("不足为据", "PRED", "LogicCombinator", "G2_INV", "S1", _U.PROJECTING_NAMING, _s("insufficient_evidence", "不足以为据 (insufficient evidence)")),

    # --- 7. Unfolding-Mode Exemplar Completions ---
    _ce("缘", "PARTICLE_SRC", "GrammarParticle", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("causal_coupling", "依缘耦合/缘由 (coupled via / depends on)")),
    _ce("承", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.COUPLING_BEARING,
        _s("bear_carry", "承载/承接 (bear / uphold modal box)")),
    _ce("系", "CARRIER", "DomainCarrier", "G0_LOGIC", "S1", _U.COUPLING_BEARING,
        _s("system_bind", "系统/系联 (system / bind)")),
    _ce("附", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.COUPLING_BEARING,
        _s("attach", "附着/依附 (attach/couple)")),
    _ce("塞", "DO_INTERVENE", "InterventionAction", "G3_DYN", "S1", _U.HALTING_CLOSING,
        _s("block_clog", "阻塞闭塞 (block/occlude)", effect_kind="lock")),
    _ce("释", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.OPENING_PASSTHROUGH,
        _s("release_open", "释放/解开 (release/unblock)")),
    _ce("离", "VERB_ACTION", "EmbodiedVerb", "G1_PROJ", "S1", _U.SPLITTING_MERGING,
        _s("separate", "分离/离开 (separate/depart)")),
    _ce("归", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.SPLITTING_MERGING,
        _s("converge_return", "归拢/归于 (converge/belong to)")),
    _ce("谓", "VERB_PUTATIVE", "EmbodiedVerb", "G4_PERSP", "S1", _U.PROJECTING_NAMING,
        _s("call_say", "称谓/谓之 (name/call/regard)")),
    _ce("变", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.TURNING_REVERSING,
        _s("change_shift", "变化/演异 (change/vary)")),
    _ce("养", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING,
        _s("nourish_sustain", "涵养/补养 (sustain/nourish)")),
    _ce("损", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING,
        _s("diminish_lose", "减损/消耗 (diminish/lose)")),
    _ce("亏", "VERB_ACTION", "EmbodiedVerb", "G3_DYN", "S1", _U.SUSTAINING_DISSIPATING,
        _s("deficit", "亏空/匮损 (deficit/deplete)")),
    _ce("益", "VERB_ACTION", "EmbodiedVerb", "G2_INV", "S1", _U.SUSTAINING_DISSIPATING,
        _s("augment_benefit", "增益/补益 (augment/benefit)")),
)

CANONICAL_LEXICON_BY_GLYPH: dict[str, CanonicalLexEntry] = {
    entry.glyph: entry for entry in CANONICAL_LEX_ENTRIES
}


__all__ = [
    "CANONICAL_LEXICON_BY_GLYPH",
    "CANONICAL_LEX_ENTRIES",
    "CANONICAL_SCHOOLS",
    "CANONICAL_TOKEN_DISAMBIGUATION_ROWS",
    "CAUSATIVE_CHANGE_VERBS",
    "CGG11_TO_KERNEL8",
    "CGG11_TO_SEMANTIC_ROLE",
    "CHANG_SAFE_WORDS",
    "CHANG_SPLIT_TAGS",
    "CHANG_THREE_WAY_SPLIT",
    "CLASSICAL_REDUCTIONS_WALL3",
    "CLASSICAL_REDUCTION_LEAN_ANCHORS",
    "CONSTRUCTION_TO_WALL3_GENERATOR",
    "CONST_ID_BY_NUMBER",
    "CONST_ID_COMBINATORS",
    "CULTURAL_COLLISION_SPELLINGS",
    "CanonicalLexEntry",
    "CggRoleSlot",
    "CombinatorSpec",
    "ConstructionKind",
    "DANG_SAFE_WORDS",
    "DANG_SPLIT_TAGS",
    "DANG_THREE_WAY_SPLIT",
    "F5_TEMPORAL_LEXICON",
    "FINE_ROLE_SLOT_OVERRIDES",
    "GRADABLE_PUTATIVE_ADJS",
    "IDIOM_DRIFT_CRITERIA",
    "IDIOM_DRIFT_LEXICON",
    "KERNEL8_TO_CGG11",
    "KernelRoleSlot",
    "KernelStratum",
    "META_DENIAL_MARKERS",
    "NORMATIVE_MARKERS",
    "PAIRED_POLES",
    "POLYSEMOUS_GLYPHS",
    "POSITIONAL_SHIFT_SPECS",
    "ParticleKind",
    "PositionalShiftMode",
    "PositionalShiftSpec",
    "ROLE_CONTRACTION_TABLE",
    "ROLE_KIND_TO_SEMANTIC_SLOT",
    "ROLE_NOUNS",
    "RoleKind",
    "RoleSlot",
    "RoleSubTag",
    "SCHOOL_ALIASES",
    "TEMPORAL_CLAUSE_MARKERS",
    "Totality",
    "UNFOLDING_MODE_SPECS",
    "UNMAPPED_YET_FRAMES",
    "UNMAPPED_YET_GLYPHS",
    "UnfoldingMode",
    "UnfoldingModeSpec",
    "WALL3_ALGEBRA_SPEC",
    "Wall3Generator",
    "ZH23_TO_CGG11",
    "classify_surface_token_rule2",
    "detect_unsplit_homographs",
    "embed_kernel8_to_cgg11",
    "normalize_school_name",
    "project_cgg11_to_kernel8",
    "project_zh23_to_cgg11",
    "project_zh23_to_kernel8",
    "restore_role_slot_11",
    "role_sub_tag",
    "specialize_positional_unfolding",
    "stratum_join_isolated",
    "stratum_le",
]
