"""WenLi (文理) Compositional Information-Flow Kernel & 2-Edge Anti-Cyc Naming Engine.

Unified successor to ``wenfib_kernel.py``, grounded in the Four Purified Laws
(``境 · 衡 · 迭 · 格``) + ``表 / 里`` dual aspects and the 2-edge Anti-Cyc Naming Tree
loaded from ``spec/wenli_naming_tree.json``:

- **Mode contract (``ModeBase``)**:
  ``li(n)`` (``li(0) -> S1``, ``li(n>=1) -> S1@n`` with Wall-4 ``StrictQuote v < n``),
  ``yan`` (``S2`` empirical, ``NEVER_CERTIFIED_BY_FINITE_LOGS``),
  ``yuan`` (``S3`` normative, ``独 ⊭``, ``lean_anchors == ()``),
  ``du`` (``U`` isolated gloss, ``lean_anchors == ()``).
- **3-layer status alignment**:
  - L1 ``EpistemicStatus``: ``{定, 略, 缺}`` (bijective with ``refinement.PartitionBucket``);
  - L2a static fiber: ``DingV | LueV | QueV | EmptyV | FalseV`` (``⊥`` split into ``EmptyV | FalseV``);
  - L2b dynamic ledger: ``StepRetired`` (``退``) with ``Footprint`` cascade across ``迁_步``.
- **2-edge Anti-Cyc Naming Tree**:
  - ``StructEdge [S1]``: strictly acyclic analytic DAG (``CircularDischargeError`` /
    ``E_CIRCULAR_DISCHARGE`` on cycle); ``生命`` is strictly neutral on anchoring/load.
  - ``CalibratedEdge [S2]``: empirical link guarded by ``LueV(境)`` with verified
    canonical ``provenance_sha256`` kept strictly outside ``DCERT\\x01`` in ``bridge_audit``.
- **Honest ``p_文``**:
  - ``Norm_0``: 1-to-1 Traditional -> Simplified normalization with pre-norm sense filters,
    never mutating ``如``;
  - ``Lex_0``: longest-match scanner composing ``daoli.canonical_lexicon`` (atomic
    ``idiom_drift`` protection ``E_IDIOM_SPLIT``, Rule 2 ``如`` quarantined as ``?op_如``,
    unbypassable ``S3/U`` pre-scan, ``FW1`` temporal check, meta-branching ``⟨F₁∥F₂⟩``
    distinct from object-level constructive ``或``).
- **Sealing bridge**:
  Composes ``daoli.semantic_compiler.ideal_wen_bridge`` for dual-kernel verification,
  enforcing ``Seal`` eligibility (``p=id``, clean ``D=[]`` or ``S1`` Π-closed, ``ModeBase.li n``,
  ``定``, zero ``S2/S3/U/如/退/略(境)``).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert``, ZERO ``float`` literals, ZERO local home path leaks).
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from functools import lru_cache
import hashlib
import json
from pathlib import Path
from typing import Any

from .. import canonical_lexicon
from . import fiber_ir_bridge
from . import ideal_wen_bridge
from . import refinement
from . import slot_fiber_dispatch


REPO_ROOT: Path = Path(__file__).resolve().parents[2]
DEFAULT_NAMING_TREE_PATH: Path = REPO_ROOT / "spec" / "wenli_naming_tree.json"
ROOT_LAWS: tuple[str, ...] = ("境", "衡", "迭", "格")
DUAL_ASPECTS: tuple[str, ...] = ("表", "里")
OVERALL_FW1_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

# Extra 1-to-1 Traditional -> Simplified characters supplementing `refinement.TRAD_TO_SIMP_MAP`.
# NEVER includes `如` (Rule 2).
_EXTRA_TRAD_TO_SIMP: dict[str, str] = {
    "鐵": "铁",
    "飛": "飞",
    "墜": "坠",
    "強": "强",
    "鶴": "鹤",
    "鵝": "鹅",
    "雕": "雕",
    "樹": "树",
    "鏈": "链",
    "萬": "万",
    "國": "国",
    "難": "难",
    "種": "种",
    "號": "号",
    "剛": "刚",
    "體": "体",
    "階": "阶",
    "衡": "衡",
    "迭": "迭",
    "格": "格",
    "裡": "里",
    "裏": "里",
    "遷": "迁",
    "退": "退",
    "實": "实",
    "驗": "验",
    "恆": "恒",
}

_MERGED_TRAD_TO_SIMP: dict[str, str] = {
    **refinement.TRAD_TO_SIMP_MAP,
    **_EXTRA_TRAD_TO_SIMP,
}

# Pre-normalization sense filters on genuine Traditional many-to-one mergers.
MANY_TO_ONE_SENSE_FILTERS: dict[str, tuple[str, str]] = {
    "發": ("发", "emit_launch"),
    "髮": ("发", "hair_strand"),
    "後": ("后", "temporal_posterior"),
    "乾": ("干", "heaven_creative"),
    "幹": ("干", "trunk_execute"),
}

_VERDICT_SEVERITY: dict[str, int] = {
    "⊥": 4,
    "缺": 3,
    "退": 2,
    "略": 1,
    "定": 0,
}

_EXTRA_DANG_EXCLUSIONS: tuple[str, ...] = (
    "当今",
    "稳当",
    "应当",
    "相当",
    "当然",
    "当真",
    "得当",
    "妥当",
    "恰当",
)

_EXTRA_CHANG_EXCLUSIONS: tuple[str, ...] = (
    "非常",
    "常态",
    "常规",
    "正常",
    "日常",
)

_S3_MULTI_CHAR_TRIGGERS: tuple[str, ...] = (
    "君子",
    "自强不息",
    "自强",
    "应当",
    "应该",
    "必须",
    "生生",
    "仁义",
    "仁道",
    "义理",
    "道德",
    "向生",
    "当@应",
    "常@纲",
)

_S3_SINGLE_CHAR_TRIGGERS: tuple[str, ...] = (
    "愿",
    "义",
    "仁",
)

_S3_SAFE_COMPOUND_SPANS: tuple[str, ...] = (
    "定义",
    "意义",
    "语义",
    "名义",
    "主义",
    "歧义",
    "本义",
    "广义",
    "狭义",
    "对应",
    "响应",
    "反应",
    "适应",
    "应用",
    "效应",
    "供应",
    "感应",
    "相应",
    "应对",
    "应之",
    "因果相应",
    "器宜其境",
    "相宜",
    "适宜",
    "勿使",
    "知危而敢行",
    "虽危亦敢行",
)

_SELF_GROUNDED_MULTI_FIBER_FRAME_IDS: frozenset[str] = frozenset({
    "frame.fa_conditional_strategy",
    "frame.agent_preference_desire",
    "frame.risk_threshold_daring",
    "frame.causal_response",
    "frame.structural_horizon_fit",
})

_S1_DANG_SAFE_CONCEPTS: tuple[tuple[str, str], ...] = (
    ("当且仅当", "Iff(当且仅当)"),
    ("当今", "当@今(时间当下)"),
    ("当此", "当@今(当此)"),
    ("当际", "当@今(当际)"),
    ("当下", "当@今(当下)"),
    ("当前", "当@今(当前)"),
    ("当时", "当@今(当时)"),
    ("担当", "当@S1(担当)"),
    ("稳当", "当@S1(稳当)"),
    ("得当", "当@S1(得当)"),
    ("妥当", "当@S1(妥当)"),
    ("恰当", "当@S1(恰当)"),
    ("相当", "当@S1(相当)"),
    ("当@即", "当@即(充要)"),
    ("当@今", "当@今(时间当下)"),
)

_S1_CHANG_SAFE_CONCEPTS: tuple[tuple[str, str], ...] = (
    ("恒常", "常@恒(恒常)"),
    ("常稳", "常@恒(常稳)"),
    ("常有", "常@恒(常有)"),
    ("常@恒", "常@恒(恒常)"),
    ("常态", "常@频(常态)"),
    ("常规", "常@频(常规)"),
    ("日常", "常@频(日常)"),
    ("通常", "常@频(通常)"),
    ("经常", "常@频(经常)"),
    ("常见", "常@频(常见)"),
    ("常用", "常@频(常用)"),
    ("常@频", "常@频(经验常频)"),
)

_YU_PROSPECTIVE_SPANS: tuple[str, ...] = (
    "欲坠",
    "欲断",
    "欲来",
    "欲倾",
    "欲崩",
    "欲尽",
    "欲竭",
    "欲止",
    "欲动",
    "欲行",
    "欲存",
)

_GAN_DYNAMICAL_SPANS: tuple[str, ...] = (
    "知危而敢行",
    "虽危亦敢行",
    "见险敢越",
    "敢行",
)

_MO_S1_SPANS: tuple[str, ...] = (
    "莫不",
    "莫能",
    "莫非",
    "莫之",
)

_NEGATION_PREFIXES: tuple[str, ...] = ("不", "非", "莫", "无", "未", "弗")
_NEGATION_MODALS: tuple[str, ...] = ("必", "能", "可", "会", "甚", "太")
_NEGATION_FIXED_IDIOMS: tuple[str, ...] = (
    "和而不同",
    "非常道",
    "非常名",
    "自强不息",
    "不止",
)

_FORMAL_S1_DIRECT_SCHEMAS: frozenset[str] = frozenset({
    "wall4_diagonal",
    "constructive_or",
    "gfp_viable_step",
    "struct_edge_chain",
})

_FORMAL_S1_PI_SCHEMAS: frozenset[str] = frozenset({
    "p3_gluing_pi_closed",
})


# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------


class WenLiKernelError(ValueError):
    """Base error for WenLi naming tree and evaluation violations."""


WenLiError = WenLiKernelError


class ModeIsolationError(WenLiKernelError):
    """Raised on `E-WALL3-DU-ISOLATED`: joining isolated `ModeBase.du` with any non-`du` mode."""


class IdiomSplitError(WenLiKernelError):
    """Raised on `E_IDIOM_SPLIT`: forced split of a calibrated atomic idiom."""


class CircularDischargeError(WenLiKernelError):
    """Raised on `E_CIRCULAR_DISCHARGE`: cyclic `StructEdge` or witness discharge."""


class Wall4StrataError(WenLiKernelError):
    """Raised on `E-WALL4-STRATA`: violation of `StrictQuote v n := v < n`."""


class Firewall2Error(WenLiKernelError):
    """Raised on `E-FW2-OFFER-LEAN-ANCHOR`: `S3`/`U` carrying non-empty Lean anchors."""


class SealingRefusedError(WenLiKernelError):
    """Raised when a verdict is ineligible for `S1` `DCERT\\x01` sealing."""


# ---------------------------------------------------------------------------
# Exact JSON & Float Hygiene
# ---------------------------------------------------------------------------


def _reject_float_token(token: str) -> Any:
    raise WenLiKernelError(f"Floating-point literal forbidden in WenLi spec JSON: {token!r}")


def _reject_nonfinite(token: str) -> Any:
    raise WenLiKernelError(f"Non-finite JSON constant forbidden in WenLi spec JSON: {token!r}")


def _reject_float_recursive(value: Any, context: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int, Fraction, or discrete values")
    if isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float_recursive(k, context)
            _reject_float_recursive(v, context)
    elif isinstance(value, (list, tuple, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, context)


def _canonical_sha256(payload: Mapping[str, Any]) -> str:
    _reject_float_recursive(payload, "canonical_sha256")
    encoded = json.dumps(
        payload,
        sort_keys=True,
        ensure_ascii=False,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _sanitize_single_line(text: str) -> str:
    return (
        text.replace("\r\n", " ")
        .replace("\r", " ")
        .replace("\n", " ")
        .replace("\u2028", " ")
        .replace("\u2029", " ")
    )


def _dedup_ordered(items: Sequence[str]) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


# ---------------------------------------------------------------------------
# Core Algebraic Contracts: ModeBase, 3-Layer Status, Dynamic Ledger
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ModeBase:
    """Orthogonal reflection mode (`格`): `li(n) | yan | yuan | du`."""

    kind: str  # "li" | "yan" | "yuan" | "du"
    level: int = 0

    def __post_init__(self) -> None:
        if self.kind not in ("li", "yan", "yuan", "du"):
            raise WenLiKernelError(f"Invalid ModeBase kind: {self.kind!r}")
        if not isinstance(self.level, int) or isinstance(self.level, bool) or self.level < 0:
            raise WenLiKernelError(f"ModeBase level must be a non-negative int, got {self.level!r}")
        if self.kind != "li" and self.level != 0:
            raise WenLiKernelError(f"Non-`li` ModeBase {self.kind!r} must have level 0, got {self.level}")

    @classmethod
    def li(cls, level: int = 0) -> ModeBase:
        return cls("li", level)

    @classmethod
    def yan(cls) -> ModeBase:
        return cls("yan", 0)

    @classmethod
    def yuan(cls) -> ModeBase:
        return cls("yuan", 0)

    @classmethod
    def du(cls) -> ModeBase:
        return cls("du", 0)

    @property
    def stratum(self) -> str:
        if self.kind == "li":
            return "S1" if self.level == 0 else f"S1@{self.level}"
        if self.kind == "yan":
            return "S2"
        if self.kind == "yuan":
            return "S3"
        return "U"

    @property
    def forbid_lean_anchors(self) -> bool:
        return self.kind in ("yuan", "du")

    def check_strict_quote(self, value_level: int) -> bool:
        """Wall-4 `StrictQuote v n := v < n` for `ModeBase.li(n)`."""
        if not isinstance(value_level, int) or isinstance(value_level, bool) or value_level < 0:
            raise Wall4StrataError(f"E-WALL4-STRATA: invalid value level {value_level!r}")
        if self.kind != "li":
            raise Wall4StrataError(
                f"E-WALL4-STRATA: StrictQuote requires ModeBase.li(n), got {self.kind!r}"
            )
        if not (value_level < self.level):
            raise Wall4StrataError(
                f"E-WALL4-STRATA: StrictQuote requires v < n, violated by v={value_level}, n={self.level}"
            )
        return True

    def join(self, other: ModeBase) -> ModeBase:
        """Non-destructive taint join preserving `yuan > yan > li(max_level)` while isolating `du`."""
        if self.kind == "du" and other.kind == "du":
            return self
        if self.kind == "du" or other.kind == "du":
            other_kind = other.kind if self.kind == "du" else self.kind
            raise ModeIsolationError(
                f"E-WALL3-DU-ISOLATED: ModeBase.du (U) is strictly isolated and cannot join with {other_kind!r}"
            )
        rank = {"li": 0, "yan": 1, "yuan": 2}
        if rank[self.kind] > rank[other.kind]:
            return self
        if rank[other.kind] > rank[self.kind]:
            return other
        if self.kind == "li":
            return ModeBase("li", max(self.level, other.level))
        return self


class EpistemicStatus(str, Enum):
    """L1 epistemic status (`定 | 略 | 缺`), bijective with `refinement.PartitionBucket`."""

    DING = "定"
    LUE = "略"
    QUE = "缺"

    def to_partition_bucket(self) -> refinement.PartitionBucket:
        return {
            EpistemicStatus.DING: refinement.PartitionBucket.PRESERVED,
            EpistemicStatus.LUE: refinement.PartitionBucket.SAFELY_OMITTED,
            EpistemicStatus.QUE: refinement.PartitionBucket.NEEDS_GUIDANCE,
        }[self]

    @classmethod
    def from_partition_bucket(cls, bucket: refinement.PartitionBucket) -> EpistemicStatus:
        return {
            refinement.PartitionBucket.PRESERVED: cls.DING,
            refinement.PartitionBucket.SAFELY_OMITTED: cls.LUE,
            refinement.PartitionBucket.NEEDS_GUIDANCE: cls.QUE,
        }[bucket]


class VerdictKind(str, Enum):
    """L2a static fiber (`DingV | LueV | QueV | EmptyV | FalseV`) + L2b dynamic (`StepRetired`)."""

    DING_V = "DingV"
    LUE_V = "LueV"
    QUE_V = "QueV"
    EMPTY_V = "EmptyV"
    FALSE_V = "FalseV"
    STEP_RETIRED = "StepRetired"


def _status_and_l1_from_kind(kind: VerdictKind, *, has_open_debts: bool = False) -> tuple[str, str]:
    if kind is VerdictKind.DING_V:
        return "定", EpistemicStatus.DING.value
    if kind is VerdictKind.LUE_V:
        return "略", EpistemicStatus.LUE.value
    if kind is VerdictKind.QUE_V:
        return "缺", EpistemicStatus.QUE.value
    if kind is VerdictKind.FALSE_V:
        return "⊥", EpistemicStatus.DING.value
    if kind is VerdictKind.EMPTY_V:
        return "⊥", EpistemicStatus.QUE.value
    return "退", (EpistemicStatus.QUE.value if has_open_debts else EpistemicStatus.LUE.value)


@dataclass(frozen=True, slots=True)
class GroundedWitness:
    """Acyclic witness record for `verify_acyclic_discharge`."""

    condition: str
    origin: str
    parents: tuple[str, ...] = ()
    stratum: str = "S1"


@dataclass(frozen=True, slots=True)
class Footprint:
    """Dynamic-ledger footprint cascaded when `迁_步` retires a prior witness."""

    step_id: str
    retired_property: str
    cascaded_slots: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class RetiredWitness:
    """L2b `退` (`StepRetired`) witness across `迁_步`."""

    step_id: str
    entity: str
    prior_condition: str
    post_condition: str
    footprint: Footprint


@dataclass(frozen=True, slots=True)
class MetaFork:
    """Meta-level disambiguation branching `⟨F₁∥F₂⟩`, distinct from object-level `或`."""

    locus: str
    branches: tuple[str, ...]
    reason: str

    def format_bracket(self) -> str:
        return "⟨" + "∥".join(self.branches) + "⟩"


# ---------------------------------------------------------------------------
# 2-Edge Anti-Cyc Naming Tree (`StructEdge [S1]` vs `CalibratedEdge [S2]`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class StructEdge:
    """`S1` analytic structural entailment edge (`child -> parent`, acyclic DAG)."""

    source: str
    target: str
    mode: ModeBase = field(default_factory=lambda: ModeBase.li(0))

    def __post_init__(self) -> None:
        if self.mode.kind != "li":
            raise WenLiKernelError(
                f"StructEdge {self.source!r}->{self.target!r} must use ModeBase.li, got {self.mode.kind!r}"
            )


@dataclass(frozen=True, slots=True)
class CalibratedEdge:
    """`S2` empirical calibrated edge with `LueV(境)` guard & verified `provenance_sha256` outside `DCERT\\x01`."""

    edge_id: str
    source: str
    target: str
    horizon_guard: dict[str, Any]
    provenance_sha256: str
    outside_dcert: bool = True
    retired_by_step: str | None = None
    refines_edge: str | None = None
    split_into: tuple[str, ...] = ()
    counterexample_properties: dict[str, Any] = field(default_factory=dict)
    note: str = ""
    mode: ModeBase = field(default_factory=ModeBase.yan)

    def __post_init__(self) -> None:
        if self.mode.kind != "yan":
            raise WenLiKernelError(
                f"CalibratedEdge {self.edge_id!r} must use ModeBase.yan (S2), got {self.mode.kind!r}"
            )
        if not self.outside_dcert:
            raise WenLiKernelError(
                f"CalibratedEdge {self.edge_id!r} must stay strictly outside DCERT\\x01"
            )
        if self.horizon_guard.get("kind") != "LueV":
            raise WenLiKernelError(
                f"CalibratedEdge {self.edge_id!r} must carry horizon_guard.kind == 'LueV'"
            )
        if not isinstance(self.provenance_sha256, str) or len(self.provenance_sha256) != 64:
            raise WenLiKernelError(
                f"CalibratedEdge {self.edge_id!r} must carry a 64-char hex provenance_sha256"
            )

    def horizon_is_invalidated(self, context_horizon: str | None) -> bool:
        if not context_horizon:
            return False
        invalidators = self.horizon_guard.get("invalidated_by_horizons", ())
        return any(str(tok) in context_horizon for tok in invalidators)

    def audit_record(self, *, active: bool, invalidated_reason: str = "") -> dict[str, Any]:
        return {
            "edge_id": self.edge_id,
            "source": self.source,
            "target": self.target,
            "stratum": "S2",
            "horizon_guard": dict(self.horizon_guard),
            "provenance_sha256": self.provenance_sha256,
            "outside_dcert": True,
            "active_in_horizon": active,
            "invalidated_reason": invalidated_reason,
            "refines_edge": self.refines_edge,
            "split_into": list(self.split_into),
        }


@dataclass(frozen=True, slots=True)
class StructNode:
    """`2阶` `StructEdge [S1]` node in the acyclic structural DAG."""

    node_id: str
    ascii_name: str
    unfolds_to: tuple[str, ...]
    struct_edges: tuple[StructEdge, ...]
    properties: dict[str, Any]
    neutral_dimensions: tuple[str, ...] = ()
    lean_anchors: tuple[str, ...] = ()
    note: str = ""


@dataclass(frozen=True, slots=True)
class CalibratedNode:
    """`3阶` concrete node combining `StructEdge [S1]` and `CalibratedEdge [S2]`."""

    node_id: str
    ascii_name: str
    aliases: tuple[str, ...]
    struct_edges: tuple[StructEdge, ...]
    calibrated_edges: tuple[CalibratedEdge, ...]
    surface_inner_split: dict[str, Any] | None = None
    retired_steps: tuple[dict[str, Any], ...] = ()
    note: str = ""


@dataclass(frozen=True, slots=True)
class PredicateFrameSpec:
    """Declarative predicate/action frame loaded from `spec/wenli_naming_tree.json`."""

    frame_id: str
    zh_label: str
    action_triggers: tuple[str, ...]
    outcome_triggers: tuple[str, ...]
    required_properties: dict[str, Any]
    required_frame_slots: tuple[str, ...]
    stratum: str = "S1"

    def to_situation_condition(self) -> refinement.SituationCondition:
        cond = refinement.SituationCondition.top(label=self.frame_id)
        for key, val in self.required_properties.items():
            cond = cond.meet(refinement.SituationCondition.eq(key, val))
        return cond


@dataclass(frozen=True, slots=True)
class DynamicStepSpec:
    """Declarative `迁_步` dynamic transition operator loaded from SSOT JSON."""

    step_id: str
    triggers: tuple[str, ...]
    target_nodes: tuple[str, ...]
    retired_property: str
    prior_value: Any
    post_properties: dict[str, Any]
    footprint_cascades: tuple[str, ...]
    consequence_triggers: tuple[str, ...]
    consequence_label: str
    post_contradiction_triggers: tuple[str, ...]


class NamingTree:
    """Validated 2-edge Anti-Cyc Naming Tree loaded from `spec/wenli_naming_tree.json`."""

    def __init__(self, raw_spec: Mapping[str, Any], *, source_path: str = "memory") -> None:
        _reject_float_recursive(raw_spec, "NamingTree")
        self.source_path: str = source_path
        self.schema_version: str = str(raw_spec.get("schema_version", ""))
        self.tier_0_laws: dict[str, dict[str, Any]] = {}
        self.tier_1_names: dict[str, dict[str, Any]] = {}
        self.struct_nodes: dict[str, StructNode] = {}
        self.calibrated_nodes: dict[str, CalibratedNode] = {}
        self.alias_to_node_id: dict[str, str] = {}
        self.predicate_frames: tuple[PredicateFrameSpec, ...] = ()
        self.dynamic_steps: tuple[DynamicStepSpec, ...] = ()
        self.ucic_seven_constructors: dict[str, dict[str, Any]] = {}

        self._load_tier_0(raw_spec)
        self._load_tier_1(raw_spec)
        self._load_tier_2(raw_spec)
        self._load_tier_3(raw_spec)
        self._load_frames_and_steps(raw_spec)
        self._load_ucic_constructors(raw_spec)
        self.verify_integrity()

    def _load_tier_0(self, raw_spec: Mapping[str, Any]) -> None:
        t0 = raw_spec.get("tier_0_laws", {})
        for row in t0.get("four_laws", ()):
            law_id = str(row["id"])
            self.tier_0_laws[law_id] = dict(row)
        missing = [law for law in ROOT_LAWS if law not in self.tier_0_laws]
        if missing:
            raise WenLiKernelError(f"Missing tier_0 root laws: {missing!r}")

    def _load_tier_1(self, raw_spec: Mapping[str, Any]) -> None:
        for row in raw_spec.get("tier_1_internal_names", ()):
            nid = str(row["id"])
            mode_kind = str(row.get("mode_base", "li"))
            mode_lvl = int(row.get("mode_level", 0))
            mode = ModeBase(mode_kind, mode_lvl)
            anchors = tuple(str(a) for a in row.get("lean_anchors", ()))
            if mode.forbid_lean_anchors and anchors:
                raise Firewall2Error(
                    f"E-FW2-OFFER-LEAN-ANCHOR: tier-1 node {nid!r} at mode {mode.kind!r} "
                    f"must keep lean_anchors == ()"
                )
            if nid == "如" and row.get("kind") != "unmapped_yet":
                raise WenLiKernelError("Rule 2 violation: `如` must remain kind == 'unmapped_yet'")
            self.tier_1_names[nid] = dict(row)

    def _load_tier_2(self, raw_spec: Mapping[str, Any]) -> None:
        for row in raw_spec.get("tier_2_struct_nodes", ()):
            nid = str(row["id"])
            mode_kind = str(row.get("mode_base", "li"))
            mode_lvl = int(row.get("mode_level", 0))
            mode = ModeBase(mode_kind, mode_lvl)
            if mode.kind != "li":
                raise WenLiKernelError(f"Tier-2 StructNode {nid!r} must use ModeBase.li")
            edges = tuple(StructEdge(nid, str(parent), mode) for parent in row.get("struct_edges", ()))
            node = StructNode(
                node_id=nid,
                ascii_name=str(row.get("ascii", nid)),
                unfolds_to=tuple(str(x) for x in row.get("unfolds_to", ())),
                struct_edges=edges,
                properties=dict(row.get("properties", {})),
                neutral_dimensions=tuple(str(x) for x in row.get("neutral_dimensions", ())),
                lean_anchors=tuple(str(x) for x in row.get("lean_anchors", ())),
                note=str(row.get("note", "")),
            )
            self.struct_nodes[nid] = node
            self.alias_to_node_id[nid] = nid

    def _load_tier_3(self, raw_spec: Mapping[str, Any]) -> None:
        for row in raw_spec.get("tier_3_calibrated_nodes", ()):
            nid = str(row["id"])
            s_edges = tuple(StructEdge(nid, str(p), ModeBase.li(0)) for p in row.get("struct_edges", ()))
            c_edges: list[CalibratedEdge] = []
            for erow in row.get("calibrated_edges", ()):
                expected_body = {k: v for k, v in erow.items() if k != "provenance_sha256"}
                computed_sha = _canonical_sha256({"node_id": nid, **expected_body})
                declared_sha = str(erow["provenance_sha256"])
                if declared_sha != computed_sha:
                    raise WenLiKernelError(
                        f"CalibratedEdge provenance_sha256 mismatch on {erow.get('edge_id')!r}: "
                        f"declared={declared_sha}, computed={computed_sha}"
                    )
                c_edges.append(
                    CalibratedEdge(
                        edge_id=str(erow["edge_id"]),
                        source=nid,
                        target=str(erow["target"]),
                        horizon_guard=dict(erow["horizon_guard"]),
                        provenance_sha256=declared_sha,
                        outside_dcert=bool(erow.get("outside_dcert", True)),
                        retired_by_step=erow.get("retired_by_step"),
                        refines_edge=erow.get("refines_edge"),
                        split_into=tuple(str(x) for x in erow.get("split_into", ())),
                        counterexample_properties=dict(erow.get("counterexample_properties", {})),
                        note=str(erow.get("note", "")),
                    )
                )
            aliases = tuple(str(a) for a in row.get("aliases", ()))
            node = CalibratedNode(
                node_id=nid,
                ascii_name=str(row.get("ascii", nid)),
                aliases=aliases,
                struct_edges=s_edges,
                calibrated_edges=tuple(c_edges),
                surface_inner_split=dict(row["surface_inner_split"]) if row.get("surface_inner_split") else None,
                retired_steps=tuple(dict(rs) for rs in row.get("retired_steps", ())),
                note=str(row.get("note", "")),
            )
            self.calibrated_nodes[nid] = node
            self.alias_to_node_id[nid] = nid
            for al in aliases:
                self.alias_to_node_id[al] = nid

    def _load_frames_and_steps(self, raw_spec: Mapping[str, Any]) -> None:
        frames: list[PredicateFrameSpec] = []
        for row in raw_spec.get("predicate_frames", ()):
            frames.append(
                PredicateFrameSpec(
                    frame_id=str(row["frame_id"]),
                    zh_label=str(row["zh_label"]),
                    action_triggers=tuple(str(x) for x in row.get("action_triggers", ())),
                    outcome_triggers=tuple(str(x) for x in row.get("outcome_triggers", ())),
                    required_properties=dict(row.get("required_properties", {})),
                    required_frame_slots=tuple(str(x) for x in row.get("required_frame_slots", ())),
                    stratum=str(row.get("stratum", "S1")),
                )
            )
        self.predicate_frames = tuple(frames)

        steps: list[DynamicStepSpec] = []
        for row in raw_spec.get("dynamic_step_operators", ()):
            steps.append(
                DynamicStepSpec(
                    step_id=str(row["step_id"]),
                    triggers=tuple(str(x) for x in row.get("triggers", ())),
                    target_nodes=tuple(str(x) for x in row.get("target_nodes", ())),
                    retired_property=str(row["retired_property"]),
                    prior_value=row["prior_value"],
                    post_properties=dict(row.get("post_properties", {})),
                    footprint_cascades=tuple(str(x) for x in row.get("footprint_cascades", ())),
                    consequence_triggers=tuple(str(x) for x in row.get("consequence_triggers", ())),
                    consequence_label=str(row.get("consequence_label", "")),
                    post_contradiction_triggers=tuple(str(x) for x in row.get("post_contradiction_triggers", ())),
                )
            )
        self.dynamic_steps = tuple(steps)

    def _load_ucic_constructors(self, raw_spec: Mapping[str, Any]) -> None:
        block = raw_spec.get("ucic_seven_constructors")
        if block is None:
            return
        if not isinstance(block, Mapping):
            raise WenLiKernelError("ucic_seven_constructors must be a JSON object")
        rows = block.get("constructors", ())
        expected_ctors = ("sort", "var", "const", "pi", "lam", "app", "letIn")
        seen_glyphs: dict[str, str] = {}
        forbidden_glyphs: set[str] = set()
        for group_vals in block.get("forbidden_overlap_sets", {}).values():
            for g in group_vals:
                forbidden_glyphs.add(str(g))
        for row in rows:
            ctor = str(row["ctor"])
            glyph = str(row["primary_glyph"])
            laws = tuple(str(x) for x in row.get("derived_from_laws", ()))
            if not laws or any(law not in ROOT_LAWS for law in laws):
                raise WenLiKernelError(
                    f"ucic_seven_constructors[{ctor!r}] derived_from_laws must be non-empty subset of {ROOT_LAWS!r}"
                )
            if glyph in seen_glyphs:
                raise WenLiKernelError(
                    f"Duplicate primary_glyph {glyph!r} across {seen_glyphs[glyph]!r} and {ctor!r}"
                )
            if glyph in forbidden_glyphs:
                raise WenLiKernelError(
                    f"ucic_seven_constructors[{ctor!r}] primary_glyph {glyph!r} collides with forbidden set"
                )
            seen_glyphs[glyph] = ctor
            self.ucic_seven_constructors[ctor] = dict(row)
        if tuple(self.ucic_seven_constructors.keys()) != expected_ctors:
            raise WenLiKernelError(
                f"ucic_seven_constructors must list exact 7 constructors {expected_ctors!r}, "
                f"got {tuple(self.ucic_seven_constructors.keys())!r}"
            )

    def verify_acyclic_struct_dag(self) -> None:
        """Verify `StructEdge [S1]` forms a strictly acyclic DAG (`E_CIRCULAR_DISCHARGE` on cycle)."""
        adj: dict[str, tuple[str, ...]] = {}
        for nid, snode in self.struct_nodes.items():
            adj[nid] = tuple(e.target for e in snode.struct_edges)
        for nid, cnode in self.calibrated_nodes.items():
            adj[nid] = tuple(e.target for e in cnode.struct_edges)

        visiting: set[str] = set()
        visited: set[str] = set()

        def _dfs(cur: str) -> None:
            if cur in visiting:
                raise CircularDischargeError(
                    f"E_CIRCULAR_DISCHARGE: cycle detected in StructEdge DAG through {cur!r}"
                )
            if cur in visited:
                return
            visiting.add(cur)
            for parent in adj.get(cur, ()):
                if parent not in self.struct_nodes and parent not in self.calibrated_nodes:
                    raise WenLiKernelError(
                        f"Missing StructEdge target {parent!r} referenced by {cur!r}"
                    )
                _dfs(parent)
            visiting.remove(cur)
            visited.add(cur)

        for nid in adj:
            _dfs(nid)

    def verify_integrity(self) -> None:
        """Validate acyclicity, neutral `生命` invariant, Rule 2 `如`, and `S3`/`U` zero anchors."""
        self.verify_acyclic_struct_dag()
        life = self.struct_nodes.get("生命")
        if life is not None:
            life_props = self.struct_properties("生命")
            for neutral in ("anchored", "load_bearing"):
                if neutral in life_props:
                    raise WenLiKernelError(
                        f"Anti-Cyc invariant violated: `生命` must stay neutral on {neutral!r}"
                    )

    def struct_ancestors(self, node_id: str) -> tuple[str, ...]:
        """Return transitive `StructEdge [S1]` ancestor closure in topological order."""
        out: list[str] = []
        seen: set[str] = set()

        def _walk(cur: str) -> None:
            edges: tuple[StructEdge, ...] = ()
            if cur in self.struct_nodes:
                edges = self.struct_nodes[cur].struct_edges
            elif cur in self.calibrated_nodes:
                edges = self.calibrated_nodes[cur].struct_edges
            for edge in edges:
                if edge.target not in seen:
                    seen.add(edge.target)
                    out.append(edge.target)
                    _walk(edge.target)

        _walk(node_id)
        return tuple(out)

    def longest_struct_edge_chain(self, node_id: str) -> tuple[str, ...]:
        """Return the longest acyclic `StructEdge [S1]` implication chain starting at `node_id`."""
        best: tuple[str, ...] = (node_id,)

        def _dfs(cur: str, path: tuple[str, ...]) -> None:
            nonlocal best
            if len(path) > len(best):
                best = path
            edges: tuple[StructEdge, ...] = ()
            if cur in self.struct_nodes:
                edges = self.struct_nodes[cur].struct_edges
            elif cur in self.calibrated_nodes:
                edges = self.calibrated_nodes[cur].struct_edges
            for edge in edges:
                if edge.target not in path:
                    _dfs(edge.target, (*path, edge.target))

        if node_id in self.struct_nodes or node_id in self.calibrated_nodes:
            _dfs(node_id, (node_id,))
        return best

    def struct_properties(self, node_id: str) -> dict[str, Any]:
        """Compute exact `S1` analytic properties inherited via `StructEdge` closure."""
        props: dict[str, Any] = {}
        order = list(reversed(self.struct_ancestors(node_id)))
        if node_id in self.struct_nodes:
            order.append(node_id)
        for cur in order:
            snode = self.struct_nodes.get(cur)
            if snode is not None:
                props.update(snode.properties)
        return props

    def resolve_node(self, surface: str) -> StructNode | CalibratedNode | None:
        canon = self.alias_to_node_id.get(surface)
        if canon is None:
            return None
        if canon in self.calibrated_nodes:
            return self.calibrated_nodes[canon]
        return self.struct_nodes.get(canon)

    def scan_entity_matches(self, norm_text: str) -> tuple[tuple[str, str, int], ...]:
        """Longest-first non-overlapping scan returning `(canonical_id, matched_surface, start_idx)`."""
        surfaces = sorted(self.alias_to_node_id.keys(), key=lambda k: (-len(k), k))
        # Avoid scanning single-char `飞` or `索` standalone when subsumed by longer compound or frame triggers
        found: list[tuple[str, str, int]] = []
        i = 0
        n = len(norm_text)
        while i < n:
            matched: str | None = None
            for surf in surfaces:
                if surf in ("飞", "索"):
                    continue
                if norm_text.startswith(surf, i):
                    matched = surf
                    break
            if matched is not None:
                found.append((self.alias_to_node_id[matched], matched, i))
                i += len(matched)
            else:
                i += 1
        return tuple(found)


@lru_cache(maxsize=8)
def load_naming_tree(path_str: str | None = None) -> NamingTree:
    """Load and validate the canonical SSOT `NamingTree` from JSON (cached)."""
    target = Path(path_str) if path_str else DEFAULT_NAMING_TREE_PATH
    raw = json.loads(
        target.read_text(encoding="utf-8"),
        parse_float=_reject_float_token,
        parse_constant=_reject_nonfinite,
    )
    if not isinstance(raw, Mapping):
        raise WenLiKernelError(f"Expected JSON object in naming tree {target}")
    return NamingTree(raw, source_path=str(target))


def verify_acyclic_discharge(witnesses: Sequence[GroundedWitness]) -> None:
    """Reject circular `交` witness bootstrapping (`CircularDischargeError` / `E_CIRCULAR_DISCHARGE`)."""
    graph: dict[str, tuple[str, ...]] = {w.condition: w.parents for w in witnesses}
    visiting: set[str] = set()
    visited: set[str] = set()

    def _dfs(node: str) -> None:
        if node in visiting:
            raise CircularDischargeError(f"E_CIRCULAR_DISCHARGE: cycle through {node!r}")
        if node in visited:
            return
        visiting.add(node)
        for parent in graph.get(node, ()):
            if parent in graph:
                _dfs(parent)
        visiting.remove(node)
        visited.add(node)

    for cond in graph:
        _dfs(cond)


# ---------------------------------------------------------------------------
# Honest `p_文`: `Norm_0` -> `Lex_0`
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class NormalizedText:
    """Output of `Norm_0`: 1-to-1 normalization + pre-norm Traditional sense tags, never mutating `如`."""

    raw: str
    normalized: str
    sense_filters: tuple[tuple[int, str, str], ...]


def norm0_wenli(text: str) -> NormalizedText:
    """Stage 0 (`Norm_0`): 1-to-1 Trad->Simp normalization preserving sense filters and `如`."""
    out_chars: list[str] = []
    filters: list[tuple[int, str, str]] = []
    for idx, ch in enumerate(text):
        if ch in canonical_lexicon.UNMAPPED_YET_GLYPHS or ch == "如":
            out_chars.append(ch)
            continue
        if ch in MANY_TO_ONE_SENSE_FILTERS:
            simp, tag = MANY_TO_ONE_SENSE_FILTERS[ch]
            out_chars.append(simp)
            filters.append((idx, ch, tag))
            continue
        out_chars.append(_MERGED_TRAD_TO_SIMP.get(ch, ch))
    return NormalizedText(raw=text, normalized="".join(out_chars), sense_filters=tuple(filters))


def _atomic_idiom_set() -> tuple[str, ...]:
    merged: set[str] = set(canonical_lexicon.IDIOM_DRIFT_LEXICON.keys()) | {
        "东西",
        "所以",
        "自然",
        "君子",
        "马上",
        "左右",
        "无为",
        "万物",
        "天下",
        "中庸",
        "因果",
        "缘起",
    }
    return tuple(sorted(merged, key=lambda k: (-len(k), k)))


def split_compound(compound: str, sep: str = "之") -> tuple[str, ...]:
    """Attempt compositional split; raises `IdiomSplitError` (`E_IDIOM_SPLIT`) on atomic idioms."""
    norm_comp = norm0_wenli(compound).normalized
    for idiom in _atomic_idiom_set():
        if idiom == norm_comp or idiom in norm_comp:
            raise IdiomSplitError(
                f"E_IDIOM_SPLIT: `{compound}` contains calibrated atomic idiom `{idiom}`; "
                f"cannot force compositional split via `{sep}`"
            )
    if sep and sep in norm_comp:
        parts = tuple(p for p in norm_comp.split(sep) if p)
        if parts:
            return parts
    if len(norm_comp) >= 2:
        return tuple(norm_comp)
    return (norm_comp,)


@dataclass(frozen=True, slots=True)
class Lex0Scan:
    """Output of Stage 1 (`Lex_0`) unbypassable pre-scan and longest-match routing."""

    norm: NormalizedText
    idioms: tuple[str, ...]
    unmapped_tokens: tuple[str, ...]
    s3_triggers: tuple[str, ...]
    u_triggers: tuple[str, ...]
    time_support: canonical_lexicon.TimeSupport
    fw1_violation: bool
    dang_leaks: tuple[dict[str, Any], ...]
    chang_leaks: tuple[dict[str, Any], ...]
    has_constructive_or: bool
    entity_matches: tuple[tuple[str, str, int], ...]
    matched_frames: tuple[PredicateFrameSpec, ...]
    matched_steps: tuple[tuple[DynamicStepSpec, int], ...]
    frame_negations: tuple[tuple[str, bool], ...] = ()
    negated_s1_anchors: tuple[str, ...] = ()
    multi_fiber_resolutions: tuple[dict[str, Any], ...] = ()
    is_fa_conditional: bool = False

    def is_frame_negated(self, frame_id: str) -> bool:
        for fid, neg in self.frame_negations:
            if fid == frame_id:
                return neg
        return False


def _mask_negation_idioms(norm_text: str) -> str:
    masked = norm_text
    for idiom in sorted(_NEGATION_FIXED_IDIOMS, key=lambda k: (-len(k), k)):
        masked = masked.replace(idiom, "□" * len(idiom))
    return masked


def _is_locally_negated(neg_masked: str, pos: int) -> bool:
    """Return True if trigger at `pos` is under odd local negation prefix (`不/非/莫/无/未/弗`)."""
    if pos <= 0 or pos > len(neg_masked):
        return False
    neg_count = 0
    cursor = pos - 1
    if cursor >= 0 and neg_masked[cursor] in _NEGATION_MODALS:
        if cursor - 1 >= 0 and neg_masked[cursor - 1] in _NEGATION_PREFIXES:
            cursor -= 1
    while cursor >= 0 and neg_masked[cursor] in _NEGATION_PREFIXES:
        neg_count += 1
        cursor -= 1
    return (neg_count % 2) == 1


def _find_all_positions(text: str, sub: str) -> tuple[int, ...]:
    if not sub:
        return ()
    out: list[int] = []
    start = 0
    while True:
        idx = text.find(sub, start)
        if idx == -1:
            break
        out.append(idx)
        start = idx + len(sub)
    return tuple(out)


def _detect_frame_negation(neg_masked: str, frame: PredicateFrameSpec) -> bool:
    """Detect scoped local negation on a predicate frame's outcome (or action) trigger."""
    outcome_text = neg_masked.replace("稳当", "□□") if frame.frame_id == "frame.anchor_stability" else neg_masked
    outcome_positions: list[int] = []
    for trig in frame.outcome_triggers:
        outcome_positions.extend(_find_all_positions(outcome_text, trig))
    if outcome_positions:
        return any(_is_locally_negated(outcome_text, p) for p in outcome_positions)
    action_positions: list[int] = []
    for trig in frame.action_triggers:
        action_positions.extend(_find_all_positions(neg_masked, trig))
    return any(_is_locally_negated(neg_masked, p) for p in action_positions)


def _detect_classical_s1_negations(norm_text: str, neg_masked: str) -> tuple[str, ...]:
    """Detect scoped local negation on classical `S1` anchor clauses."""
    negated: list[str] = []

    # 1. `天行健`: `非天行健`, `不天行健`, ..., OR internal `天行不健`, `天行非健`, ...
    txj_neg = any(_is_locally_negated(neg_masked, p) for p in _find_all_positions(neg_masked, "天行健"))
    if not txj_neg:
        txj_neg = any(f"天行{neg}健" in neg_masked for neg in _NEGATION_PREFIXES)
    if txj_neg:
        negated.append("天行健")

    # 2. `道可道`: `非道可道`, `道不可道`, ... (fixed idiom `非常道` already masked)
    dkd_neg = any(_is_locally_negated(neg_masked, p) for p in _find_all_positions(neg_masked, "道可道"))
    if not dkd_neg:
        dkd_neg = any(f"道{neg}可道" in neg_masked for neg in _NEGATION_PREFIXES)
    if dkd_neg:
        negated.append("道可道")

    # 3. `和而不同`: `非和而不同`, `不和而不同`, ... (`不同` inside fixed idiom already masked)
    hebt_neg = any(_is_locally_negated(neg_masked, p) for p in _find_all_positions(norm_text, "和而不同"))
    if hebt_neg:
        negated.append("和而不同")

    return tuple(negated)


def _extract_time_support(norm_text: str) -> canonical_lexicon.TimeSupport:
    support = canonical_lexicon.TimeSupport.empty()
    for atom_str, words in canonical_lexicon.TEMPORAL_CLAUSE_MARKERS:
        atom = canonical_lexicon.TimeAtom.parse(atom_str)
        if atom is None:
            continue
        if any(w in norm_text for w in words):
            support = support.join(canonical_lexicon.TimeSupport.singleton(atom))
    # Explicit empirical/eternal boundary glyphs from `spec/wen_atoms.json`
    if any(ch in norm_text for ch in ("已", "既", "曾", "验", "测")):
        support = support.join(canonical_lexicon.TimeSupport.singleton(canonical_lexicon.TimeAtom.JI))
    if any(ch in norm_text for ch in ("永", "恒")):
        support = support.join(canonical_lexicon.TimeSupport.singleton(canonical_lexicon.TimeAtom.DAO))
    return support


def _detect_bare_homographs(norm_text: str) -> tuple[tuple[dict[str, Any], ...], tuple[dict[str, Any], ...]]:
    masked = norm_text
    for w in sorted((*canonical_lexicon.DANG_SAFE_WORDS, *_EXTRA_DANG_EXCLUSIONS), key=lambda k: (-len(k), k)):
        masked = masked.replace(w, " ")
    if "既欲" in norm_text:
        masked = masked.replace("当", " ")
    elif "当" in masked and "则" in norm_text and "应当" not in norm_text:
        masked = masked.replace("当", " ")
    raw_leaks = canonical_lexicon.detect_bare_homograph_leaks(masked)
    dang_leaks = tuple(lk for lk in raw_leaks if lk.get("token") == "当")
    # Mask safe compounds (`非常`, `常态`, `常规`, `正常`, `日常`, `非常道`, `非常名`) before checking bare `常`
    chang_surface = norm_text
    for w in sorted(
        (*canonical_lexicon.CHANG_SAFE_WORDS, *_EXTRA_CHANG_EXCLUSIONS, "非常道", "非常名"),
        key=lambda k: (-len(k), k),
    ):
        chang_surface = chang_surface.replace(w, " ")
    if "既欲" in norm_text and "常守" in norm_text:
        chang_surface = chang_surface.replace("常", " ")
    chang_leaks = tuple(
        lk
        for lk in canonical_lexicon.detect_bare_homograph_leaks(chang_surface)
        if lk.get("token") == "常"
    )
    return dang_leaks, chang_leaks


def _has_agent_prefixed_char(text: str, target_ch: str) -> bool:
    """Return True when ``target_ch`` is preceded by an agent/entity and followed by a verb/state."""
    delims = "，。；！？、：:,. \t\n"
    for idx, ch in enumerate(text):
        if ch != target_ch:
            continue
        if idx > 0 and idx + 1 < len(text):
            prev_ch = text[idx - 1]
            nxt_ch = text[idx + 1]
            if prev_ch not in delims and nxt_ch not in delims:
                return True
    return False


def _scan_multi_fiber_contexts(
    norm_text: str,
    *,
    has_s3_multi: bool,
) -> tuple[bool, tuple[dict[str, Any], ...], tuple[str, ...]]:
    """Resolve context-aware multi-fiber operators (`S1`/`S2`/`法`/`S3`) and mask safe spans."""
    resolutions: list[dict[str, Any]] = []
    unconditioned_s3: list[str] = []

    is_fa = "既欲" in norm_text or (
        "欲" in norm_text
        and "则" in norm_text
        and any(op in norm_text for op in ("宜", "应", "当", "勿", "莫"))
    )
    if is_fa:
        resolutions.append({
            "glyph": "既欲",
            "fiber_layer": "法",
            "stratum": "S1",
            "pattern": "explicit_val_conditional",
            "explicit_val_given": True,
        })

    for pat, label in _S1_DANG_SAFE_CONCEPTS:
        if pat in norm_text:
            resolutions.append({
                "glyph": "当",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": pat,
                "label": label,
            })

    if "当" in norm_text and "则" in norm_text and not is_fa and "应当" not in norm_text:
        resolutions.append({
            "glyph": "当",
            "fiber_layer": "S1",
            "stratum": "S1",
            "pattern": "当…则…",
            "label": "当@即(条件)",
        })

    for pat, label in _S1_CHANG_SAFE_CONCEPTS:
        if pat in norm_text:
            layer = "S2" if pat in ("常态", "常规", "日常", "通常", "经常", "常见", "常用", "常@频") else "S1"
            resolutions.append({
                "glyph": "常",
                "fiber_layer": layer,
                "stratum": layer,
                "pattern": pat,
                "label": label,
            })

    # Mask S1/S2/法 spans before scanning for unconditioned normative `应`/`宜`/`勿`
    masked = norm_text
    for span in sorted(_S3_SAFE_COMPOUND_SPANS, key=lambda k: (-len(k), k)):
        masked = masked.replace(span, " " * len(span))
    for span in sorted((*_YU_PROSPECTIVE_SPANS, *_GAN_DYNAMICAL_SPANS, *_MO_S1_SPANS), key=lambda k: (-len(k), k)):
        if span in norm_text and not has_s3_multi:
            masked = masked.replace(span, " " * len(span))

    # Dynamical `欲`: `甲欲X` or `欲坠`/`欲断`/etc. (when not shadowed by explicit S3 multi-char trigger)
    if "欲" in norm_text:
        if is_fa:
            resolutions.append({
                "glyph": "欲",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V",
                "label": "法显式Val前件",
            })
        elif not has_s3_multi and (
            any(sp in norm_text for sp in _YU_PROSPECTIVE_SPANS)
            or _has_agent_prefixed_char(norm_text, "欲")
        ):
            resolutions.append({
                "glyph": "欲",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": "agent_desire_or_tendency",
                "label": "主体趋向/动力学趋态(S1)",
            })
            masked = masked.replace("欲", " ")

    # Risk-threshold `敢`: `知危而敢行` / `甲敢行` / `虽危亦敢行`
    if "敢" in norm_text:
        if is_fa:
            resolutions.append({
                "glyph": "敢",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V_虽危亦敢行",
                "label": "法条件敢行策略",
            })
        elif not has_s3_multi and (
            any(sp in norm_text for sp in _GAN_DYNAMICAL_SPANS)
            or _has_agent_prefixed_char(norm_text, "敢")
        ):
            resolutions.append({
                "glyph": "敢",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": "risk_threshold_action",
                "label": "知险越阈行动(S1)",
            })
            masked = masked.replace("敢", " ")

    # Causal response `应`: `因果相应` / `相应` / `应对` / `适应` / `应之`
    if "应" in norm_text:
        s1_ying = tuple(
            sp for sp in ("因果相应", "相应", "应对", "适应", "应之", "反应", "感应", "对应", "应用", "效应", "供应")
            if sp in norm_text
        )
        if s1_ying:
            resolutions.append({
                "glyph": "应",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": s1_ying[0],
                "label": "因果耦合响应(S1)",
            })
        elif is_fa:
            resolutions.append({
                "glyph": "应",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V，应A",
                "label": "法条件响应策略",
            })
        elif "应" in masked and "应当" not in norm_text and "应该" not in norm_text and "当@应" not in norm_text:
            unconditioned_s3.append("应")

    # Structural fit `宜`: `器宜其境` / `相宜` / `适宜`
    if "宜" in norm_text:
        s1_yi = tuple(sp for sp in ("器宜其境", "相宜", "适宜") if sp in norm_text)
        if s1_yi:
            resolutions.append({
                "glyph": "宜",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": s1_yi[0],
                "label": "器境适配(S1)",
            })
        elif is_fa:
            resolutions.append({
                "glyph": "宜",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V，宜A",
                "label": "法条件合宜策略",
            })
        elif "宜" in masked:
            unconditioned_s3.append("宜")

    # Inhibitory `勿`: `勿使X` or `既欲V，宜A勿B`
    if "勿" in norm_text:
        if is_fa:
            resolutions.append({
                "glyph": "勿",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V，勿B",
                "label": "法条件禁止约束",
            })
        elif "勿使" in norm_text:
            resolutions.append({
                "glyph": "勿",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": "勿使",
                "label": "动力学阻断(S1)",
            })
        elif "勿" in masked:
            unconditioned_s3.append("勿")

    # Universal negation `莫`: `莫不` / `莫能` / `莫非` / `莫之`
    if "莫" in norm_text:
        s1_mo = tuple(sp for sp in _MO_S1_SPANS if sp in norm_text)
        if s1_mo:
            resolutions.append({
                "glyph": "莫",
                "fiber_layer": "S1",
                "stratum": "S1",
                "pattern": s1_mo[0],
                "label": "全称否定(K1.NoExists, S1)",
            })
        elif is_fa:
            resolutions.append({
                "glyph": "莫",
                "fiber_layer": "法",
                "stratum": "S1",
                "pattern": "既欲V，莫为B",
                "label": "法条件避行",
            })

    return is_fa, tuple(resolutions), tuple(unconditioned_s3)


def lex0_wenli(text: str, tree: NamingTree) -> Lex0Scan:
    """Stage 1 (`Lex_0`): longest-match routing + Rule-2 `如` + unbypassable `S3/U` + `FW1` pre-scan."""
    norm = norm0_wenli(text)
    s = norm.normalized

    # Longest-match atomic idioms
    idioms: list[str] = []
    i = 0
    idiom_list = _atomic_idiom_set()
    while i < len(s):
        hit: str | None = None
        for idm in idiom_list:
            if s.startswith(idm, i):
                hit = idm
                break
        if hit is not None:
            if hit not in idioms:
                idioms.append(hit)
            i += len(hit)
        else:
            i += 1

    # Rule 2 `unmapped_yet` (`如`)
    unmapped = tuple(g for g in sorted(canonical_lexicon.UNMAPPED_YET_GLYPHS) if g in s)

    # Global unbypassable `S3` normative pre-scan (FW2, `独 ⊭`, `lean_anchors == ()`)
    s3_hits: list[str] = []
    if "[S3]" in text or "【S3】" in text:
        s3_hits.append("[S3]")
    for tok in _S3_MULTI_CHAR_TRIGGERS:
        if tok in s and tok not in s3_hits:
            s3_hits.append(tok)
    has_s3_multi = bool(s3_hits)

    # Span-masked single-char `S3` scan (`愿`, `义`, `仁` — `欲/敢/应/宜/勿` removed from blind triggers)
    masked_s3 = s
    for span in sorted(_S3_SAFE_COMPOUND_SPANS, key=lambda k: (-len(k), k)):
        masked_s3 = masked_s3.replace(span, " " * len(span))
    for ch in _S3_SINGLE_CHAR_TRIGGERS:
        if ch in masked_s3 and ch not in s3_hits:
            s3_hits.append(ch)

    is_fa_conditional, multi_fiber_resolutions, uncond_s3 = _scan_multi_fiber_contexts(
        s,
        has_s3_multi=has_s3_multi or bool(s3_hits),
    )
    for tok in uncond_s3:
        if tok not in s3_hits:
            s3_hits.append(tok)

    # Global unbypassable `U` isolated reading pre-scan (`lean_anchors == ()`)
    u_hits: list[str] = []
    if "[U]" in text or "【U】" in text:
        u_hits.append("[U]")
    if "读" in s:
        u_hits.append("读")

    time_support = _extract_time_support(s)
    fw1_violation = time_support.fw1_past_to_eternal_mix()
    dang_leaks, chang_leaks = _detect_bare_homographs(s)
    has_constructive_or = "或" in s

    entity_matches = tree.scan_entity_matches(s)

    matched_frames: list[PredicateFrameSpec] = []
    for frame in tree.predicate_frames:
        has_action = any(t in s for t in frame.action_triggers)
        has_outcome = any(t in s for t in frame.outcome_triggers)
        if has_action or has_outcome:
            # Avoid triggering `frame.anchor_stability` from safe word `稳当` alone
            if frame.frame_id == "frame.anchor_stability" and not has_action:
                cleaned_wen = s.replace("稳当", "")
                if not any(t in cleaned_wen for t in frame.outcome_triggers):
                    continue
            matched_frames.append(frame)

    matched_steps: list[tuple[DynamicStepSpec, int]] = []
    for step in tree.dynamic_steps:
        best_idx: int | None = None
        for trig in step.triggers:
            idx = s.find(trig)
            if idx != -1 and (best_idx is None or idx < best_idx):
                best_idx = idx
        if best_idx is not None:
            matched_steps.append((step, best_idx))

    neg_masked = _mask_negation_idioms(s)
    frame_negations = tuple((frame.frame_id, _detect_frame_negation(neg_masked, frame)) for frame in matched_frames)
    negated_s1_anchors = _detect_classical_s1_negations(s, neg_masked)

    return Lex0Scan(
        norm=norm,
        idioms=tuple(idioms),
        unmapped_tokens=unmapped,
        s3_triggers=tuple(s3_hits),
        u_triggers=tuple(u_hits),
        time_support=time_support,
        fw1_violation=fw1_violation,
        dang_leaks=dang_leaks,
        chang_leaks=chang_leaks,
        has_constructive_or=has_constructive_or,
        entity_matches=entity_matches,
        matched_frames=tuple(matched_frames),
        matched_steps=tuple(matched_steps),
        frame_negations=frame_negations,
        negated_s1_anchors=negated_s1_anchors,
        multi_fiber_resolutions=multi_fiber_resolutions,
        is_fa_conditional=is_fa_conditional,
    )


# ---------------------------------------------------------------------------
# Locked Public Verdict Dataclass
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WenLiVerdict:
    """Locked public evaluation verdict shared with Open Mirror (`tools/non_sovereign_mirror`)."""

    status: str  # "定" | "略" | "缺" | "⊥" | "退"
    epistemic_l1: str  # "定" | "略" | "缺"
    verdict_kind: str  # "DingV" | "LueV" | "QueV" | "EmptyV" | "FalseV" | "StepRetired"
    mode_base: str  # "li" | "yan" | "yuan" | "du"
    mode_level: int
    surface_summary: str
    inner_trace: list[str]
    debts: list[dict[str, Any]]
    unmapped_tokens: list[str]
    bridge_audit: dict[str, Any]
    sealable_to_dcert: bool
    summary_zh: str

    def __post_init__(self) -> None:
        if self.status not in ("定", "略", "缺", "⊥", "退"):
            raise WenLiKernelError(f"Invalid WenLiVerdict.status: {self.status!r}")
        if self.epistemic_l1 not in ("定", "略", "缺"):
            raise WenLiKernelError(f"Invalid WenLiVerdict.epistemic_l1: {self.epistemic_l1!r}")
        if self.verdict_kind not in ("DingV", "LueV", "QueV", "EmptyV", "FalseV", "StepRetired"):
            raise WenLiKernelError(f"Invalid WenLiVerdict.verdict_kind: {self.verdict_kind!r}")
        if self.mode_base not in ("li", "yan", "yuan", "du"):
            raise WenLiKernelError(f"Invalid WenLiVerdict.mode_base: {self.mode_base!r}")
        _reject_float_recursive(self.debts, "WenLiVerdict.debts")
        _reject_float_recursive(self.bridge_audit, "WenLiVerdict.bridge_audit")

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "epistemic_l1": self.epistemic_l1,
            "verdict_kind": self.verdict_kind,
            "mode_base": self.mode_base,
            "mode_level": self.mode_level,
            "surface_summary": self.surface_summary,
            "inner_trace": list(self.inner_trace),
            "debts": list(self.debts),
            "unmapped_tokens": list(self.unmapped_tokens),
            "bridge_audit": dict(self.bridge_audit),
            "sealable_to_dcert": self.sealable_to_dcert,
            "summary_zh": self.summary_zh,
        }


# ---------------------------------------------------------------------------
# Compositional Entity & Frame Adjudication via `refinement.py`
# ---------------------------------------------------------------------------


def _resolve_probe_value(
    split_spec: Mapping[str, Any],
    node_id: str,
    probe_overrides: Mapping[str, str] | None,
) -> str | None:
    if not probe_overrides:
        return None
    candidate_keys = [
        str(split_spec.get("probe_slot", "")),
        node_id,
        *(str(a) for a in split_spec.get("probe_aliases", ())),
    ]
    for key in candidate_keys:
        if key and key in probe_overrides:
            return str(probe_overrides[key])
    return None


def _evaluate_surface_inner_split(
    node: CalibratedNode,
    frame: PredicateFrameSpec | None,
    probe_overrides: Mapping[str, str] | None,
    *,
    negated: bool = False,
) -> tuple[VerdictKind, dict[str, Any], list[dict[str, Any]], list[str]]:
    """Run `refinement.SituationModel` + `analyze_tri_partition` on a `表≠里` split node."""
    split_spec = node.surface_inner_split
    if split_spec is None:
        return VerdictKind.DING_V, {}, [], []

    surf_props = dict(split_spec["surface_properties"])
    inner_props = dict(split_spec["inner_properties"])
    probe_slot = str(split_spec["probe_slot"])

    def _outcome_for(props: Mapping[str, Any]) -> str:
        if frame is None:
            return str(props.get(probe_slot, "unknown"))
        ok = all(props.get(k) == v for k, v in frame.required_properties.items())
        if negated:
            ok = not ok
        return "SATISFIED" if ok else "FALSIFIED"

    w_surf = refinement.SituationWorld(
        world_id=str(split_spec["surface_world_id"]),
        state=surf_props,
        outcome=_outcome_for(surf_props),
    )
    w_inner = refinement.SituationWorld(
        world_id=str(split_spec["inner_world_id"]),
        state=inner_props,
        outcome=_outcome_for(inner_props),
    )
    sit_model = refinement.SituationModel(
        situation_id=f"境:表里核实({node.node_id})",
        domain="wenli_surface_inner",
        worlds=(w_surf, w_inner),
    )

    probe_val = _resolve_probe_value(split_spec, node.node_id, probe_overrides)
    if probe_val is None:
        clause = refinement.ClauseSpec(
            clause_id=f"surface_view:{node.node_id}",
            raw_text=node.node_id,
            condition=refinement.SituationCondition.top(label=f"表:{node.node_id}"),
            required_slots=(probe_slot,),
        )
        expr = refinement.ComposedExpression(
            expr_id=f"split:{node.node_id}",
            raw_text=node.node_id,
            clauses=(clause,),
        )
        tri = refinement.analyze_tri_partition(expr, sit_model)
        debt = {
            "slot": f"probe:{node.node_id}.里",
            "probe_slot": probe_slot,
            "kind": "surface_inner_split",
            "stratum": "S2",
            "fiber_status": tri.fiber_analysis.status.value,
            "question_zh": str(split_spec["question_zh"]),
            "constraint": f"表({split_spec['surface_label']}) ≠ 里({split_spec['inner_label']})",
        }
        trace = [
            f"境[表≠里]: {node.node_id} 在粗表象({split_spec['surface_label']})与里质({split_spec['inner_label']})间产生 FiberSplit",
            f"衡[QueV]: {tri.fiber_analysis.status.value} -> 需经 探({probe_slot}) 细化 View",
        ]
        return VerdictKind.QUE_V, {}, [debt], trace

    confirm_vals = set(str(x) for x in split_spec.get("confirm_values", ()))
    refute_vals = set(str(x) for x in split_spec.get("refute_values", ()))
    if probe_val in confirm_vals:
        resolved_props = inner_props
        cond = refinement.SituationCondition.eq(probe_slot, inner_props[probe_slot])
        trace = [
            f"探[View细化]: {node.node_id} 经探核实 {probe_slot}={probe_val} -> 落入 {split_spec['inner_label']}",
        ]
    elif probe_val in refute_vals:
        resolved_props = surf_props
        cond = refinement.SituationCondition.eq(probe_slot, surf_props[probe_slot])
        trace = [
            f"探[View细化]: {node.node_id} 经探核实 {probe_slot}={probe_val} -> 落入 {split_spec['surface_label']}",
        ]
    else:
        return (
            VerdictKind.QUE_V,
            {},
            [
                {
                    "slot": f"probe:{node.node_id}.里",
                    "probe_slot": probe_slot,
                    "kind": "surface_inner_split",
                    "stratum": "S2",
                    "constraint": f"unrecognized probe value {probe_val!r}",
                    "question_zh": str(split_spec["question_zh"]),
                }
            ],
            [f"探[未决]: 探针值 {probe_val!r} 未匹配已知里质候选项"],
        )

    fiber = sit_model.check_fiber(cond)
    trace.append(f"衡[探后]: {fiber.status.value} ({fiber.detail})")
    return VerdictKind.DING_V, resolved_props, [], trace


def _props_to_condition(props: Mapping[str, Any], label: str) -> refinement.SituationCondition:
    cond = refinement.SituationCondition.top(label=label)
    for k, v in props.items():
        cond = cond.meet(refinement.SituationCondition.eq(k, v))
    return cond


def _build_node_state(
    node: StructNode | CalibratedNode,
    tree: NamingTree,
    *,
    context_horizon: str | None,
    probe_overrides: Mapping[str, str] | None,
    frame: PredicateFrameSpec | None,
    frame_negated: bool = False,
    matched_steps: Sequence[tuple[DynamicStepSpec, int]],
    norm_text: str,
) -> dict[str, Any]:
    """Assemble S1 `StructEdge` + S2 `CalibratedEdge` + L2b dynamic ledger state for one entity."""
    nid = node.node_id
    s1_ancestors = tree.struct_ancestors(nid)
    s1_props = tree.struct_properties(nid)
    s2_props: dict[str, Any] = {}
    effective_props: dict[str, Any] = dict(s1_props)
    cal_audit: list[dict[str, Any]] = []
    s2_refinements: list[dict[str, Any]] = []
    retired: list[RetiredWitness] = []
    debts: list[dict[str, Any]] = []
    trace: list[str] = []
    witnesses: list[GroundedWitness] = []
    used_s2 = False
    horizon_verdict_cap: VerdictKind | None = None
    split_unresolved = False

    if s1_ancestors:
        trace.append(f"StructEdge[S1]: {nid} -> {', '.join(s1_ancestors)}")
    for k, v in sorted(s1_props.items()):
        witnesses.append(GroundedWitness(f"{k}({nid})={v}", f"StructEdge:{nid}", (), "S1"))

    if isinstance(node, CalibratedNode):
        # 1. Surface/Inner split (`表≠里`, e.g. `石雕鸟`)
        if node.surface_inner_split is not None:
            split_kind, resolved_props, split_debts, split_trace = _evaluate_surface_inner_split(
                node, frame, probe_overrides, negated=frame_negated
            )
            trace.extend(split_trace)
            debts.extend(split_debts)
            if split_kind is VerdictKind.QUE_V:
                split_unresolved = True
            else:
                s2_props.update(resolved_props)
                effective_props.update(resolved_props)

        # 2. `CalibratedEdge [S2]` evaluation with `ScopeGuard` horizon checks
        for cedge in node.calibrated_edges:
            if cedge.retired_by_step is not None:
                cal_audit.append(cedge.audit_record(active=False, invalidated_reason=f"retired_by:{cedge.retired_by_step}"))
                used_s2 = True
                continue

            if cedge.refines_edge is not None:
                used_s2 = True
                cal_audit.append(cedge.audit_record(active=True))
                s2_refinements.append({
                    "edge_id": cedge.edge_id,
                    "refined_edge": cedge.refines_edge,
                    "split_into": list(cedge.split_into),
                    "s1_mutated": False,
                    "horizon_scope": cedge.horizon_guard.get("scope", ""),
                })
                for k, v in cedge.counterexample_properties.items():
                    s2_props[k] = v
                    effective_props[k] = v
                    witnesses.append(GroundedWitness(f"{k}({nid})={v}", f"CalibratedEdge:{cedge.edge_id}", (), "S2"))
                trace.append(
                    f"验[S2细化]: {nid} 裂开 {cedge.refines_edge} 为 {' / '.join(cedge.split_into)} (S1零改动)"
                )
                horizon_verdict_cap = VerdictKind.LUE_V
                continue

            # Probe-gated CalibratedEdge (e.g. `石雕鸟` requires `inner_material` probe)
            req_probe = cedge.horizon_guard.get("requires_probe")
            if req_probe and split_unresolved:
                cal_audit.append(cedge.audit_record(active=False, invalidated_reason=f"awaiting_probe:{req_probe}"))
                used_s2 = True
                continue

            if cedge.horizon_is_invalidated(context_horizon):
                reason = f"SITUATION_SHIFT: context_horizon={context_horizon!r} invalidates {cedge.horizon_guard.get('scope')}"
                cal_audit.append(cedge.audit_record(active=False, invalidated_reason=reason))
                used_s2 = True
                debts.append({
                    "slot": f"horizon:{cedge.edge_id}",
                    "kind": "horizon_shift_invalidation",
                    "stratum": "S2",
                    "constraint": reason,
                })
                trace.append(f"境[移境退缺]: {cedge.edge_id} 在境 {context_horizon!r} 下 LueV 失效 -> 缺")
                continue

            used_s2 = True
            cal_audit.append(cedge.audit_record(active=True))
            target_props = tree.struct_properties(cedge.target)
            for k, v in target_props.items():
                if k not in s1_props and k not in s2_props:
                    s2_props[k] = v
                    effective_props[k] = v
                    witnesses.append(GroundedWitness(f"{k}({nid})={v}", f"CalibratedEdge:{cedge.edge_id}", (), "S2"))
            in_scope = str(cedge.horizon_guard.get("in_scope_verdict", "LueV"))
            if in_scope == "LueV":
                horizon_verdict_cap = VerdictKind.LUE_V
            elif in_scope == "DingV" and horizon_verdict_cap is None:
                horizon_verdict_cap = VerdictKind.DING_V
            trace.append(
                f"CalibratedEdge[S2]: {nid} -> {cedge.target} (LueV({cedge.horizon_guard.get('scope')}), sha={cedge.provenance_sha256[:12]})"
            )

        # 3. Intrinsic retired steps on the 3-tier node (e.g. `折翼鸟`)
        for rstep in node.retired_steps:
            step_id = str(rstep["step_id"])
            prop_name = str(rstep["retired_property"])
            prior_val = rstep["prior_value"]
            post_val = rstep["post_value"]
            cascades = tuple(str(c) for c in rstep.get("footprint_cascades", ()))
            fp = Footprint(step_id=step_id, retired_property=prop_name, cascaded_slots=cascades)
            retired.append(
                RetiredWitness(
                    step_id=step_id,
                    entity=nid,
                    prior_condition=f"{prop_name}({nid})={prior_val}",
                    post_condition=f"{prop_name}({nid})={post_val}",
                    footprint=fp,
                )
            )
            effective_props[prop_name] = post_val
            if "airborne_motion" in cascades:
                effective_props["airborne_motion"] = False
            witnesses.append(GroundedWitness(f"{prop_name}({nid})={post_val}", step_id, (), "S1"))
            trace.append(
                f"迭[迁_步·退]: {step_id} 收回 {prop_name}={prior_val} (Footprint={', '.join(cascades)})，保留 S1({', '.join(s1_ancestors)})"
            )

    # 4. External dynamic step operators in the passage (e.g. `索断`, `断铁索`, `折翼`)
    intrinsic_step_ids = {str(rstep["step_id"]) for rstep in (node.retired_steps if isinstance(node, CalibratedNode) else ())}
    external_step_positions: list[int] = []
    post_step_contradiction = False
    step_consequence_hit = False
    for step_spec, step_idx in matched_steps:
        if nid not in step_spec.target_nodes:
            continue
        if step_spec.step_id in intrinsic_step_ids:
            # Already retired intrinsically by the 3-tier node (e.g. `折翼鸟`); do not double-retire
            if any(ct in norm_text for ct in step_spec.consequence_triggers):
                step_consequence_hit = True
            continue
        external_step_positions.append(step_idx)
        prop_name = step_spec.retired_property
        had_prior = effective_props.get(prop_name) == step_spec.prior_value
        if had_prior:
            fp = Footprint(
                step_id=step_spec.step_id,
                retired_property=prop_name,
                cascaded_slots=step_spec.footprint_cascades,
            )
            retired.append(
                RetiredWitness(
                    step_id=step_spec.step_id,
                    entity=nid,
                    prior_condition=f"{prop_name}({nid})={step_spec.prior_value}",
                    post_condition=f"{prop_name}({nid})={step_spec.post_properties.get(prop_name)}",
                    footprint=fp,
                )
            )
            for k, v in step_spec.post_properties.items():
                effective_props[k] = v
                witnesses.append(GroundedWitness(f"{k}({nid})={v}", step_spec.step_id, (), "S1"))
            trace.append(
                f"迭[迁_步·退]: {step_spec.step_id} 沿 Footprint({', '.join(step_spec.footprint_cascades)}) 收回 {prop_name}({nid})={step_spec.prior_value}，无静态假 ⊥"
            )
        else:
            for k, v in step_spec.post_properties.items():
                effective_props[k] = v
            debts.append({
                "slot": f"{prop_name}({nid})={step_spec.prior_value}",
                "kind": "missing_prior_witness",
                "stratum": "S1",
                "constraint": f"{step_spec.step_id} requires prior {prop_name}={step_spec.prior_value}",
            })
            trace.append(f"迭[缺前态]: {step_spec.step_id} 缺少前态见证 {prop_name}({nid})={step_spec.prior_value}")

        if any(ct in norm_text for ct in step_spec.consequence_triggers):
            step_consequence_hit = True
            parent_cond = f"{prop_name}({nid})={step_spec.post_properties.get(prop_name)}"
            witnesses.append(
                GroundedWitness(step_spec.consequence_label, step_spec.step_id, (parent_cond,), "S1")
            )
            trace.append(f"迭[迁后导果]: {step_spec.step_id} ⇒ {step_spec.consequence_label}")

        # Check whether an unnegated contradictory outcome trigger appears AFTER the step trigger
        neg_masked = _mask_negation_idioms(norm_text)
        for ctrig in step_spec.post_contradiction_triggers:
            last_pos = norm_text.rfind(ctrig)
            if last_pos != -1 and last_pos > step_idx and not _is_locally_negated(neg_masked, last_pos):
                post_step_contradiction = True
                trace.append(f"衡[迁后矛盾]: {step_spec.step_id} 之后仍断言 `{ctrig}` 与迁后态冲突 -> FalseV(⊥)")

    return {
        "node_id": nid,
        "s1_ancestors": s1_ancestors,
        "s1_props": s1_props,
        "s2_props": s2_props,
        "effective_props": effective_props,
        "cal_audit": cal_audit,
        "s2_refinements": s2_refinements,
        "retired": retired,
        "debts": debts,
        "trace": trace,
        "witnesses": witnesses,
        "used_s2": used_s2,
        "horizon_verdict_cap": horizon_verdict_cap,
        "split_unresolved": split_unresolved,
        "external_step_positions": external_step_positions,
        "post_step_contradiction": post_step_contradiction,
        "step_consequence_hit": step_consequence_hit,
    }


def _adjudicate_frame_against_node(
    frame: PredicateFrameSpec,
    node_state: Mapping[str, Any],
    *,
    negated: bool = False,
) -> tuple[VerdictKind, list[dict[str, Any]], list[str], list[GroundedWitness]]:
    """Use `refinement.SituationCondition.meet` to adjudicate `frame` (or `¬frame`) on `node_state`."""
    nid = str(node_state["node_id"])
    eff_props: dict[str, Any] = dict(node_state["effective_props"])
    req_cond = frame.to_situation_condition()
    eff_cond = _props_to_condition(eff_props, label=f"entity:{nid}")
    met = eff_cond.meet(req_cond)

    if node_state["split_unresolved"]:
        return VerdictKind.QUE_V, [], [], []

    if eff_cond.is_bottom:
        trace = [f"衡[EmptyV]: {nid} 上下文自身过约束空纤 -> EmptyV(⊥) ({eff_cond.conflict_reason})"]
        return VerdictKind.EMPTY_V, [], trace, []

    if met.is_bottom:
        mismatches = [
            f"{k}({nid})={eff_props[k]} vs req:{v}"
            for k, v in frame.required_properties.items()
            if k in eff_props and eff_props[k] != v
        ]
        if negated:
            if not mismatches:
                trace = [f"衡[EmptyV]: {nid} 对否定帧 ¬({frame.zh_label}) 遇空纤 -> EmptyV(⊥) ({met.conflict_reason})"]
                return VerdictKind.EMPTY_V, [], trace, []
            cap: VerdictKind | None = node_state["horizon_verdict_cap"]
            final_kind = cap if cap is not None else VerdictKind.DING_V
            parents = tuple(
                f"{k}({nid})={eff_props[k]}"
                for k, v in frame.required_properties.items()
                if k in eff_props and eff_props[k] != v
            )
            w = GroundedWitness(
                condition=f"¬{frame.frame_id}({nid})",
                origin=f"frame_negated_discharge:{frame.frame_id}",
                parents=parents,
                stratum="S2" if node_state["used_s2"] else "S1",
            )
            trace = [
                f"衡[{final_kind.value}]: {nid} 满足否定帧 ¬({frame.zh_label}) ({'; '.join(mismatches)})"
            ]
            return final_kind, [], trace, [w]
        kind = VerdictKind.FALSE_V if mismatches else VerdictKind.EMPTY_V
        trace = [
            f"衡[{kind.value}]: {nid} 对 {frame.zh_label} 判定 ⊥ ({'; '.join(mismatches) or met.conflict_reason})"
        ]
        return kind, [], trace, []

    missing = [k for k in frame.required_properties if k not in eff_props]
    if missing:
        debts = [
            {
                "slot": f"{k}({nid})",
                "kind": "missing_premise",
                "stratum": "S2" if node_state["used_s2"] else "S1",
                "constraint": f"required_by:{frame.frame_id} ({k}={frame.required_properties[k]})",
            }
            for k in missing
        ]
        trace = [f"衡[QueV]: {nid} 缺少 {frame.zh_label} 所需前提 {', '.join(missing)}"]
        return VerdictKind.QUE_V, debts, trace, []

    cap = node_state["horizon_verdict_cap"]
    if negated:
        if cap is VerdictKind.LUE_V:
            debts = [
                {
                    "slot": f"negated_scope:{frame.frame_id}({nid})",
                    "kind": "horizon_scope_conflict",
                    "stratum": "S2",
                    "constraint": f"negated {frame.frame_id} conflicts with S2 LueV default scope on {nid}",
                }
            ]
            trace = [
                f"衡[QueV]: {nid} 仅在 S2 默认境(略)下满足 {frame.zh_label}，否定断言需显式细化境 -> 缺"
            ]
            return VerdictKind.QUE_V, debts, trace, []
        parents = tuple(f"{k}({nid})={v}" for k, v in frame.required_properties.items())
        trace = [
            f"衡[FalseV]: {nid} 满足 {frame.zh_label} ({', '.join(parents)})，与否定断言 ¬({frame.zh_label}) 冲突 -> FalseV(⊥)"
        ]
        return VerdictKind.FALSE_V, [], trace, []

    final_kind = cap if cap is not None else VerdictKind.DING_V
    parents = tuple(f"{k}({nid})={v}" for k, v in frame.required_properties.items())
    w = GroundedWitness(
        condition=f"{frame.frame_id}({nid})",
        origin=f"frame_discharge:{frame.frame_id}",
        parents=parents,
        stratum="S2" if node_state["used_s2"] else "S1",
    )
    trace = [f"衡[{final_kind.value}]: {nid} 满足 {frame.zh_label} ({', '.join(parents)})"]
    return final_kind, [], trace, [w]


def _split_clauses_simple(text: str) -> tuple[str, ...]:
    parts: list[str] = []
    buf: list[str] = []
    for ch in text:
        if ch in "，。；！？、":
            chunk = "".join(buf).strip()
            if chunk:
                parts.append(chunk)
            buf = []
        else:
            buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return tuple(parts)


def _is_entity_frame_negated(
    norm_text: str,
    frame: PredicateFrameSpec,
    entity_surface: str,
    default_negated: bool,
) -> bool:
    clauses = _split_clauses_simple(norm_text)
    if len(clauses) <= 1:
        return default_negated
    for clause in clauses:
        if entity_surface not in clause:
            continue
        has_trig = any(t in clause for t in (*frame.action_triggers, *frame.outcome_triggers))
        if not has_trig:
            continue
        neg_clause = _mask_negation_idioms(clause)
        if _detect_frame_negation(neg_clause, frame):
            return True
        for trig in frame.action_triggers:
            for pos in _find_all_positions(neg_clause, trig):
                if pos > 0 and neg_clause[pos - 1] == "勿":
                    return True
        return False
    return default_negated


# ---------------------------------------------------------------------------
# Main Evaluator (`evaluate_wenli`)
# ---------------------------------------------------------------------------


def evaluate_wenli(
    text: str,
    *,
    context_horizon: str | None = None,
    probe_overrides: dict[str, str] | None = None,
    custom_tree_path: str | Path | None = None,
) -> WenLiVerdict:
    """Evaluate natural Classical/Modern Chinese text through the WenLi 4-law kernel."""
    if not isinstance(text, str):
        raise TypeError(f"evaluate_wenli expects str, got {type(text).__name__}")
    if probe_overrides is not None:
        _reject_float_recursive(probe_overrides, "probe_overrides")

    tree = load_naming_tree(str(custom_tree_path) if custom_tree_path is not None else None)
    scan = lex0_wenli(text, tree)
    s = scan.norm.normalized
    slot_report = slot_fiber_dispatch.dispatch_clause(text)
    slot_dispatches_payload: list[dict[str, Any]] = [h.to_dict() for h in slot_report.dispatches]
    resolved_ru_hits = [
        h
        for h in slot_report.dispatches
        if h.glyph == "如"
        and h.resolution_kind in ("slotted", "atomic_guard")
        and not h.rule2_empirical_boundary
    ]
    effective_unmapped: list[str] = [
        tok
        for tok in scan.unmapped_tokens
        if not (tok == "如" and resolved_ru_hits and not slot_report.unmapped_ru)
    ]

    mode = ModeBase.li(0)
    inner_trace: list[str] = []
    debts: list[dict[str, Any]] = []
    witnesses: list[GroundedWitness] = []
    retired_all: list[RetiredWitness] = []
    cal_audit_all: list[dict[str, Any]] = []
    s2_refinements_all: list[dict[str, Any]] = []
    meta_forks: list[MetaFork] = []
    candidate_kinds: list[VerdictKind] = []
    surface_parts: list[str] = []
    s3_items: list[str] = []
    u_items: list[str] = []
    used_s2 = False
    disjunction_kind: str | None = None
    formal_s1_schema: str | None = None
    struct_edge_chain: tuple[str, ...] = ()
    has_non_u_claim = False
    u_isolation_violation = False
    recognized_any = False

    if scan.norm.sense_filters:
        tags = ", ".join(f"{g}->{t}" for _, g, t in scan.norm.sense_filters)
        inner_trace.append(f"Norm_0[异体消歧]: {tags}")
    if scan.idioms:
        inner_trace.append(f"Lex_0[惯用语保护]: {', '.join(scan.idioms)}")

    # 1. Rule 2: `如` quarantined as `unmapped_yet` (`?op_如`), never erased,
    #    UNLESS every `如` resolved cleanly via formal orthogonal slots.
    if effective_unmapped:
        recognized_any = True
        for tok in effective_unmapped:
            debts.append({
                "slot": f"?op_{tok}",
                "kind": "unmapped_yet",
                "stratum": "S2",
                "constraint": f"Rule 2: `{tok}` preserved as unmapped_yet (依然未知)",
            })
        inner_trace.append(f"Lex_0[Rule 2]: 隔离未映射字 {', '.join(effective_unmapped)} 为 ?op_如（绝不猜测或删禁）")
        surface_parts.append(f"未映射:{','.join(effective_unmapped)}")
        candidate_kinds.append(VerdictKind.QUE_V)
    elif "如" in scan.unmapped_tokens and resolved_ru_hits:
        recognized_any = True
        has_non_u_claim = True
        for h in resolved_ru_hits:
            origin = h.lean_anchors[0] if h.lean_anchors else f"WenLi.{h.operator}"
            witnesses.append(GroundedWitness(f"SlotDispatch(如@{h.slot}:{h.sense_id})", origin, (), h.stratum))
            inner_trace.append(f"Lex_0[槽位消歧]: 如@{h.slot} -> {h.sense_id} ({h.operator})")
            surface_parts.append(f"如[{h.slot}]")
        candidate_kinds.append(VerdictKind.DING_V)

    # 2. Global unbypassable `S3` normative pre-scan (FW2, `独 ⊭`)
    if scan.s3_triggers:
        recognized_any = True
        has_non_u_claim = True
        mode = mode.join(ModeBase.yuan())
        for trig in scan.s3_triggers:
            s3_items.append(f"{trig}[S3:愿,lean_anchors=()]")
        debts.append({
            "slot": "?offer_S3",
            "kind": "normative_boundary",
            "stratum": "S3",
            "constraint": "独 ⊭: S1 动力学不可推出 S3 愿向 (lean_anchors == ())",
        })
        inner_trace.append(f"格[FW2·S3隔离]: 检出愿向词 {', '.join(scan.s3_triggers)} -> 独 ⊭ (lean_anchors=[])")
        surface_parts.append("愿向[S3]")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 3. Global unbypassable `U` isolated reading pre-scan (NEVER call `mode.join(ModeBase.du())`)
    if scan.u_triggers:
        recognized_any = True
        for trig in scan.u_triggers:
            u_items.append(f"{trig}[U:读,lean_anchors=()]")
        debts.append({
            "slot": "?reading_U",
            "kind": "isolated_reading",
            "stratum": "U",
            "constraint": "读[U] 隔离于 S1/S2/S3 (lean_anchors == ())",
        })
        inner_trace.append(f"格[U隔离]: 检出孤立解读 {', '.join(scan.u_triggers)} (lean_anchors=[])")
        surface_parts.append("解读[U]")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 4. FW1 (`验 ⊭`): finite empirical logs claiming eternal `永`/`恒` certificate
    if scan.fw1_violation:
        recognized_any = True
        has_non_u_claim = True
        mode = mode.join(ModeBase.yan())
        debts.append({
            "slot": "?fw1_eternal_cert",
            "kind": "fw1_finite_log_boundary",
            "stratum": "S2",
            "constraint": f"验 ⊭: {OVERALL_FW1_CERTIFICATION} (finite log cannot certify eternal target)",
        })
        inner_trace.append(
            f"格[FW1·验⊭]: 时态支撑 {scan.time_support.atoms()} 试图由有限观察推永恒证书 -> {OVERALL_FW1_CERTIFICATION}"
        )
        surface_parts.append("验⊭边界")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 5. Wall-4 homogeneous stratified diagonal (`道可道，非常道`)
    if "道可道" in scan.negated_s1_anchors:
        recognized_any = True
        has_non_u_claim = True
        debts.append({
            "slot": "?negated_anchor:道可道",
            "kind": "negated_s1_anchor",
            "stratum": "S1",
            "constraint": "scoped negation flips S1 classical anchor `道可道`; requires explicit refutation witness",
        })
        inner_trace.append("衡[否定锚点·QueV]: 经典 S1 锚点 `道可道` 遭局域否定，拒绝封存 -> 缺")
        surface_parts.append("否定锚点:道可道")
        candidate_kinds.append(VerdictKind.QUE_V)
    elif "道可道" in s and "非常道" in s:
        recognized_any = True
        has_non_u_claim = True
        li1 = ModeBase.li(1)
        li1.check_strict_quote(0)
        mode = mode.join(li1)
        formal_s1_schema = "wall4_diagonal"
        witnesses.append(GroundedWitness("StrictQuote(0<1)", "WenLi.StrictQuote", (), "S1"))
        witnesses.append(
            GroundedWitness(
                "DiagonalGap(称[1](道₀) ≠ 迭_Gfp(道))",
                "WenLi.ge_diagonal_po_ge",
                ("StrictQuote(0<1)",),
                "S1",
            )
        )
        inner_trace.append("格[Wall-4·S1@1]: 道可道，非常道 -> StrictQuote(0 < 1) 与 Lawvere 对角不可穷尽")
        surface_parts.append("Wall-4自指分层[S1@1]")
        candidate_kinds.append(VerdictKind.DING_V)

    # 6. P3 multi-boundary gluing (`和而不同`)
    if "和而不同" in scan.negated_s1_anchors:
        recognized_any = True
        has_non_u_claim = True
        debts.append({
            "slot": "?negated_anchor:和而不同",
            "kind": "negated_s1_anchor",
            "stratum": "S1",
            "constraint": "scoped negation flips S1 classical anchor `和而不同`; requires explicit refutation witness",
        })
        inner_trace.append("衡[否定锚点·QueV]: 经典 S1 锚点 `和而不同` 遭局域否定，拒绝封存 -> 缺")
        surface_parts.append("否定锚点:和而不同")
        candidate_kinds.append(VerdictKind.QUE_V)
    elif "和而不同" in s:
        recognized_any = True
        has_non_u_claim = True
        formal_s1_schema = "p3_gluing_pi_closed"
        witnesses.append(
            GroundedWitness("GluedView(c₁, c₂) ∧ ¬Eq(c₁, c₂)", "WenLi.p3_he_er_bu_tong_witness", (), "S1")
        )
        debts.extend([
            {"slot": "?c1", "kind": "missing_premise", "stratum": "S1", "constraint": "P3_gluing_component_1"},
            {"slot": "?c2", "kind": "missing_premise", "stratum": "S1", "constraint": "P3_gluing_component_2"},
        ])
        inner_trace.append("境[P3合/阻]: 和而不同 -> 多境粘合不可约简为同，留纯 S1 欠债 (?c1, ?c2)")
        surface_parts.append("和而不同[P3]")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 7. Dynamic S1 (`天行健`) with scoped negation polarity guard
    if "天行健" in scan.negated_s1_anchors:
        recognized_any = True
        has_non_u_claim = True
        debts.append({
            "slot": "?negated_anchor:天行健",
            "kind": "negated_s1_anchor",
            "stratum": "S1",
            "constraint": "scoped negation flips S1 classical anchor `天行健`; requires explicit refutation witness",
        })
        inner_trace.append("衡[否定锚点·QueV]: 经典 S1 锚点 `天行健` 遭局域否定，拒绝误判为定并拒绝封存 -> 缺")
        surface_parts.append("否定锚点:天行健")
        candidate_kinds.append(VerdictKind.QUE_V)
    elif "天行健" in s:
        recognized_any = True
        has_non_u_claim = True
        if formal_s1_schema is None:
            formal_s1_schema = "gfp_viable_step"
        witnesses.append(GroundedWitness("GfpViable(天行健)", "WenLi.GfpViable", (), "S1"))
        inner_trace.append("迭[S1·Gfp]: 天行健 -> 动力学维续(S1)，与任何 S3 愿向严格分离(独 ⊭)")
        surface_parts.append("天行健[S1]")
        candidate_kinds.append(VerdictKind.DING_V)

    # 8. Bare `当` polysemy disambiguation (`MetaFork` ⟨当@即[S1]∥当@今[S1]∥当@应[S3]⟩ != `或`)
    if scan.dang_leaks:
        recognized_any = True
        has_non_u_claim = True
        has_now = "今" in s or "世" in s
        has_norm = bool(scan.s3_triggers) or "自强" in s
        if has_now and not has_norm:
            witnesses.append(GroundedWitness("当@今(时间当下)", "canonical_lexicon.DANG_THREE_WAY_SPLIT", (), "S1"))
            inner_trace.append("Lex_0[当消歧]: 依上下文 `今/世` 消歧为 当@今 [S1]")
            surface_parts.append("当@今[S1]")
            candidate_kinds.append(VerdictKind.DING_V)
        elif has_norm and not has_now:
            mode = mode.join(ModeBase.yuan())
            s3_items.append("当@应[S3:愿,lean_anchors=()]")
            inner_trace.append("Lex_0[当消歧]: 依上下文消歧为 当@应 [S3] (独 ⊭, lean_anchors=[])")
            surface_parts.append("当@应[S3]")
            candidate_kinds.append(VerdictKind.QUE_V)
        else:
            mf = MetaFork(
                locus="当",
                branches=("当@即[S1]", "当@今[S1]", "当@应[S3]"),
                reason="OPEN-LOCUS-MULTI-FIBER: bare `当` requires context or explicit split",
            )
            meta_forks.append(mf)
            debts.append({
                "slot": "?当_split",
                "kind": "polysemy_meta_fork",
                "code": "OPEN-LOCUS-MULTI-FIBER",
                "stratum": "S1",
                "meta_fork": mf.format_bracket(),
                "constraint": mf.reason,
            })
            inner_trace.append(f"Lex_0[元分叉≠或]: 裸字 `当` 产生元层分叉 {mf.format_bracket()}，严分于对象层 `或`")
            surface_parts.append(f"裸当元分叉{mf.format_bracket()}")
            candidate_kinds.append(VerdictKind.QUE_V)

    # 8b. Bare `常` polysemy disambiguation (`MetaFork` splitting eternal S1 vs empirical S2 vs normative S3)
    if scan.chang_leaks:
        recognized_any = True
        has_non_u_claim = True
        mf = MetaFork(
            locus="常",
            branches=("常@恒[S1:需证永恒前提]", "常@频[S2:有限窗经验]", "常@纲[S3:伦理常纲]"),
            reason="OPEN-LOCUS-MULTI-FIBER: bare `常` splits eternal S1 vs empirical S2 vs normative S3",
        )
        meta_forks.append(mf)
        debts.append({
            "slot": "?常_split",
            "kind": "polysemy_meta_fork",
            "code": "OPEN-LOCUS-MULTI-FIBER",
            "stratum": "S1",
            "meta_fork": mf.format_bracket(),
            "constraint": mf.reason,
        })
        inner_trace.append(f"Lex_0[裸常元分叉]: 裸字 `常` 多纤未定 -> {mf.format_bracket()} -> 缺")
        surface_parts.append(f"裸常元分叉{mf.format_bracket()}")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 8c. Context-scoped multi-fiber operators (`S1`/`S2`/`法` conditional strategy)
    if scan.multi_fiber_resolutions:
        recognized_any = True
        has_non_u_claim = True
        for res_item in scan.multi_fiber_resolutions:
            layer = str(res_item["fiber_layer"])
            stratum_tag = str(res_item["stratum"])
            pat = str(res_item["pattern"])
            lbl = str(res_item.get("label") or pat)
            if stratum_tag == "S2":
                used_s2 = True
                mode = mode.join(ModeBase.yan())
                candidate_kinds.append(VerdictKind.LUE_V)
            else:
                candidate_kinds.append(VerdictKind.DING_V)
            witnesses.append(
                GroundedWitness(
                    f"MultiFiber({res_item['glyph']}:{layer}/{pat})",
                    "canonical_lexicon.MULTI_FIBER_OPERATORS",
                    (),
                    stratum_tag,
                )
            )
            inner_trace.append(
                f"Lex_0[多纤上下文]: `{res_item['glyph']}` 依 `{pat}` 落入 {layer}[{stratum_tag}] ({lbl})"
            )
            surface_parts.append(f"{pat}[{layer}]")

    # 9. Object-level constructive disjunction (`或`)
    if scan.has_constructive_or and not scan.entity_matches and not scan.matched_frames:
        recognized_any = True
        has_non_u_claim = True
        disjunction_kind = "object_constructive_or"
        if formal_s1_schema is None:
            formal_s1_schema = "constructive_or"
        witnesses.append(GroundedWitness("ConstructiveOr(或)", "wenli_kernel.constructive_or", (), "S1"))
        inner_trace.append("衡[对象层析取]: `或` 归入构造性对象层析取（非元层歧义分叉 ⟨F₁∥F₂⟩）")
        surface_parts.append("构造析取[或]")
        candidate_kinds.append(VerdictKind.DING_V)

    # 10. 2-Edge Anti-Cyc Naming Tree + Predicate Frames + Dynamic Step Ledger
    # Deduplicate matched entities preserving textual order
    entity_ids = _dedup_ordered([cid for cid, _, _ in scan.entity_matches])
    entity_surface_map: dict[str, str] = {}
    for cid, surf, _ in scan.entity_matches:
        if cid not in entity_surface_map:
            entity_surface_map[cid] = surf

    # Check whether a dynamic step names a target entity implicitly (e.g. `断铁索` already matches `铁索`, `索断` -> `铁索`)
    if not entity_ids and scan.matched_steps:
        for step_spec, _ in scan.matched_steps:
            for tnode in step_spec.target_nodes:
                if tnode in tree.calibrated_nodes and tnode not in entity_ids:
                    entity_ids.append(tnode)
                    break

    entity_frames = tuple(
        f for f in scan.matched_frames if f.frame_id not in _SELF_GROUNDED_MULTI_FIBER_FRAME_IDS
    )
    self_grounded_frames = tuple(
        f for f in scan.matched_frames if f.frame_id in _SELF_GROUNDED_MULTI_FIBER_FRAME_IDS
    )
    for sg_frame in self_grounded_frames:
        recognized_any = True
        has_non_u_claim = True
        witnesses.append(
            GroundedWitness(
                f"Frame({sg_frame.frame_id})",
                "wenli_kernel.multi_fiber_frame",
                (),
                sg_frame.stratum,
            )
        )
        inner_trace.append(f"衡[多纤帧·{sg_frame.stratum}]: {sg_frame.zh_label} 自足成帧")
        surface_parts.append(f"帧:{sg_frame.zh_label}")
        candidate_kinds.append(VerdictKind.DING_V)

    if entity_ids or entity_frames or scan.matched_steps:
        recognized_any = True
        has_non_u_claim = True

        # Case 10a: Underspecified predicate frame with zero entity carrier (e.g. standalone `抓则稳`)
        if not entity_ids and entity_frames:
            for frame in entity_frames:
                for slot in frame.required_frame_slots:
                    debts.append({
                        "slot": slot,
                        "kind": "structural_underspecification",
                        "stratum": "S1",
                        "constraint": f"refinement frame slot required by {frame.frame_id}",
                    })
                for prop_k, prop_v in frame.required_properties.items():
                    debts.append({
                        "slot": f"{prop_k}(?x)",
                        "kind": "missing_premise",
                        "stratum": "S1",
                        "constraint": f"required_by:{frame.frame_id} ({prop_k}={prop_v})",
                    })
                inner_trace.append(
                    f"衡[QueV·缺载体]: `{frame.zh_label}` 缺少具身载体与前提槽位 -> 缺"
                )
                surface_parts.append(f"缺载体:{frame.zh_label}")
                candidate_kinds.append(VerdictKind.QUE_V)

        # Case 10b: Ambiguous anaphora across >=2 entities (`铁索与飞鸟，抓之则稳`) -> MetaFork `⟨F₁∥F₂⟩`
        elif len(entity_ids) >= 2 and "之" in s and entity_frames:
            branches = tuple(f"之={eid}" for eid in entity_ids)
            mf = MetaFork(
                locus="之",
                branches=branches,
                reason="ambiguous_anaphora_across_entities",
            )
            meta_forks.append(mf)
            debts.append({
                "slot": "?anaphora_之",
                "kind": "polysemy_meta_fork",
                "stratum": "S1",
                "meta_fork": mf.format_bracket(),
                "constraint": f"ambiguous referent {mf.format_bracket()}",
            })
            inner_trace.append(f"Lex_0[回指元分叉]: `之` 跨多载体 {mf.format_bracket()} -> 缺")
            surface_parts.append(f"回指分叉{mf.format_bracket()}")
            candidate_kinds.append(VerdictKind.QUE_V)

        # Case 10c: Evaluate each matched entity through the 2-edge Naming Tree
        else:
            primary_frame = entity_frames[0] if entity_frames else None
            primary_negated = (
                scan.is_frame_negated(primary_frame.frame_id) if primary_frame is not None else False
            )
            for eid in entity_ids:
                node = tree.resolve_node(eid)
                if node is None:
                    continue
                esurf = entity_surface_map.get(eid, eid)
                entity_primary_neg = (
                    _is_entity_frame_negated(s, primary_frame, esurf, primary_negated)
                    if primary_frame is not None
                    else False
                )
                nstate = _build_node_state(
                    node,
                    tree,
                    context_horizon=context_horizon,
                    probe_overrides=probe_overrides,
                    frame=primary_frame,
                    frame_negated=entity_primary_neg,
                    matched_steps=scan.matched_steps,
                    norm_text=s,
                )
                inner_trace.extend(nstate["trace"])
                debts.extend(nstate["debts"])
                witnesses.extend(nstate["witnesses"])
                retired_all.extend(nstate["retired"])
                cal_audit_all.extend(nstate["cal_audit"])
                s2_refinements_all.extend(nstate["s2_refinements"])
                if nstate["used_s2"]:
                    used_s2 = True
                    mode = mode.join(ModeBase.yan())
                else:
                    chain = tree.longest_struct_edge_chain(eid)
                    if len(chain) >= 3 and formal_s1_schema is None:
                        formal_s1_schema = "struct_edge_chain"
                        struct_edge_chain = chain

                surface_parts.append(f"名:{eid}")

                # Dynamic step (`退`) handling vs frame adjudication
                ext_positions: list[int] = nstate["external_step_positions"]
                if ext_positions:
                    first_ext_pos = min(ext_positions)
                    if nstate["post_step_contradiction"]:
                        candidate_kinds.append(VerdictKind.FALSE_V)
                    elif nstate["retired"]:
                        candidate_kinds.append(VerdictKind.STEP_RETIRED)
                    else:
                        candidate_kinds.append(VerdictKind.QUE_V)
                    # Only adjudicate frames whose triggers appear AFTER the external step
                    for frame in entity_frames:
                        after_step = any(
                            s.rfind(t) > first_ext_pos
                            for t in (*frame.action_triggers, *frame.outcome_triggers)
                        )
                        if after_step:
                            f_neg = _is_entity_frame_negated(
                                s, frame, esurf, scan.is_frame_negated(frame.frame_id)
                            )
                            f_kind, f_debts, f_trace, f_wit = _adjudicate_frame_against_node(
                                frame,
                                nstate,
                                negated=f_neg,
                            )
                            inner_trace.extend(f_trace)
                            debts.extend(f_debts)
                            witnesses.extend(f_wit)
                            candidate_kinds.append(f_kind)
                    continue

                if entity_frames:
                    for frame in entity_frames:
                        f_neg = _is_entity_frame_negated(
                            s, frame, esurf, scan.is_frame_negated(frame.frame_id)
                        )
                        f_kind, f_debts, f_trace, f_wit = _adjudicate_frame_against_node(
                            frame,
                            nstate,
                            negated=f_neg,
                        )
                        inner_trace.extend(f_trace)
                        debts.extend(f_debts)
                        witnesses.extend(f_wit)
                        candidate_kinds.append(f_kind)
                else:
                    # Entity evaluated without explicit frame (e.g., standalone `石雕鸟`, `折翼鸟`, `企鹅`, `古松`)
                    if nstate["split_unresolved"]:
                        candidate_kinds.append(VerdictKind.QUE_V)
                    elif nstate["retired"]:
                        candidate_kinds.append(VerdictKind.STEP_RETIRED)
                    elif nstate["horizon_verdict_cap"] is not None:
                        candidate_kinds.append(nstate["horizon_verdict_cap"])
                    else:
                        candidate_kinds.append(VerdictKind.DING_V)

    # 10d. Enforce Wall-3 strict `du` (`U`) isolation without calling `mode.join(ModeBase.du())`
    if scan.u_triggers:
        mode = ModeBase.du()
        if has_non_u_claim:
            u_isolation_violation = True
            debts.append({
                "slot": "?mode_isolation_U",
                "kind": "mode_isolation_violation",
                "code": "E-WALL3-DU-ISOLATED",
                "stratum": "U",
                "constraint": "E-WALL3-DU-ISOLATED: ModeBase.du (U) is strictly isolated and cannot join with non-U claims",
            })
            inner_trace.append("格[E-WALL3-DU-ISOLATED]: 读[U] 不可与非 U 断言合并，强制保持孤立 U 态且不封存")
            candidate_kinds.append(VerdictKind.QUE_V)

    # 11. Formal slot-dispatched clauses vs unrecognized / uncalibrated open passage
    slotted_hits = [
        h
        for h in slot_report.dispatches
        if h.resolution_kind in ("slotted", "atomic_guard") and not h.rule2_empirical_boundary
    ]
    if not recognized_any and slotted_hits:
        recognized_any = True
        for h in slotted_hits:
            if h.stratum == "S3" or h.forbid_lean_anchors and h.stratum == "S3":
                has_non_u_claim = True
                mode = mode.join(ModeBase.yuan())
                s3_items.append(f"{h.surface}[S3:{h.sense_id or h.operator},lean_anchors=()]")
                debts.append({
                    "slot": "?offer_S3",
                    "kind": "normative_boundary",
                    "stratum": "S3",
                    "constraint": "独 ⊭: S1 动力学不可推出 S3 愿向 (lean_anchors == ())",
                })
                candidate_kinds.append(VerdictKind.QUE_V)
            elif h.stratum == "U":
                u_items.append(f"{h.surface}[U:{h.sense_id or h.operator},lean_anchors=()]")
                debts.append({
                    "slot": "?reading_U",
                    "kind": "isolated_reading",
                    "stratum": "U",
                    "constraint": "读[U] 隔离于 S1/S2/S3 (lean_anchors == ())",
                })
                candidate_kinds.append(VerdictKind.QUE_V)
            elif h.stratum == "S2":
                has_non_u_claim = True
                used_s2 = True
                mode = mode.join(ModeBase.yan())
                origin = h.lean_anchors[0] if h.lean_anchors else f"WenLi.{h.operator}"
                witnesses.append(GroundedWitness(f"SlotDispatch({h.glyph}@{h.slot}:{h.sense_id})", origin, (), "S2"))
                inner_trace.append(f"Lex_0[槽位消歧·S2]: {h.surface}@{h.slot} -> {h.sense_id}")
                surface_parts.append(f"{h.glyph}[{h.slot}:S2]")
                candidate_kinds.append(VerdictKind.LUE_V)
            else:
                has_non_u_claim = True
                origin = h.lean_anchors[0] if h.lean_anchors else f"WenLi.{h.operator}"
                witnesses.append(GroundedWitness(f"SlotDispatch({h.glyph}@{h.slot}:{h.sense_id})", origin, (), "S1"))
                inner_trace.append(f"Lex_0[槽位消歧]: {h.surface}@{h.slot} -> {h.sense_id} ({h.operator})")
                surface_parts.append(f"{h.glyph}[{h.slot}]")
                candidate_kinds.append(VerdictKind.DING_V)
    elif not recognized_any:
        debts.append({
            "slot": "?ctx",
            "kind": "uncalibrated_clause",
            "stratum": "S1",
            "constraint": f"uncalibrated_clause:{_sanitize_single_line(s)}",
        })
        inner_trace.append(f"境[未标定]: `{_sanitize_single_line(s)}` 尚无匹配结构帧 -> 缺")
        surface_parts.append("未标定语句")
        candidate_kinds.append(VerdictKind.QUE_V)

    # 12. Acyclic witness discharge verification (`E_CIRCULAR_DISCHARGE` guard)
    verify_acyclic_discharge(witnesses)

    # Deduplicate debts preserving order
    dedup_debts: list[dict[str, Any]] = []
    seen_debt_sigs: set[str] = set()
    for d in debts:
        sig = json.dumps(d, sort_keys=True, ensure_ascii=False)
        if sig not in seen_debt_sigs:
            seen_debt_sigs.add(sig)
            dedup_debts.append(d)

    # Combine L2a/L2b VerdictKind cleanly with priority: ⊥ > 缺 > 退 > 略 > 定
    if dedup_debts and not any(k in (VerdictKind.FALSE_V, VerdictKind.EMPTY_V) for k in candidate_kinds):
        candidate_kinds.append(VerdictKind.QUE_V)

    final_kind = VerdictKind.DING_V
    best_sev = -1
    for ck in candidate_kinds:
        st_tmp, _ = _status_and_l1_from_kind(ck, has_open_debts=bool(dedup_debts))
        sev = _VERDICT_SEVERITY[st_tmp]
        if sev > best_sev:
            best_sev = sev
            final_kind = ck

    status, epistemic_l1 = _status_and_l1_from_kind(final_kind, has_open_debts=bool(dedup_debts))

    # Build BridgeAudit (strictly outside DCERT\x01)
    s2_hashes = _dedup_ordered([rec["provenance_sha256"] for rec in cal_audit_all])
    effective_lean_anchors = (
        ()
        if mode.forbid_lean_anchors
        else tuple(_dedup_ordered([w.origin for w in witnesses if w.origin.startswith("WenLi.")]))
    )
    bridge_audit: dict[str, Any] = {
        "schema_version": tree.schema_version,
        "mode_stratum": mode.stratum,
        "excluded_from_dcert": True,
        "calibrated_edges": cal_audit_all,
        "s2_provenance_hashes": s2_hashes,
        "s2_refinements": s2_refinements_all,
        "s1_mutated": False,
        "s1_to_s3_entailment_blocked": True,
        "s3_items": _dedup_ordered(s3_items),
        "s3_lean_anchors": [],
        "u_items": _dedup_ordered(u_items),
        "u_lean_anchors": [],
        "u_isolation_violation": u_isolation_violation,
        "lean_anchors": effective_lean_anchors,
        "formal_s1_schema": formal_s1_schema,
        "struct_edge_chain": list(struct_edge_chain),
        "fw1_certification": OVERALL_FW1_CERTIFICATION if (scan.fw1_violation or used_s2) else "S1_PURE_FORMAL",
        "time_support": scan.time_support.to_dict(),
        "retired_witnesses": [
            {
                "step_id": rw.step_id,
                "entity": rw.entity,
                "prior": rw.prior_condition,
                "post": rw.post_condition,
                "footprint": list(rw.footprint.cascaded_slots),
            }
            for rw in retired_all
        ],
        "detected_idioms": list(scan.idioms),
        "multi_fiber_resolutions": [dict(r) for r in scan.multi_fiber_resolutions],
        "fa_conditional": scan.is_fa_conditional,
        "meta_forks": [
            {"locus": mf.locus, "branches": list(mf.branches), "bracket": mf.format_bracket(), "reason": mf.reason}
            for mf in meta_forks
        ],
        "disjunction_kind": disjunction_kind,
        "context_horizon": context_horizon,
        "grounded_witnesses": [
            {"condition": w.condition, "origin": w.origin, "stratum": w.stratum}
            for w in witnesses
        ],
        "slot_dispatches": slot_dispatches_payload,
        "raw_text": text,
    }

    # Seal eligibility check (`p=id`, `D=[]`, `ModeBase.li n`, `定`, zero S2/S3/U/如/退/略/meta_fork)
    sealable = _is_sealable_fields(
        status=status,
        verdict_kind=final_kind.value,
        mode_base=mode.kind,
        debts=dedup_debts,
        unmapped_tokens=effective_unmapped,
        bridge_audit=bridge_audit,
        close_debts_with_pi=False,
    )[0]

    surface_summary = " · ".join(_dedup_ordered(surface_parts)) if surface_parts else _sanitize_single_line(s)
    summary_zh = _render_summary_zh(
        status=status,
        verdict_kind=final_kind.value,
        mode=mode,
        surface_summary=surface_summary,
        debts=dedup_debts,
        unmapped=effective_unmapped,
        sealable=sealable,
    )

    return WenLiVerdict(
        status=status,
        epistemic_l1=epistemic_l1,
        verdict_kind=final_kind.value,
        mode_base=mode.kind,
        mode_level=mode.level,
        surface_summary=surface_summary,
        inner_trace=inner_trace,
        debts=dedup_debts,
        unmapped_tokens=effective_unmapped,
        bridge_audit=bridge_audit,
        sealable_to_dcert=sealable,
        summary_zh=summary_zh,
    )


def _render_summary_zh(
    *,
    status: str,
    verdict_kind: str,
    mode: ModeBase,
    surface_summary: str,
    debts: Sequence[Mapping[str, Any]],
    unmapped: Sequence[str],
    sealable: bool,
) -> str:
    seal_tag = "可封存S1" if sealable else "不封存DCERT"
    parts = [f"文理[{status}/{verdict_kind} · {mode.stratum}]", surface_summary]
    if unmapped:
        parts.append(f"未映射({','.join(unmapped)})")
    if debts:
        parts.append(f"欠债{len(debts)}项")
    parts.append(seal_tag)
    return " | ".join(parts)


# ---------------------------------------------------------------------------
# Feedback Growth Hook (`验 -> 名`: 3阶 CalibratedEdge [S2] Candidate)
# ---------------------------------------------------------------------------


def propose_name_node_from_feedback(unmapped_edge: dict[str, Any]) -> dict[str, Any]:
    """Propose a non-mutating `3阶` `CalibratedEdge [S2]` candidate from feedback logs.

    NEVER mutates `S1` (`StructEdge`) or writes to `spec/wenli_naming_tree.json` or `DCERT\\x01`.
    """
    if not isinstance(unmapped_edge, Mapping):
        raise TypeError("propose_name_node_from_feedback expects a dict/mapping")
    _reject_float_recursive(unmapped_edge, "unmapped_edge")

    raw_name = (
        unmapped_edge.get("node_name")
        or unmapped_edge.get("name")
        or unmapped_edge.get("token")
        or unmapped_edge.get("source")
        or unmapped_edge.get("surface")
        or "unmapped_candidate"
    )
    node_name = _sanitize_single_line(str(raw_name)).strip() or "unmapped_candidate"

    raw_target = (
        unmapped_edge.get("target")
        or unmapped_edge.get("target_struct_node")
        or unmapped_edge.get("parent")
        or "unmapped_yet"
    )
    target = _sanitize_single_line(str(raw_target)).strip() or "unmapped_yet"

    raw_scope = (
        unmapped_edge.get("horizon_scope")
        or unmapped_edge.get("scope")
        or unmapped_edge.get("context_horizon")
        or f"境:待标定反馈({node_name})"
    )
    scope = _sanitize_single_line(str(raw_scope)).strip() or f"境:待标定反馈({node_name})"

    raw_pred = (
        unmapped_edge.get("predicate")
        or unmapped_edge.get("reason")
        or unmapped_edge.get("kind")
        or "feedback_observed_candidate"
    )
    predicate = _sanitize_single_line(str(raw_pred)).strip() or "feedback_observed_candidate"

    horizon_guard: dict[str, Any] = {
        "kind": "LueV",
        "scope": scope,
        "predicate": predicate,
        "in_scope_verdict": "LueV",
        "invalidated_by_horizons": [],
    }
    edge_id = f"cal:candidate:{node_name}->{target}"
    canonical_body: dict[str, Any] = {
        "node_id": node_name,
        "edge_id": edge_id,
        "target": target,
        "mode_base": "yan",
        "stratum": "S2",
        "horizon_guard": horizon_guard,
        "outside_dcert": True,
        "status": "unmapped_yet_candidate",
    }
    prov_sha = _canonical_sha256(canonical_body)

    return {
        "tier": 3,
        "edge_kind": "CalibratedEdge",
        "edge_id": edge_id,
        "node_name": node_name,
        "target_struct_node": target,
        "mode_base": "yan",
        "stratum": "S2",
        "status": "unmapped_yet_candidate",
        "horizon_guard": horizon_guard,
        "provenance_sha256": prov_sha,
        "outside_dcert": True,
        "mutates_s1": False,
        "lean_anchors": [],
        "raw_feedback": dict(unmapped_edge),
    }


# ---------------------------------------------------------------------------
# Seal Eligibility & Dual-Kernel Bridge (`ideal_wen_bridge.py`)
# ---------------------------------------------------------------------------


def _is_sealable_fields(
    *,
    status: str,
    verdict_kind: str,
    mode_base: str,
    debts: Sequence[Mapping[str, Any]],
    unmapped_tokens: Sequence[str],
    bridge_audit: Mapping[str, Any],
    close_debts_with_pi: bool,
) -> tuple[bool, str]:
    payload = {
        "status": status,
        "epistemic_l1": status if status in ("定", "略", "缺") else ("定" if verdict_kind == "FalseV" else "缺"),
        "verdict_kind": verdict_kind,
        "mode_base": mode_base,
        "mode_level": 0,
        "debts": list(debts),
        "unmapped_tokens": list(unmapped_tokens),
        "bridge_audit": dict(bridge_audit),
    }
    return fiber_ir_bridge.check_seal_via_fiber_ir(
        payload,
        close_debts_with_pi=close_debts_with_pi,
        prefer_wasm=False,
    )


def check_seal_eligibility(
    verdict: WenLiVerdict,
    *,
    close_debts_with_pi: bool = False,
) -> tuple[bool, str]:
    """Check whether `verdict` satisfies all `S1` `DCERT\\x01` sealing invariants via `fiber_ir_bridge`."""
    return fiber_ir_bridge.check_seal_via_fiber_ir(
        verdict,
        close_debts_with_pi=close_debts_with_pi,
    )


def emit_sealed_wen(
    verdict: WenLiVerdict,
    *,
    theorem_name: str = "wenli_sealed_law",
    close_debts_with_pi: bool = False,
) -> str:
    """Emit strict `compress-v2` `S1` `.wen` source from an eligible non-tautological `WenLiVerdict`."""
    ok, reason = check_seal_eligibility(verdict, close_debts_with_pi=close_debts_with_pi)
    if not ok:
        raise SealingRefusedError(f"Refused sealing: {reason}")

    safe_name = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in theorem_name)
    if not safe_name or not (safe_name[0].isalpha() or safe_name[0] == "_"):
        safe_name = f"wenli_{safe_name}" if safe_name else "wenli_sealed_law"
    safe_raw = _sanitize_single_line(str(verdict.bridge_audit.get("raw_text", verdict.surface_summary)))
    schema = verdict.bridge_audit.get("formal_s1_schema")

    if schema == "p3_gluing_pi_closed" and verdict.debts and close_debts_with_pi:
        debt_tags = _sanitize_single_line(", ".join(str(d.get("slot", "")) for d in verdict.debts))
        return "\n".join([
            f"// WenLi P3 Gluing Pi-Closed S1 Sealing ({safe_raw}; debts={debt_tags})",
            "序。",
            "型 WenLiGlued (Ctx:Type 0) (View:Ctx->命) (c1 c2:Ctx):命 曰 mk (left_ok:View c1) (right_ok:View c2) (distinct:~(c1=c2))。",
            f"律 {safe_name} (Ctx:Type 0) (View:Ctx->命) (c1 c2:Ctx) (h1:View c1) (h2:View c2) (hNeq:~(c1=c2)):WenLiGlued Ctx View c1 c2 ∧ ~(∀ x y:Ctx,View x->View y->x=y) 证",
            "  立、· 确 (WenLiGlued.mk Ctx View c1 c2 h1 h2 hNeq)、· 入 hCollapse、确 (hNeq (hCollapse c1 c2 h1 h2))。",
        ])

    if schema == "wall4_diagonal":
        return "\n".join([
            f"// WenLi Wall-4 Homogeneous Diagonal Sealing ({safe_raw}; S1@{verdict.mode_level})",
            "序。",
            "型 Exists.{u} {α:Sort u} (P:α->命):命 曰 mk (w:α) (h:P w)。",
            f"律 {safe_name} (Code:Type 0) (Eval:Code->Code->命):~@Exists.{{1}} Code (函 (c:Code)=>∀ x:Code,Eval c x ↔ ~Eval x x) 证",
            "  入 hEx、拆 hEx 曰 ⟨c,hc⟩、拆 (hc c) 曰 ⟨fwd,bwd⟩、确 ((函 (hn:~Eval c c)=>hn (bwd hn)) (函 (h:Eval c c)=>fwd h h))。",
        ])

    if schema == "constructive_or":
        return "\n".join([
            f"// WenLi Constructive Disjunction Sealing ({safe_raw})",
            "序。",
            "型 WenLiOr (A B:命):命 曰 inl (a:A) | inr (b:B)。",
            f"律 {safe_name} (A B Goal:命) (hEither:WenLiOr A B) (hA:A->Goal) (hB:B->Goal):Goal 证",
            "  确 (WenLiOr.rec A B (函 (_:WenLiOr A B)=>Goal) hA hB hEither)。",
        ])

    if schema == "gfp_viable_step":
        return "\n".join([
            f"// WenLi GfpViable Step-Preservation S1 Sealing ({safe_raw})",
            "序。",
            "定 Closed (S:Type 0) (Step:S->S->命) (Inv:S->命):命 曰 ∀ (s:S) (s2:S),Inv s->Step s s2->Inv s2。",
            "型 StepReach (S:Type 0) (Step:S->S->命):S->S->命 曰",
            "  refl (s:S):StepReach S Step s s、",
            "  step (a b c:S) (hab:Step a b) (hbc:StepReach S Step b c):StepReach S Step a c。",
            f"律 {safe_name} (S:Type 0) (Step:S->S->命) (Inv:S->命) (hClosed:Closed S Step Inv) (s0 s1:S) (hReach:StepReach S Step s0 s1) (hInv:Inv s0):Inv s1 证",
            "  确 (StepReach.rec S Step (函 a b _=>Inv a->Inv b) (函 _ ha=>ha) (函 a b c hab _ ih ha=>ih (hClosed a b ha hab)) s0 s1 hReach hInv)。",
        ])

    if schema == "struct_edge_chain":
        chain = tuple(str(x) for x in verdict.bridge_audit.get("struct_edge_chain", ()))
        if len(chain) >= 3:
            hops = len(chain) - 1
            pred_names = " ".join(f"P{i}" for i in range(len(chain)))
            edge_hyps = " ".join(f"(h{i}:∀ x:E,P{i} x->P{i + 1} x)" for i in range(hops))
            proof_expr = "hx"
            for i in range(hops):
                proof_expr = f"(h{i} x {proof_expr})"
            chain_label = _sanitize_single_line(" -> ".join(chain))
            return "\n".join([
                f"// WenLi StructEdge Transitive Implication Chain S1 Sealing ({safe_raw}; chain={chain_label})",
                "序。",
                f"律 {safe_name} (E:Type 0) ({pred_names}:E->命) {edge_hyps} (x:E) (hx:P0 x):P{hops} x 证",
                f"  确 {proof_expr}。",
            ])

    raise SealingRefusedError("Refused sealing: no_formal_s1_theorem_schema")


def verify_sealed_via_dual_kernel(
    verdict: WenLiVerdict,
    *,
    theorem_name: str = "wenli_sealed_law",
    close_debts_with_pi: bool = False,
    verifier: ideal_wen_bridge.DualKernelVerifier | None = None,
) -> ideal_wen_bridge.DualKernelReceipt:
    """Seal an eligible `WenLiVerdict` via `fiber_ir_bridge` and verify through frozen `daoli-kernel` x `wen-kernel`."""
    wen_src = emit_sealed_wen(
        verdict,
        theorem_name=theorem_name,
        close_debts_with_pi=close_debts_with_pi,
    )
    seal_res = fiber_ir_bridge.seal_verdict_via_fiber_ir(
        verdict,
        wen_src,
        close_debts_with_pi=close_debts_with_pi,
        export_lean4=True,
    )
    if not seal_res.get("ok"):
        raise SealingRefusedError(
            f"FiberIR SealGate refused: {seal_res.get('code')}: {seal_res.get('detail')}"
        )
    receipt = ideal_wen_bridge.verify_wen_dual_kernel(wen_src, verifier=verifier)
    if (
        receipt.frozen_kernel_bytes != ideal_wen_bridge.FROZEN_KERNEL_BYTES
        or receipt.frozen_kernel_sha256 != ideal_wen_bridge.FROZEN_KERNEL_SHA256
    ):
        raise SealingRefusedError("Frozen daoli_kernel_wasm.wasm integrity mismatch")
    if receipt.goal_origin != "daoli-goal":
        raise SealingRefusedError(f"Expected goal_origin == 'daoli-goal', got {receipt.goal_origin!r}")
    return receipt


def evaluate_wenli_unified(
    text: str,
    *,
    context: str = "",
    mode_level: int = 0,
    include_kernel: bool = True,
    prefer_wasm: bool = True,
) -> dict[str, Any]:
    """Thin entry point delegating to unified `wenli_pipeline.run_wenli_pipeline` (`Op 8 -> Op 17 -> Op 7`)."""
    from . import wenli_pipeline

    return wenli_pipeline.run_wenli_pipeline(
        text,
        context=context,
        mode_level=mode_level,
        include_kernel=include_kernel,
        prefer_wasm=prefer_wasm,
    ).to_dict()


__all__ = [
    "CalibratedEdge",
    "CalibratedNode",
    "CircularDischargeError",
    "DEFAULT_NAMING_TREE_PATH",
    "DUAL_ASPECTS",
    "DynamicStepSpec",
    "EpistemicStatus",
    "Firewall2Error",
    "Footprint",
    "GroundedWitness",
    "IdiomSplitError",
    "Lex0Scan",
    "MANY_TO_ONE_SENSE_FILTERS",
    "MetaFork",
    "ModeBase",
    "ModeIsolationError",
    "NamingTree",
    "NormalizedText",
    "OVERALL_FW1_CERTIFICATION",
    "PredicateFrameSpec",
    "ROOT_LAWS",
    "RetiredWitness",
    "SealingRefusedError",
    "StructEdge",
    "StructNode",
    "VerdictKind",
    "Wall4StrataError",
    "WenLiError",
    "WenLiKernelError",
    "WenLiVerdict",
    "check_seal_eligibility",
    "emit_sealed_wen",
    "evaluate_wenli",
    "evaluate_wenli_unified",
    "lex0_wenli",
    "load_naming_tree",
    "norm0_wenli",
    "propose_name_node_from_feedback",
    "split_compound",
    "verify_acyclic_discharge",
    "verify_sealed_via_dual_kernel",
]
