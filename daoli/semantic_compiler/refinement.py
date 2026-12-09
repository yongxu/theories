"""Production Compositional Situation-Refinement & Tri-Partition Engine (`WFB1`).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO ``float`` literals; exact discrete,
integer, and ``fractions.Fraction`` lattice arithmetic).

Implements:
- ``SituationCondition`` refinement lattice: intersection (``⊓`` via ``meet`` / ``&``),
  monotone narrowing order (``⊑`` via ``refines`` / ``<=``), and false-specificity
  conflict detection (``⊥`` via ``is_bottom``).
- ``ScopeGuard``: tracks ``SafelyOmitted`` assumptions in ``σ`` and automatically
  invalidates/elevates them to ``NeedsGuidance`` upon situation shifts ``σ -> σ'``.
- Structural tri-partition analyzer ``(preserved, safely_omitted, needs_guidance)``
  plus monotone ``resolve_guidance`` and ``validate_and_load_basis_table``
  (loading ``drafts/2026-12-08-wen-finite-basis/basis_table.json``).
- ``SemExpr`` AST structural underspecification hooks so known-glyph
  underspecified clauses (e.g. ``抓则稳``) emit explicit ``NeedsGuidance`` /
  ``OPEN_LOCUS`` slots instead of false ``INTACT``.

Safety invariants:
- Preserves Dual Non-Entailment (``验 ⊭`` -> ``NEVER_CERTIFIED_BY_FINITE_LOGS``,
  ``独 ⊭`` -> ``S3``/``U`` zero ``lean_anchors``) and Rule 2 radical honesty
  (``unmapped_yet = ["如"]`` / ``依然未知``, never "dead character").
"""

from __future__ import annotations

import json
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

from .algebra import (
    OVERALL_CERTIFICATION,
    OperatorKind,
    SemExpr,
    meta_dict,
)

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
DEFAULT_BASIS_TABLE_PATH: Path = (
    REPO_ROOT / "drafts" / "2026-12-08-wen-finite-basis" / "basis_table.json"
)

DEFAULT_IDIOM_DRIFT_COMPOUNDS: tuple[str, ...] = (
    "东西",
    "马上",
    "左右",
    "所以",
    "自然",
    "众生",
    "如来藏",
    "如来",
    "阿赖耶",
    "燃可燃",
    "可燃",
    "五取蕴",
    "五阴",
    "六相",
    "无为",
    "万物",
    "天下",
    "君子",
    "小人",
    "中庸",
    "因果",
    "缘起",
    "自性",
    "本来",
    "究竟",
    "是非",
    "动静",
    "阴阳",
)

DEFAULT_UNMAPPED_YET_GLYPHS: frozenset[str] = frozenset({"如"})

DEFAULT_FW2_NORMATIVE_GLYPHS: frozenset[str] = frozenset({
    "当",
    "应",
    "宜",
    "勿",
    "欲",
    "敢",
    "愿",
    "义",
    "善",
    "恶",
    "过",
})

# Traditional -> Simplified 1-to-1 normalization (NEVER alters `如`).
TRAD_TO_SIMP_MAP: dict[str, str] = {
    "當": "当",
    "體": "体",
    "讀": "读",
    "與": "与",
    "無": "无",
    "為": "为",
    "從": "从",
    "於": "于",
    "則": "则",
    "實": "实",
    "變": "变",
    "動": "动",
    "觀": "观",
    "離": "离",
    "復": "复",
    "續": "续",
    "斷": "断",
    "開": "开",
    "閉": "闭",
    "應": "应",
    "問": "问",
    "曰": "曰",
    "受": "受",
    "燃": "燃",
    "謂": "谓",
    "陰": "阴",
    "陽": "阳",
    "說": "说",
    "破": "破",
    "龜": "龟",
    "毛": "毛",
    "角": "角",
    "東": "东",
    "西": "西",
    "馬": "马",
    "上": "上",
    "眾": "众",
    "生": "生",
    "處": "处",
    "經": "经",
    "緯": "纬",
    "穩": "稳",
    "傷": "伤",
    "羽": "羽",
    "鳥": "鸟",
    "雛": "雏",
    "欄": "栏",
    "杆": "杆",
    "過": "过",
    "惡": "恶",
    "善": "善",
    "願": "愿",
    "驗": "验",
    "獨": "独",
    "鎖": "锁",
    "略": "略",
    "缺": "缺",
    "探": "探",
    "稱": "称",
    "界": "界",
    "境": "境",
    "合": "合",
    "阻": "阻",
    "儲": "储",
    "補": "补",
    "展": "展",
    "化": "化",
    "許": "许",
    "論": "论",
    "異": "异",
    "思": "思",
    "惟": "惟",
    "言": "言",
    "隨": "随",
    "業": "业",
    "報": "报",
    "決": "决",
    "諸": "诸",
    "義": "义",
    "禮": "礼",
    "靜": "静",
    "萬": "万",
    "緣": "缘",
    "來": "来",
    "賴": "赖",
    "取": "取",
    "蘊": "蕴",
    "聖": "圣",
    "賢": "贤",
    "學": "学",
    "習": "习",
    "時": "时",
    "語": "语",
    "見": "见",
    "機": "机",
    "關": "关",
    "係": "系",
    "統": "统",
    "總": "总",
    "網": "网",
    "絡": "络",
    "傳": "传",
    "導": "导",
    "轉": "转",
    "換": "换",
    "區": "区",
    "別": "别",
    "類": "类",
    "證": "证",
    "據": "据",
    "節": "节",
    "點": "点",
    "環": "环",
    "條": "条",
    "齊": "齐",
    "帝": "帝",
    "跻": "跻",
    "躋": "跻",
    "專": "专",
    "氣": "气",
}

# Structural frame requirements for known compositional glyphs so
# underspecified compositions (e.g. `抓则稳`) emit NeedsGuidance, never INTACT.
BUILTIN_GLYPH_FRAMES: dict[str, tuple[str, ...]] = {
    "抓": ("grasped_object", "motion_freedom"),
    "推": ("pushed_object", "push_direction"),
    "观": ("observed_channel",),
    "盲": ("blinded_channel",),
    "存": ("reserve_stock",),
    "耗": ("draw_rate",),
    "储": ("reserve_buffer",),
    "补": ("renewal_rate",),
    "捕": ("harvest_rate", "downstream_coupling"),
}

# Built-in fallback B_0 core (34 primitives aligned with `basis_table.json`) +
# compositional macro/domain glyphs when no external basis_table.json is supplied.
BUILTIN_CORE_GLYPHS: frozenset[str] = frozenset({
    # C1_he (11)
    "不", "而", "或", "凡", "之", "者", "以", "同", "分", "迭", "量",
    # C2_dong (14)
    "体", "际", "观", "使", "储", "耗", "补", "合", "化", "展", "此", "彼", "今", "己",
    # C3_mingque (5)
    "定", "境", "略", "缺", "探",
    # C4_shoujie (4)
    "验", "愿", "称", "读",
    # Macro/domain glyphs expanded over B_0
    "则", "盲", "存", "阻", "和", "开", "锁", "独", "无", "有", "若", "且", "与", "非", "所", "即",
    "抓", "放", "推", "稳", "坠", "安", "危", "伤", "捕", "止", "继", "灭", "生",
})


class PartitionBucket(str, Enum):
    """Tri-partition classification of a condition, slot, or locus."""

    PRESERVED = "Preserved"
    SAFELY_OMITTED = "SafelyOmitted"
    NEEDS_GUIDANCE = "NeedsGuidance"


class ExpressionFate(str, Enum):
    """Overall compositional evaluation fate under a situation."""

    INTACT = "INTACT"
    NEEDS_GUIDANCE = "NEEDS_GUIDANCE"
    OPEN_LOCUS = "OPEN_LOCUS"
    CONFLICT_BOTTOM = "CONFLICT_BOTTOM"


class FiberStatus(str, Enum):
    """Fiber-equivalence verdict in a situation."""

    CONTEXT_EQ = "ContextEq"
    FIBER_SPLIT = "FiberSplit"
    CONFLICT_BOTTOM = "BottomConflict"


class GuidanceKind(str, Enum):
    """Explicit cause classifying why a slot requires live guidance."""

    STRUCTURAL_UNDERSPECIFICATION = "STRUCTURAL_UNDERSPECIFICATION"
    EMERGENT_COMPOSITIONAL_SPLIT = "EMERGENT_COMPOSITIONAL_SPLIT"
    FALSE_SPECIFICITY_CONFLICT = "FALSE_SPECIFICITY_CONFLICT"
    SITUATION_SHIFT_INVALIDATION = "SITUATION_SHIFT_INVALIDATION"
    UNMAPPED_YET_OPEN_LOCUS = "UNMAPPED_YET_OPEN_LOCUS"
    IDIOM_DRIFT_ATOMIC = "IDIOM_DRIFT_ATOMIC"
    FW2_NORMATIVE_SMUGGLING = "FW2_NORMATIVE_SMUGGLING"


def _reject_float_token(token: str) -> Any:
    raise ValueError(f"Floating-point literal forbidden in exact refinement JSON: {token!r}")


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite constant forbidden in exact refinement JSON: {token!r}")


def _reject_float(value: Any, context: str) -> None:
    """Reject floating-point values to keep lattice evaluation exact."""
    if isinstance(value, float):
        raise TypeError(f"{context} must not contain float; use int, Fraction, or discrete symbols")
    if isinstance(value, (tuple, list, set, frozenset)):
        for item in value:
            _reject_float(item, context)
    elif isinstance(value, Mapping):
        for k, v in value.items():
            _reject_float(k, context)
            _reject_float(v, context)


def _is_exact_number(val: Any) -> bool:
    return not isinstance(val, bool) and isinstance(val, (int, Fraction))


def normalize_classical_text(text: str) -> str:
    """Apply 1-to-1 Traditional -> Simplified mapping, never altering ``如``."""
    return "".join(TRAD_TO_SIMP_MAP.get(ch, ch) if ch != "如" else "如" for ch in text)


@dataclass(frozen=True, slots=True)
class FieldConstraint:
    """Exact algebraic constraint on a single named situation dimension."""

    allowed: frozenset[Any] | None = None
    excluded: frozenset[Any] = frozenset()
    min_val: int | Fraction | None = None
    min_inclusive: bool = True
    max_val: int | Fraction | None = None
    max_inclusive: bool = True

    def __post_init__(self) -> None:
        _reject_float(self.allowed, "FieldConstraint.allowed")
        _reject_float(self.excluded, "FieldConstraint.excluded")
        if self.min_val is not None and not _is_exact_number(self.min_val):
            raise TypeError("FieldConstraint.min_val must be int, Fraction, or None")
        if self.max_val is not None and not _is_exact_number(self.max_val):
            raise TypeError("FieldConstraint.max_val must be int, Fraction, or None")

    def _num_satisfies_bounds(self, val: int | Fraction) -> bool:
        if self.min_val is not None:
            if self.min_inclusive and val < self.min_val:
                return False
            if not self.min_inclusive and val <= self.min_val:
                return False
        if self.max_val is not None:
            if self.max_inclusive and val > self.max_val:
                return False
            if not self.max_inclusive and val >= self.max_val:
                return False
        return True

    def is_vacuous(self) -> bool:
        """Return True iff this constraint imposes no restriction (``⊤``)."""
        return (
            self.allowed is None
            and not self.excluded
            and self.min_val is None
            and self.max_val is None
        )

    def _effective_singleton(self) -> frozenset[Any] | None:
        """Return singleton ``{v}`` when bounds collapse to one exact point."""
        if (
            self.min_val is not None
            and self.max_val is not None
            and self.min_val == self.max_val
            and self.min_inclusive
            and self.max_inclusive
        ):
            if self.min_val in self.excluded:
                return frozenset()
            if self.allowed is not None and self.min_val not in self.allowed:
                return frozenset()
            return frozenset({self.min_val})
        return None

    def is_empty(self) -> bool:
        """Return True iff this constraint is unsatisfiable (``⊥``)."""
        if self.min_val is not None and self.max_val is not None:
            if self.min_val > self.max_val:
                return True
            if self.min_val == self.max_val:
                if not (self.min_inclusive and self.max_inclusive):
                    return True
                if self.min_val in self.excluded:
                    return True
                if self.allowed is not None and self.min_val not in self.allowed:
                    return True
        if self.allowed is not None:
            surviving = self.effective_allowed()
            if not surviving:
                return True
        return False

    def effective_allowed(self) -> frozenset[Any] | None:
        """Return pruned discrete allowed set when ``allowed`` is finite."""
        if self.allowed is None:
            return None
        kept: list[Any] = []
        for item in self.allowed:
            if item in self.excluded:
                continue
            if self.min_val is not None or self.max_val is not None:
                if not _is_exact_number(item):
                    continue
                if not self._num_satisfies_bounds(item):
                    continue
            kept.append(item)
        return frozenset(kept)

    def matches_value(self, value: Any) -> bool:
        """Return True iff concrete ``value`` satisfies this constraint."""
        if value in self.excluded:
            return False
        if self.allowed is not None and value not in self.allowed:
            return False
        if self.min_val is not None or self.max_val is not None:
            if not _is_exact_number(value):
                return False
            if not self._num_satisfies_bounds(value):
                return False
        return True

    def meet(self, other: FieldConstraint) -> FieldConstraint:
        """Return greatest lower bound (``self ⊓ other``) on this field."""
        if self.allowed is not None and other.allowed is not None:
            new_allowed: frozenset[Any] | None = self.allowed & other.allowed
        elif self.allowed is not None:
            new_allowed = self.allowed
        else:
            new_allowed = other.allowed

        new_excluded = self.excluded | other.excluded

        if self.min_val is None:
            n_min, n_min_inc = other.min_val, other.min_inclusive
        elif other.min_val is None:
            n_min, n_min_inc = self.min_val, self.min_inclusive
        elif self.min_val > other.min_val:
            n_min, n_min_inc = self.min_val, self.min_inclusive
        elif other.min_val > self.min_val:
            n_min, n_min_inc = other.min_val, other.min_inclusive
        else:
            n_min = self.min_val
            n_min_inc = self.min_inclusive and other.min_inclusive

        if self.max_val is None:
            n_max, n_max_inc = other.max_val, other.max_inclusive
        elif other.max_val is None:
            n_max, n_max_inc = self.max_val, self.max_inclusive
        elif self.max_val < other.max_val:
            n_max, n_max_inc = self.max_val, self.max_inclusive
        elif other.max_val < self.max_val:
            n_max, n_max_inc = other.max_val, other.max_inclusive
        else:
            n_max = self.max_val
            n_max_inc = self.max_inclusive and other.max_inclusive

        merged = FieldConstraint(
            allowed=new_allowed,
            excluded=new_excluded,
            min_val=n_min,
            min_inclusive=n_min_inc,
            max_val=n_max,
            max_inclusive=n_max_inc,
        )
        eff = merged.effective_allowed()
        if eff is not None:
            return FieldConstraint(
                allowed=eff,
                excluded=new_excluded,
                min_val=n_min,
                min_inclusive=n_min_inc,
                max_val=n_max,
                max_inclusive=n_max_inc,
            )
        return merged

    def refines(self, other: FieldConstraint) -> bool:
        """Return True iff ``self ⊑ other`` (every value allowed by self satisfies other)."""
        if self.is_empty():
            return True
        if other.is_empty():
            return False
        s_eff = self.effective_allowed()
        if s_eff is not None:
            return all(other.matches_value(v) for v in s_eff)
        s_singleton = self._effective_singleton()
        if s_singleton is not None:
            return all(other.matches_value(v) for v in s_singleton)
        if other.allowed is not None:
            return False
        for ex in other.excluded:
            if self.matches_value(ex):
                return False
        s_min_inc = self.min_inclusive and (self.min_val not in self.excluded)
        s_max_inc = self.max_inclusive and (self.max_val not in self.excluded)
        if other.min_val is not None:
            if self.min_val is None:
                return False
            if self.min_val < other.min_val:
                return False
            if self.min_val == other.min_val and s_min_inc and not other.min_inclusive:
                return False
        if other.max_val is not None:
            if self.max_val is None:
                return False
            if self.max_val > other.max_val:
                return False
            if self.max_val == other.max_val and s_max_inc and not other.max_inclusive:
                return False
        return True


@dataclass(frozen=True, slots=True)
class SituationCondition:
    """Refinement-lattice element over situation state constraints.

    Supports intersection (``⊓`` via ``meet`` or ``&``), monotone narrowing
    order (``⊑`` via ``refines`` or ``<=``), and false-specificity conflict
    detection (``⊥`` via ``is_bottom``).
    """

    constraints: tuple[tuple[str, FieldConstraint], ...] = ()
    is_bottom: bool = False
    conflict_reason: str = ""
    label: str = ""

    def __post_init__(self) -> None:
        normalized: dict[str, FieldConstraint] = {}
        for k, fc in self.constraints:
            key = str(k)
            normalized[key] = normalized[key].meet(fc) if key in normalized else fc
        items = tuple(sorted(normalized.items(), key=lambda kv: kv[0]))
        object.__setattr__(self, "constraints", items)
        if not self.is_bottom:
            for k, fc in items:
                if fc.is_empty():
                    object.__setattr__(self, "is_bottom", True)
                    if not self.conflict_reason:
                        object.__setattr__(self, "conflict_reason", f"unsatisfiable constraint on '{k}'")
                    break

    @classmethod
    def top(cls, label: str = "⊤") -> SituationCondition:
        """Return the vacuous top element ``⊤``."""
        return cls(constraints=(), is_bottom=False, label=label)

    @classmethod
    def bottom(cls, reason: str = "explicit_conflict", label: str = "⊥") -> SituationCondition:
        """Return the inconsistent bottom element ``⊥``."""
        return cls(constraints=(), is_bottom=True, conflict_reason=reason, label=label)

    @classmethod
    def eq(cls, field_name: str, value: Any, label: str = "") -> SituationCondition:
        """Construct an equality constraint ``field_name == value``."""
        _reject_float(value, f"SituationCondition.eq({field_name!r})")
        return cls(
            constraints=((field_name, FieldConstraint(allowed=frozenset({value}))),),
            label=label or f"{field_name}={value!r}",
        )

    @classmethod
    def neq(cls, field_name: str, value: Any, label: str = "") -> SituationCondition:
        """Construct an inequality constraint ``field_name != value``."""
        _reject_float(value, f"SituationCondition.neq({field_name!r})")
        return cls(
            constraints=((field_name, FieldConstraint(excluded=frozenset({value}))),),
            label=label or f"{field_name}!={value!r}",
        )

    @classmethod
    def in_set(cls, field_name: str, values: Iterable[Any], label: str = "") -> SituationCondition:
        """Construct a set-membership constraint ``field_name ∈ values``."""
        val_set = frozenset(values)
        _reject_float(val_set, f"SituationCondition.in_set({field_name!r})")
        return cls(
            constraints=((field_name, FieldConstraint(allowed=val_set)),),
            label=label or f"{field_name}∈{sorted(val_set, key=repr)}",
        )

    @classmethod
    def bounds(
        cls,
        field_name: str,
        *,
        min_val: int | Fraction | None = None,
        min_inclusive: bool = True,
        max_val: int | Fraction | None = None,
        max_inclusive: bool = True,
        label: str = "",
    ) -> SituationCondition:
        """Construct an exact integer/rational interval constraint."""
        return cls(
            constraints=(
                (
                    field_name,
                    FieldConstraint(
                        min_val=min_val,
                        min_inclusive=min_inclusive,
                        max_val=max_val,
                        max_inclusive=max_inclusive,
                    ),
                ),
            ),
            label=label or f"bounds({field_name})",
        )

    def constrained_fields(self) -> tuple[str, ...]:
        """Return sorted field names constrained by this condition."""
        return tuple(k for k, _ in self.constraints)

    def get_constraint(self, field_name: str) -> FieldConstraint | None:
        """Return constraint on ``field_name``, or None if unconstrained."""
        for k, fc in self.constraints:
            if k == field_name:
                return fc
        return None

    def matches(self, world_state: Mapping[str, Any]) -> bool:
        """Return True iff ``world_state`` satisfies all constraints."""
        if self.is_bottom:
            return False
        for k, fc in self.constraints:
            if k not in world_state:
                return False
            if not fc.matches_value(world_state[k]):
                return False
        return True

    def meet(self, other: SituationCondition) -> SituationCondition:
        """Lattice intersection ``self ⊓ other`` with automatic ``⊥`` detection."""
        if self.is_bottom:
            return self
        if other.is_bottom:
            return other
        merged: dict[str, FieldConstraint] = dict(self.constraints)
        for k, fc in other.constraints:
            if k in merged:
                joined = merged[k].meet(fc)
                if joined.is_empty():
                    return SituationCondition.bottom(
                        reason=f"conflict on '{k}' between {self.label or 'lhs'} and {other.label or 'rhs'}"
                    )
                merged[k] = joined
            else:
                merged[k] = fc
        new_label = " ⊓ ".join(p for p in (self.label, other.label) if p)
        return SituationCondition(constraints=tuple(merged.items()), label=new_label)

    def __and__(self, other: SituationCondition) -> SituationCondition:
        return self.meet(other)

    def refines(self, other: SituationCondition) -> bool:
        """Lattice partial order ``self ⊑ other`` (monotone narrowing)."""
        if self.is_bottom:
            return True
        if other.is_bottom:
            return False
        self_map = dict(self.constraints)
        for k, other_fc in other.constraints:
            if other_fc.is_vacuous():
                continue
            if k not in self_map:
                return False
            if not self_map[k].refines(other_fc):
                return False
        return True

    def __le__(self, other: SituationCondition) -> bool:
        return self.refines(other)


@dataclass(frozen=True, slots=True)
class SituationWorld:
    """Single candidate world-state ``w ∈ Ω_σ`` with observable outcome."""

    world_id: str
    state: Mapping[str, Any]
    outcome: str
    note: str = ""

    def __post_init__(self) -> None:
        _reject_float(self.state, f"SituationWorld({self.world_id!r}).state")
        object.__setattr__(self, "state", dict(self.state))


@dataclass(frozen=True, slots=True)
class FiberAnalysis:
    """Result of checking ``ContextEq`` / ``FiberSplit`` in a situation."""

    status: FiberStatus
    matching_world_ids: tuple[str, ...]
    outcomes_observed: tuple[str, ...]
    witness_pair: tuple[str, str] | None = None
    differing_fields: tuple[str, ...] = ()
    detail: str = ""


@dataclass(frozen=True, slots=True)
class SituationModel:
    """Explicit finite situation ``σ`` over candidate worlds ``Ω_σ``."""

    situation_id: str
    domain: str
    worlds: tuple[SituationWorld, ...]
    description: str = ""
    default_cue_keys: tuple[str, ...] = ()
    verified_invariant_slots: frozenset[str] = frozenset()
    calibrated_idioms: Mapping[str, SituationCondition] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "worlds", tuple(self.worlds))
        object.__setattr__(self, "verified_invariant_slots", frozenset(self.verified_invariant_slots))
        object.__setattr__(self, "calibrated_idioms", dict(self.calibrated_idioms))

    def extension(self, cond: SituationCondition) -> tuple[SituationWorld, ...]:
        """Return all worlds ``w ∈ Ω_σ`` satisfying ``cond``."""
        if cond.is_bottom:
            return ()
        return tuple(w for w in self.worlds if cond.matches(w.state))

    def check_fiber(
        self,
        cond: SituationCondition,
        cue_keys: tuple[str, ...] | None = None,
    ) -> FiberAnalysis:
        """Check whether ``cond`` satisfies ``ContextEq`` or induces a ``FiberSplit``."""
        matched = self.extension(cond)
        if not matched:
            return FiberAnalysis(
                status=FiberStatus.CONFLICT_BOTTOM,
                matching_world_ids=(),
                outcomes_observed=(),
                detail=cond.conflict_reason or f"Empty extension Ext_σ({cond.label}) = ∅ in {self.situation_id}",
            )

        outcomes = tuple(sorted({w.outcome for w in matched}))
        world_ids = tuple(w.world_id for w in matched)
        keys_to_group = cue_keys if cue_keys is not None else self.default_cue_keys

        if keys_to_group:
            by_cue: dict[tuple[Any, ...], list[SituationWorld]] = {}
            for w in matched:
                sig = tuple(w.state.get(k) for k in keys_to_group)
                by_cue.setdefault(sig, []).append(w)
            for sig, group in by_cue.items():
                grp_outcomes = {w.outcome for w in group}
                if len(grp_outcomes) > 1:
                    w1 = group[0]
                    w2 = next(w for w in group[1:] if w.outcome != w1.outcome)
                    diff = tuple(
                        sorted(
                            k
                            for k in (set(w1.state) | set(w2.state))
                            if w1.state.get(k) != w2.state.get(k)
                        )
                    )
                    return FiberAnalysis(
                        status=FiberStatus.FIBER_SPLIT,
                        matching_world_ids=world_ids,
                        outcomes_observed=outcomes,
                        witness_pair=(w1.world_id, w2.world_id),
                        differing_fields=diff,
                        detail=(
                            f"FiberSplit on cue={sig!r} in {self.situation_id}: "
                            f"{w1.world_id}({w1.outcome}) vs {w2.world_id}({w2.outcome})"
                        ),
                    )
            return FiberAnalysis(
                status=FiberStatus.CONTEXT_EQ,
                matching_world_ids=world_ids,
                outcomes_observed=outcomes,
                detail=(
                    f"ContextEq holds across {len(matched)} worlds over "
                    f"{len(by_cue)} cue group(s) {tuple(keys_to_group)!r}"
                ),
            )

        if len(outcomes) == 1:
            return FiberAnalysis(
                status=FiberStatus.CONTEXT_EQ,
                matching_world_ids=world_ids,
                outcomes_observed=outcomes,
                detail=f"ContextEq holds across {len(matched)} worlds ({outcomes[0]})",
            )

        w1 = matched[0]
        w2 = next(w for w in matched[1:] if w.outcome != w1.outcome)
        diff = tuple(
            sorted(k for k in (set(w1.state) | set(w2.state)) if w1.state.get(k) != w2.state.get(k))
        )
        return FiberAnalysis(
            status=FiberStatus.FIBER_SPLIT,
            matching_world_ids=world_ids,
            outcomes_observed=outcomes,
            witness_pair=(w1.world_id, w2.world_id),
            differing_fields=diff,
            detail=(
                f"FiberSplit in {self.situation_id}: {w1.world_id}({w1.outcome}) vs "
                f"{w2.world_id}({w2.outcome}); split dims={diff}"
            ),
        )

    def inspect_slot_invariance(
        self,
        slot: str,
        preserved_cond: SituationCondition,
        *,
        is_required_frame_slot: bool = False,
    ) -> tuple[bool, str, tuple[str, str] | None]:
        """Check whether omitting ``slot`` under ``preserved_cond`` is fiber-constant."""
        matched = self.extension(preserved_cond)
        if not matched:
            return False, "empty_extension_bottom", None

        slot_values = sorted({w.state[slot] for w in matched if slot in w.state}, key=repr)
        outcomes = sorted({w.outcome for w in matched})

        if len(outcomes) > 1:
            w_first = matched[0]
            w_other = next(w for w in matched[1:] if w.outcome != w_first.outcome)
            if w_first.state.get(slot) != w_other.state.get(slot):
                return (
                    False,
                    f"slot '{slot}' crosses FiberSplit ({w_first.outcome} vs {w_other.outcome})",
                    (w_first.world_id, w_other.world_id),
                )
            for i, wa in enumerate(matched):
                for wb in matched[i + 1 :]:
                    if wa.outcome != wb.outcome and wa.state.get(slot) != wb.state.get(slot):
                        return (
                            False,
                            f"slot '{slot}' splits fiber ({wa.outcome} vs {wb.outcome})",
                            (wa.world_id, wb.world_id),
                        )
            return (
                False,
                f"residual FiberSplit persists even after fixing '{slot}'",
                (w_first.world_id, w_other.world_id),
            )

        if is_required_frame_slot and slot not in self.verified_invariant_slots and len(slot_values) < 2:
            return (
                False,
                f"required frame slot '{slot}' unframed and lacks multi-value invariance witness in {self.situation_id}",
                None,
            )

        return True, f"fiber-constant across {len(matched)} worlds (values={slot_values})", None


@dataclass(frozen=True, slots=True)
class OmissionRecord:
    """Tracked omission entry inside ``ScopeGuard``."""

    slot_name: str
    default_condition: SituationCondition
    status: PartitionBucket
    baseline_situation_id: str
    current_situation_id: str
    is_required_frame_slot: bool = False
    elevated_from: PartitionBucket | None = None
    invalidation_reason: str = ""
    witness_pair: tuple[str, str] | None = None
    certification: str = OVERALL_CERTIFICATION


class ScopeGuard:
    """Tracks safely omitted conditions and invalidates them on ``σ -> σ'`` shifts."""

    def __init__(self, baseline_situation: SituationModel, preserved_cond: SituationCondition) -> None:
        self.baseline_situation: SituationModel = baseline_situation
        self.current_situation: SituationModel = baseline_situation
        self.preserved_cond: SituationCondition = preserved_cond
        self.records: dict[str, OmissionRecord] = {}
        self.history: list[dict[str, Any]] = []

    def register_omission(
        self,
        slot_name: str,
        default_condition: SituationCondition | None = None,
        *,
        is_required_frame_slot: bool = False,
    ) -> OmissionRecord:
        """Evaluate whether ``slot_name`` is ``SafelyOmitted`` in the current situation."""
        cond = default_condition or SituationCondition.top(label=f"default({slot_name})")
        safe, reason, witness = self.current_situation.inspect_slot_invariance(
            slot_name,
            self.preserved_cond,
            is_required_frame_slot=is_required_frame_slot,
        )
        if safe and cond.constraints:
            combined = self.preserved_cond.meet(cond)
            if combined.is_bottom or not self.current_situation.extension(combined):
                safe = False
                reason = f"default condition for '{slot_name}' conflicts with current situation"

        status = PartitionBucket.SAFELY_OMITTED if safe else PartitionBucket.NEEDS_GUIDANCE
        rec = OmissionRecord(
            slot_name=slot_name,
            default_condition=cond,
            status=status,
            baseline_situation_id=self.baseline_situation.situation_id,
            current_situation_id=self.current_situation.situation_id,
            is_required_frame_slot=is_required_frame_slot,
            invalidation_reason="" if safe else reason,
            witness_pair=witness,
        )
        self.records[slot_name] = rec
        self.history.append({
            "event": "register",
            "situation_id": self.current_situation.situation_id,
            "slot": slot_name,
            "status": status.value,
            "reason": reason,
        })
        return rec

    def transition_situation(
        self,
        new_situation: SituationModel,
        *,
        preserved_cond: SituationCondition | None = None,
    ) -> tuple[OmissionRecord, ...]:
        """Shift ``σ -> σ'`` and automatically invalidate newly splitting omissions."""
        if preserved_cond is not None:
            self.preserved_cond = preserved_cond
        prev_id = self.current_situation.situation_id
        self.current_situation = new_situation

        elevated: list[OmissionRecord] = []
        updated: dict[str, OmissionRecord] = {}
        for slot_name, rec in self.records.items():
            safe, reason, witness = new_situation.inspect_slot_invariance(
                slot_name,
                self.preserved_cond,
                is_required_frame_slot=rec.is_required_frame_slot,
            )
            if safe and rec.default_condition.constraints:
                combined = self.preserved_cond.meet(rec.default_condition)
                if combined.is_bottom or not new_situation.extension(combined):
                    safe = False
                    reason = f"default condition for '{slot_name}' falsified in {new_situation.situation_id}"

            if rec.status is PartitionBucket.NEEDS_GUIDANCE:
                # M5 (matching Lean `DaoliGrammar.FiniteBasisRefinement.revalidateOnShift`):
                # never silently demote NEEDS_GUIDANCE -> SAFELY_OMITTED on a shift;
                # resolution requires explicit `探` guidance.
                preserved_reason = (
                    rec.invalidation_reason
                    or (
                        f"NEEDS_GUIDANCE preserved across shift "
                        f"({prev_id}->{new_situation.situation_id}); requires explicit 探 resolution"
                    )
                )
                updated[slot_name] = OmissionRecord(
                    slot_name=slot_name,
                    default_condition=rec.default_condition,
                    status=PartitionBucket.NEEDS_GUIDANCE,
                    baseline_situation_id=rec.baseline_situation_id,
                    current_situation_id=new_situation.situation_id,
                    is_required_frame_slot=rec.is_required_frame_slot,
                    elevated_from=rec.elevated_from,
                    invalidation_reason=preserved_reason if safe else reason,
                    witness_pair=rec.witness_pair if safe else witness,
                )
            elif not safe:
                new_rec = OmissionRecord(
                    slot_name=slot_name,
                    default_condition=rec.default_condition,
                    status=PartitionBucket.NEEDS_GUIDANCE,
                    baseline_situation_id=rec.baseline_situation_id,
                    current_situation_id=new_situation.situation_id,
                    is_required_frame_slot=rec.is_required_frame_slot,
                    elevated_from=PartitionBucket.SAFELY_OMITTED,
                    invalidation_reason=f"SITUATION_SHIFT({prev_id}->{new_situation.situation_id}): {reason}",
                    witness_pair=witness,
                )
                elevated.append(new_rec)
                updated[slot_name] = new_rec
            else:
                updated[slot_name] = OmissionRecord(
                    slot_name=slot_name,
                    default_condition=rec.default_condition,
                    status=PartitionBucket.SAFELY_OMITTED,
                    baseline_situation_id=rec.baseline_situation_id,
                    current_situation_id=new_situation.situation_id,
                    is_required_frame_slot=rec.is_required_frame_slot,
                    elevated_from=rec.elevated_from,
                    invalidation_reason="",
                    witness_pair=None,
                )

        self.records = updated
        self.history.append({
            "event": "situation_shift",
            "from": prev_id,
            "to": new_situation.situation_id,
            "elevated_slots": [r.slot_name for r in elevated],
        })
        return tuple(elevated)


@dataclass(frozen=True, slots=True)
class ClauseSpec:
    """Single compositional clause in a ``B_0`` / Wen expression."""

    clause_id: str
    raw_text: str
    condition: SituationCondition
    basis_glyphs: tuple[str, ...] = ()
    required_slots: tuple[str, ...] = ()
    unmapped_tokens: tuple[str, ...] = ()
    idiom_drift_tokens: tuple[str, ...] = ()
    fw2_normative_tokens: tuple[str, ...] = ()
    local_frame_condition: SituationCondition | None = None
    joint_effect_condition: SituationCondition | None = None


@dataclass(frozen=True, slots=True)
class ComposedExpression:
    """Composed ``B_0`` expression subject to tri-partition under ``σ``."""

    expr_id: str
    raw_text: str
    clauses: tuple[ClauseSpec, ...]
    composition_op: str = "合"
    omitted_candidates: tuple[str, ...] = ()
    explicit_condition: SituationCondition | None = None


@dataclass(frozen=True, slots=True)
class PartitionItem:
    """Single item placed into one of the three tri-partition buckets."""

    slot_or_token: str
    bucket: PartitionBucket
    reason: str
    kind: GuidanceKind | None = None
    locus_tag: str = ""
    witness_pair: tuple[str, str] | None = None
    elevated_from: PartitionBucket | None = None


@dataclass(frozen=True, slots=True)
class TriPartitionResult:
    """Complete first-class tri-partition report for an expression in ``σ``."""

    expr_id: str
    situation_id: str
    preserved: tuple[PartitionItem, ...]
    safely_omitted: tuple[PartitionItem, ...]
    needs_guidance: tuple[PartitionItem, ...]
    fate: ExpressionFate
    composed_condition: SituationCondition
    fiber_analysis: FiberAnalysis
    emergent_compositional_split: bool = False
    conflict_bottom: bool = False
    has_open_locus: bool = False
    fw2_smuggling_detected: bool = False
    certification: str = OVERALL_CERTIFICATION

    def is_intact(self) -> bool:
        """Return True iff expression is genuinely ``INTACT`` within ``σ``."""
        return self.fate is ExpressionFate.INTACT

    def to_dict(self) -> dict[str, Any]:
        """Serialize tri-partition verdict cleanly without floats."""
        return {
            "expr_id": self.expr_id,
            "situation_id": self.situation_id,
            "fate": self.fate.value,
            "fiber_status": self.fiber_analysis.status.value,
            "emergent_compositional_split": self.emergent_compositional_split,
            "conflict_bottom": self.conflict_bottom,
            "has_open_locus": self.has_open_locus,
            "fw2_smuggling_detected": self.fw2_smuggling_detected,
            "certification": self.certification,
            "preserved": [
                {"slot": i.slot_or_token, "reason": i.reason}
                for i in self.preserved
            ],
            "safely_omitted": [
                {"slot": i.slot_or_token, "reason": i.reason}
                for i in self.safely_omitted
            ],
            "needs_guidance": [
                {
                    "slot": i.slot_or_token,
                    "kind": i.kind.value if i.kind else None,
                    "locus_tag": i.locus_tag,
                    "reason": i.reason,
                    "witness_pair": list(i.witness_pair) if i.witness_pair else None,
                }
                for i in self.needs_guidance
            ],
        }


@dataclass(frozen=True, slots=True)
class GuidanceInput:
    """Live guidance update resolving a ``NeedsGuidance`` slot or locus.

    Note: ``mark_resolved_unmapped`` is retained solely as a deprecated no-op
    compatibility parameter and NEVER deletes ``unmapped_yet`` entries; Rule 2
    resolution requires an explicit ``verified_replacements`` mapping in
    ``resolve_guidance``.
    """

    target_slot: str
    refinement: SituationCondition | None = None
    calibrated_idiom_condition: SituationCondition | None = None
    mark_resolved_unmapped: str | None = None


@dataclass(frozen=True, slots=True)
class GuidanceResolutionReport:
    """Audit receipt for monotone live-guidance resolution."""

    prior_partition: TriPartitionResult
    resolved_partition: TriPartitionResult
    resolved_to_preserved: tuple[str, ...]
    resolved_to_safely_omitted: tuple[str, ...]
    remaining_needs_guidance: tuple[str, ...]
    monotone_narrowing_verified: bool
    certification: str = OVERALL_CERTIFICATION


def _compose_conditions(expr: ComposedExpression) -> SituationCondition:
    """Compute the lattice meet ``⊓`` of all clause conditions in ``expr``."""
    acc = expr.explicit_condition if expr.explicit_condition is not None else SituationCondition.top(label=expr.expr_id)
    for cl in expr.clauses:
        acc = acc.meet(cl.condition)
        if cl.joint_effect_condition is not None:
            acc = acc.meet(cl.joint_effect_condition)
    return acc


def _detect_emergent_split(
    expr: ComposedExpression,
    situation: SituationModel,
    composed_cond: SituationCondition,
    composed_fiber: FiberAnalysis,
) -> tuple[bool, tuple[str, ...], tuple[str, str] | None]:
    """Detect compositional fiber splits relative to caller-supplied local frames.

    Under a shared scope (``local_frame_condition is None``), ``Ext_σ(c1 ⊓ c2)``
    is a subset of each clause's extension ``Ext_σ(ci)``, so shared-scope
    ``ContextEq`` is preserved under meet (``no_emergent_split_under_shared_scope``)
    and this detector cannot fire. It fires strictly when clauses carry
    caller-supplied ``local_frame_condition`` scopes (isolating single-clause
    regimes) whose composition exits those local frames and requires the
    scope join (``composition_requires_scope_join``).
    """
    if composed_fiber.status is not FiberStatus.FIBER_SPLIT or len(expr.clauses) < 2:
        return False, (), None

    individually_exact = True
    for cl in expr.clauses:
        # With local_frame_condition=None this checks cl.condition on the shared scope,
        # where Ext_σ(composed_cond) ⊆ Ext_σ(cl.condition) prevents an emergent split.
        local_cond = cl.local_frame_condition if cl.local_frame_condition is not None else cl.condition
        cl_fiber = situation.check_fiber(local_cond)
        if cl_fiber.status is not FiberStatus.CONTEXT_EQ:
            individually_exact = False
            break

    if not individually_exact:
        return False, (), None

    preserved_fields = set(composed_cond.constrained_fields())
    split_dims = tuple(f for f in composed_fiber.differing_fields if f not in preserved_fields)
    if not split_dims:
        split_dims = composed_fiber.differing_fields or ("emergent_coupling",)
    return True, split_dims, composed_fiber.witness_pair


def _normalize_verified_replacement(tok: str, entry: Any) -> tuple[str, SituationCondition | None]:
    """Validate an explicit Rule-2 verified replacement entry with provenance.

    Returns ``(provenance_reason, optional_condition)``. Rejects evidence-free
    or placeholder entries (empty strings, dead-character markers, bottom or
    vacuous conditions, or mappings lacking provenance).
    """
    _reject_float(entry, f"verified_replacements[{tok!r}]")
    if entry is None or isinstance(entry, bool):
        raise ValueError(f"verified_replacements[{tok!r}] requires explicit replacement and provenance")

    if isinstance(entry, SituationCondition):
        if entry.is_bottom:
            raise ValueError(f"verified_replacements[{tok!r}] condition cannot be bottom (⊥)")
        if not entry.constraints:
            raise ValueError(f"verified_replacements[{tok!r}] condition cannot be vacuous (⊤)")
        prov = entry.label or ",".join(entry.constrained_fields())
        return (
            f"Rule 2 verified replacement for '{tok}' via situational condition (provenance: {prov})",
            entry,
        )

    if isinstance(entry, Mapping):
        cond_val = entry.get("condition")
        if cond_val is not None:
            if not isinstance(cond_val, SituationCondition):
                raise TypeError(f"verified_replacements[{tok!r}]['condition'] must be SituationCondition")
            if cond_val.is_bottom or not cond_val.constraints:
                raise ValueError(f"verified_replacements[{tok!r}]['condition'] must be non-empty and non-bottom")
        repl_raw = entry.get("replacement") or entry.get("target") or entry.get("glyph")
        prov_raw = entry.get("provenance") or entry.get("source") or entry.get("evidence") or entry.get("witness")
        prov = str(prov_raw).strip() if prov_raw is not None else ""
        if not prov:
            raise ValueError(f"verified_replacements[{tok!r}] must include non-empty provenance/source/evidence")
        repl = str(repl_raw).strip() if repl_raw is not None else ""
        if not repl and cond_val is None:
            raise ValueError(f"verified_replacements[{tok!r}] must include replacement or condition")
        if any(bad in repl.lower() for bad in ("dead", "死字")):
            raise ValueError(f"Rule 2 violation: dead-character marker forbidden in verified_replacements[{tok!r}]")
        repl_desc = repl or (cond_val.label if cond_val is not None else "")
        return (
            f"Rule 2 verified replacement for '{tok}' -> '{repl_desc}' (provenance: {prov})",
            cond_val,
        )

    if isinstance(entry, tuple) and len(entry) == 2:
        repl_raw, prov_raw = entry
        prov = str(prov_raw).strip() if prov_raw is not None else ""
        if not prov:
            raise ValueError(f"verified_replacements[{tok!r}] tuple must include non-empty provenance")
        if isinstance(repl_raw, SituationCondition):
            if repl_raw.is_bottom or not repl_raw.constraints:
                raise ValueError(f"verified_replacements[{tok!r}] condition cannot be bottom or vacuous")
            repl_desc = repl_raw.label or ",".join(repl_raw.constrained_fields())
            return (
                f"Rule 2 verified replacement for '{tok}' via '{repl_desc}' (provenance: {prov})",
                repl_raw,
            )
        repl = str(repl_raw).strip() if repl_raw is not None else ""
        if not repl or any(bad in repl.lower() for bad in ("dead", "死字")):
            raise ValueError(f"verified_replacements[{tok!r}] tuple must include non-empty valid replacement")
        return (
            f"Rule 2 verified replacement for '{tok}' -> '{repl}' (provenance: {prov})",
            None,
        )

    if isinstance(entry, str):
        text = entry.strip()
        if not text or any(bad in text.lower() for bad in ("dead", "死字")):
            raise ValueError(f"verified_replacements[{tok!r}] string must be non-empty and not dead-character")
        return (
            f"Rule 2 verified replacement for '{tok}' (provenance: {text})",
            None,
        )

    raise TypeError(
        f"verified_replacements[{tok!r}] must be Mapping, (replacement, provenance) tuple, "
        f"SituationCondition, or non-empty str; got {type(entry).__name__}"
    )


def _normalize_verified_replacements_map(
    verified_replacements: Mapping[str, Any] | None,
) -> dict[str, tuple[str, SituationCondition | None]]:
    """Normalize and validate an explicit ``verified_replacements`` mapping."""
    if not verified_replacements:
        return {}
    normalized: dict[str, tuple[str, SituationCondition | None]] = {}
    for raw_key, entry in verified_replacements.items():
        tok = str(raw_key).removeprefix("unmapped_yet:").strip()
        if not tok:
            raise ValueError("verified_replacements keys must be non-empty")
        normalized[tok] = _normalize_verified_replacement(tok, entry)
    return normalized


def analyze_tri_partition(
    expr: ComposedExpression,
    situation: SituationModel,
    *,
    scope_guard: ScopeGuard | None = None,
    verified_replacements: Mapping[str, Any] | None = None,
) -> TriPartitionResult:
    """Analyze ``expr`` under ``situation``, returning ``(preserved, safely_omitted, needs_guidance)``."""
    norm_replacements = _normalize_verified_replacements_map(verified_replacements)
    composed_cond = _compose_conditions(expr)
    preserved_fields = set(composed_cond.constrained_fields())
    fiber = situation.check_fiber(composed_cond)

    preserved_items: list[PartitionItem] = []
    safely_omitted_items: list[PartitionItem] = []
    guidance_items: list[PartitionItem] = []

    conflict_bottom = composed_cond.is_bottom or (fiber.status is FiberStatus.CONFLICT_BOTTOM)
    has_open_locus = False
    fw2_smuggling = False

    if not conflict_bottom:
        for field_name, _fc in composed_cond.constraints:
            preserved_items.append(
                PartitionItem(
                    slot_or_token=field_name,
                    bucket=PartitionBucket.PRESERVED,
                    reason=f"explicit constraint preserved in {situation.situation_id}",
                )
            )
    else:
        conflict_fields = composed_cond.constrained_fields() or ("composition_conflict",)
        for cf in conflict_fields:
            guidance_items.append(
                PartitionItem(
                    slot_or_token=cf,
                    bucket=PartitionBucket.NEEDS_GUIDANCE,
                    kind=GuidanceKind.FALSE_SPECIFICITY_CONFLICT,
                    locus_tag="CONFLICT_BOTTOM",
                    reason=fiber.detail or composed_cond.conflict_reason or "over-constrained bottom conflict (⊥)",
                )
            )

    seen_guidance_keys: set[str] = {i.slot_or_token for i in guidance_items}
    seen_preserved_keys: set[str] = {i.slot_or_token for i in preserved_items}
    for cl in expr.clauses:
        for tok in cl.unmapped_tokens:
            key = f"unmapped_yet:{tok}"
            if tok in norm_replacements:
                prov_reason, _ = norm_replacements[tok]
                if not conflict_bottom and key not in seen_preserved_keys:
                    seen_preserved_keys.add(key)
                    preserved_items.append(
                        PartitionItem(
                            slot_or_token=key,
                            bucket=PartitionBucket.PRESERVED,
                            locus_tag="VERIFIED_REPLACEMENT",
                            reason=prov_reason,
                        )
                    )
                continue
            has_open_locus = True
            if key not in seen_guidance_keys:
                seen_guidance_keys.add(key)
                guidance_items.append(
                    PartitionItem(
                        slot_or_token=key,
                        bucket=PartitionBucket.NEEDS_GUIDANCE,
                        kind=GuidanceKind.UNMAPPED_YET_OPEN_LOCUS,
                        locus_tag="OPEN_LOCUS",
                        reason=f"Rule 2 atomic protection: '{tok}' is unmapped_yet (never dead character)",
                    )
                )

        for idiom in cl.idiom_drift_tokens:
            if idiom in situation.calibrated_idioms:
                continue
            has_open_locus = True
            key = f"idiom_drift:{idiom}"
            if key not in seen_guidance_keys:
                seen_guidance_keys.add(key)
                guidance_items.append(
                    PartitionItem(
                        slot_or_token=key,
                        bucket=PartitionBucket.NEEDS_GUIDANCE,
                        kind=GuidanceKind.IDIOM_DRIFT_ATOMIC,
                        locus_tag="OPEN_LOCUS",
                        reason=f"Non-compositional compound '{idiom}' protected atomically as OPEN_LOCUS",
                    )
                )

        for fw2_tok in cl.fw2_normative_tokens:
            fw2_smuggling = True
            has_open_locus = True
            key = f"fw2_modal:{fw2_tok}"
            if key not in seen_guidance_keys:
                seen_guidance_keys.add(key)
                guidance_items.append(
                    PartitionItem(
                        slot_or_token=key,
                        bucket=PartitionBucket.NEEDS_GUIDANCE,
                        kind=GuidanceKind.FW2_NORMATIVE_SMUGGLING,
                        locus_tag="OPEN_LOCUS",
                        reason=f"FW2 (`独 ⊭`): normative/evaluative token '{fw2_tok}' cannot be derived from S1 dynamics",
                    )
                )

    emergent_split, emergent_dims, emergent_witness = _detect_emergent_split(
        expr, situation, composed_cond, fiber
    )
    if emergent_split:
        for dim in emergent_dims:
            if dim not in seen_guidance_keys:
                seen_guidance_keys.add(dim)
                guidance_items.append(
                    PartitionItem(
                        slot_or_token=dim,
                        bucket=PartitionBucket.NEEDS_GUIDANCE,
                        kind=GuidanceKind.EMERGENT_COMPOSITIONAL_SPLIT,
                        locus_tag="FIBER_SPLIT",
                        reason=f"Individually fiber-exact clauses split '{dim}' upon composition in {situation.situation_id}",
                        witness_pair=emergent_witness,
                    )
                )

    required_slots_ordered: list[str] = []
    for cl in expr.clauses:
        for s in cl.required_slots:
            if s not in required_slots_ordered:
                required_slots_ordered.append(s)
    required_set = set(required_slots_ordered)

    candidate_omissions: list[str] = list(required_slots_ordered)
    for s in expr.omitted_candidates:
        if s not in candidate_omissions:
            candidate_omissions.append(s)

    guard = scope_guard
    if guard is not None and guard.current_situation.situation_id != situation.situation_id:
        guard.transition_situation(situation, preserved_cond=composed_cond)

    for slot in candidate_omissions:
        if slot in preserved_fields or slot in seen_guidance_keys:
            continue
        is_req = slot in required_set

        if guard is not None and slot in guard.records:
            rec = guard.records[slot]
            if rec.status is PartitionBucket.NEEDS_GUIDANCE:
                seen_guidance_keys.add(slot)
                kind = (
                    GuidanceKind.SITUATION_SHIFT_INVALIDATION
                    if rec.elevated_from is PartitionBucket.SAFELY_OMITTED
                    else GuidanceKind.STRUCTURAL_UNDERSPECIFICATION
                )
                guidance_items.append(
                    PartitionItem(
                        slot_or_token=slot,
                        bucket=PartitionBucket.NEEDS_GUIDANCE,
                        kind=kind,
                        locus_tag="SHIFT_INVALIDATED" if rec.elevated_from else "UNDERSPECIFIED",
                        reason=rec.invalidation_reason,
                        witness_pair=rec.witness_pair,
                        elevated_from=rec.elevated_from,
                    )
                )
                continue

        if conflict_bottom:
            continue

        safe, reason, witness = situation.inspect_slot_invariance(
            slot,
            composed_cond,
            is_required_frame_slot=is_req,
        )
        if safe:
            safely_omitted_items.append(
                PartitionItem(
                    slot_or_token=slot,
                    bucket=PartitionBucket.SAFELY_OMITTED,
                    reason=reason,
                )
            )
        else:
            seen_guidance_keys.add(slot)
            guidance_items.append(
                PartitionItem(
                    slot_or_token=slot,
                    bucket=PartitionBucket.NEEDS_GUIDANCE,
                    kind=GuidanceKind.STRUCTURAL_UNDERSPECIFICATION,
                    locus_tag="UNDERSPECIFIED",
                    reason=reason,
                    witness_pair=witness,
                )
            )

    if not conflict_bottom and fiber.status is FiberStatus.FIBER_SPLIT:
        extra_dims = [f for f in fiber.differing_fields if f not in preserved_fields]
        if not any(i.slot_or_token in extra_dims or i.kind is GuidanceKind.EMERGENT_COMPOSITIONAL_SPLIT for i in guidance_items):
            target_dims = extra_dims or ["residual_fiber_split"]
            for dim in target_dims:
                if dim not in seen_guidance_keys:
                    seen_guidance_keys.add(dim)
                    guidance_items.append(
                        PartitionItem(
                            slot_or_token=dim,
                            bucket=PartitionBucket.NEEDS_GUIDANCE,
                            kind=GuidanceKind.STRUCTURAL_UNDERSPECIFICATION,
                            locus_tag="FIBER_SPLIT",
                            reason=fiber.detail,
                            witness_pair=fiber.witness_pair,
                        )
                    )

    if conflict_bottom:
        fate = ExpressionFate.CONFLICT_BOTTOM
    elif has_open_locus:
        fate = ExpressionFate.OPEN_LOCUS
    elif guidance_items:
        fate = ExpressionFate.NEEDS_GUIDANCE
    else:
        fate = ExpressionFate.INTACT

    return TriPartitionResult(
        expr_id=expr.expr_id,
        situation_id=situation.situation_id,
        preserved=tuple(preserved_items),
        safely_omitted=tuple(safely_omitted_items),
        needs_guidance=tuple(guidance_items),
        fate=fate,
        composed_condition=composed_cond,
        fiber_analysis=fiber,
        emergent_compositional_split=emergent_split,
        conflict_bottom=conflict_bottom,
        has_open_locus=has_open_locus,
        fw2_smuggling_detected=fw2_smuggling,
        certification=OVERALL_CERTIFICATION,
    )


def resolve_guidance(
    prior_expr: ComposedExpression,
    situation: SituationModel,
    guidance_updates: Sequence[GuidanceInput],
    *,
    scope_guard: ScopeGuard | None = None,
    verified_replacements: Mapping[str, Any] | None = None,
) -> GuidanceResolutionReport:
    """Monotonically supply live guidance to resolve ``NeedsGuidance`` slots.

    Rule 2: ``unmapped_yet`` entries (such as ``如``) are NEVER deleted via
    ``GuidanceInput.mark_resolved_unmapped``; they exit ``NeedsGuidance`` /
    ``OPEN_LOCUS`` ONLY when an explicit ``verified_replacements`` mapping
    with provenance moves them into ``Preserved``.
    """
    prior_part = analyze_tri_partition(prior_expr, situation, scope_guard=scope_guard)
    norm_replacements = _normalize_verified_replacements_map(verified_replacements)

    extra_cond = SituationCondition.top(label="guidance")
    new_calibrated: dict[str, SituationCondition] = dict(situation.calibrated_idioms)

    for g in guidance_updates:
        if g.refinement is not None:
            extra_cond = extra_cond.meet(g.refinement)
        if g.calibrated_idiom_condition is not None:
            idiom_name = g.target_slot.removeprefix("idiom_drift:")
            new_calibrated[idiom_name] = g.calibrated_idiom_condition
            extra_cond = extra_cond.meet(g.calibrated_idiom_condition)
        # Note: `g.mark_resolved_unmapped` is intentionally ignored (P2).

    present_unmapped = {tok for cl in prior_expr.clauses for tok in cl.unmapped_tokens}
    for tok, (_prov_reason, repl_cond) in norm_replacements.items():
        if tok in present_unmapped and repl_cond is not None:
            extra_cond = extra_cond.meet(repl_cond)

    base_explicit = prior_expr.explicit_condition or SituationCondition.top()
    narrowed_explicit = base_explicit.meet(extra_cond)
    resolved_expr = ComposedExpression(
        expr_id=prior_expr.expr_id,
        raw_text=prior_expr.raw_text,
        clauses=prior_expr.clauses,
        composition_op=prior_expr.composition_op,
        omitted_candidates=prior_expr.omitted_candidates,
        explicit_condition=narrowed_explicit,
    )

    updated_situation = SituationModel(
        situation_id=situation.situation_id,
        domain=situation.domain,
        worlds=situation.worlds,
        description=situation.description,
        default_cue_keys=situation.default_cue_keys,
        verified_invariant_slots=situation.verified_invariant_slots,
        calibrated_idioms=new_calibrated,
    )

    resolved_part = analyze_tri_partition(
        resolved_expr,
        updated_situation,
        scope_guard=scope_guard,
        verified_replacements=verified_replacements,
    )

    prior_pres = {i.slot_or_token for i in prior_part.preserved}
    prior_omit = {i.slot_or_token for i in prior_part.safely_omitted}
    prior_resolved = prior_pres | prior_omit
    prior_ng = {i.slot_or_token for i in prior_part.needs_guidance}
    new_pres = {i.slot_or_token for i in resolved_part.preserved}
    new_omit = {i.slot_or_token for i in resolved_part.safely_omitted}
    new_ng = tuple(i.slot_or_token for i in resolved_part.needs_guidance)
    new_ng_set = set(new_ng)
    new_resolved = new_pres | new_omit

    cond_narrowed = resolved_part.composed_condition.refines(prior_part.composed_condition)
    no_bottom_regression = not resolved_part.conflict_bottom
    no_pres_regression = prior_pres <= new_pres
    no_omit_to_ng_regression = not bool(prior_omit & new_ng_set)
    resolved_monotone = prior_resolved <= new_resolved
    monotone_ok = (
        cond_narrowed
        and no_bottom_regression
        and no_pres_regression
        and no_omit_to_ng_regression
        and resolved_monotone
    )

    return GuidanceResolutionReport(
        prior_partition=prior_part,
        resolved_partition=resolved_part,
        resolved_to_preserved=tuple(sorted(prior_ng & new_pres)),
        resolved_to_safely_omitted=tuple(sorted(prior_ng & new_omit)),
        remaining_needs_guidance=new_ng,
        monotone_narrowing_verified=monotone_ok,
        certification=OVERALL_CERTIFICATION,
    )


@dataclass(frozen=True, slots=True)
class BasisTable:
    """Validated finite basis ``B_0`` table loaded from ``basis_table.json``."""

    schema_version: str
    primitives: dict[str, dict[str, Any]]
    clusters: dict[str, tuple[str, ...]]
    unmapped_yet: frozenset[str]
    macro_expansions: dict[str, dict[str, Any]]
    subsumed_glyphs: frozenset[str]
    legacy_contracted_glyphs: frozenset[str]
    contraction_mappings: dict[str, Any]
    raw_payload: dict[str, Any]

    def b0_primitive_glyphs(self) -> frozenset[str]:
        """Return exact irreducible ``B_0`` primitive glyphs."""
        return frozenset(self.primitives.keys())

    def all_known_glyphs(self) -> frozenset[str]:
        """Return union of ``B_0`` primitives, 1-char macros, subsumed, and contracted glyphs."""
        single_char_macros = frozenset(k for k in self.macro_expansions if len(k) == 1 and _is_cjk(k))
        return (
            self.b0_primitive_glyphs()
            | single_char_macros
            | self.subsumed_glyphs
            | self.legacy_contracted_glyphs
        ) - self.unmapped_yet


def _is_cjk(ch: str) -> bool:
    code = ord(ch)
    return 0x4E00 <= code <= 0x9FFF


def _extract_glyph_field(entry: Mapping[str, Any]) -> str:
    for key in ("glyph", "char", "symbol", "id", "token"):
        val = entry.get(key)
        if isinstance(val, str) and val:
            return val
    raise ValueError(f"Basis primitive entry missing glyph/char key: {entry!r}")


def validate_and_load_basis_table(source: Path | str | Mapping[str, Any]) -> BasisTable:
    """Load and strictly validate ``basis_table.json`` schema (``wen-finite-basis-v1``)."""
    if isinstance(source, Path):
        payload = json.loads(
            source.read_text(encoding="utf-8"),
            parse_float=_reject_float_token,
            parse_constant=_reject_nonfinite,
        )
    elif isinstance(source, str):
        p = Path(source)
        if p.exists() and p.is_file():
            payload = json.loads(
                p.read_text(encoding="utf-8"),
                parse_float=_reject_float_token,
                parse_constant=_reject_nonfinite,
            )
        else:
            payload = json.loads(
                source,
                parse_float=_reject_float_token,
                parse_constant=_reject_nonfinite,
            )
    elif isinstance(source, Mapping):
        _reject_float(source, "basis_table")
        payload = dict(source)
    else:
        raise TypeError(f"Unsupported basis_table source type: {type(source).__name__}")

    if not isinstance(payload, dict):
        raise ValueError("basis_table.json root must be a JSON object")

    primitives: dict[str, dict[str, Any]] = {}
    clusters: dict[str, list[str]] = {}

    raw_clusters = payload.get("clusters")
    raw_primitives = payload.get("primitives")

    if isinstance(raw_primitives, list):
        for item in raw_primitives:
            if not isinstance(item, Mapping):
                continue
            g = _extract_glyph_field(item)
            primitives[g] = dict(item)
            cname = str(item.get("cluster_id") or item.get("cluster") or "default")
            clusters.setdefault(cname, []).append(g)
    elif isinstance(raw_primitives, Mapping):
        for k, item in raw_primitives.items():
            if isinstance(item, Mapping):
                g = _extract_glyph_field({"glyph": k, **item})
                primitives[g] = dict(item)
                cname = str(item.get("cluster_id") or item.get("cluster") or "default")
                clusters.setdefault(cname, []).append(g)

    if isinstance(raw_clusters, Mapping):
        for cname, cdata in raw_clusters.items():
            if isinstance(cdata, list):
                for item in cdata:
                    if isinstance(item, Mapping):
                        g = _extract_glyph_field(item)
                        primitives[g] = dict(item)
                        clusters.setdefault(str(cname), []).append(g)
                    elif isinstance(item, str) and item not in clusters.get(str(cname), []):
                        clusters.setdefault(str(cname), []).append(item)
            elif isinstance(cdata, Mapping):
                items = cdata.get("primitives") or cdata.get("glyphs") or cdata.get("members") or []
                for item in items:
                    if isinstance(item, Mapping):
                        g = _extract_glyph_field(item)
                        primitives[g] = dict(item)
                        clusters.setdefault(str(cname), []).append(g)
                    elif isinstance(item, str) and item not in clusters.get(str(cname), []):
                        clusters.setdefault(str(cname), []).append(item)
    elif isinstance(raw_clusters, list):
        for cdata in raw_clusters:
            if not isinstance(cdata, Mapping):
                continue
            cname = str(cdata.get("id") or cdata.get("cluster_id") or cdata.get("name") or "cluster")
            items = cdata.get("primitives") or cdata.get("glyphs") or cdata.get("members") or []
            for item in items:
                if isinstance(item, Mapping):
                    g = _extract_glyph_field(item)
                    primitives[g] = dict(item)
                    clusters.setdefault(cname, []).append(g)
                elif isinstance(item, str) and item not in clusters.get(cname, []):
                    clusters.setdefault(cname, []).append(item)

    if not primitives:
        raise ValueError("basis_table.json contains zero primitives")

    for g, meta in primitives.items():
        stratum = str(meta.get("stratum", ""))
        forbid = bool(meta.get("forbid_lean_anchors", False))
        anchors = meta.get("lean_anchors") or []
        if (forbid or stratum in ("S3", "U") or g in ("生", "愿", "独", "读", "义")) and anchors:
            raise ValueError(f"FW2/U violation (`独 ⊭`): primitive '{g}' has non-empty lean_anchors: {anchors!r}")

    tp_meta = payload.get("tri_partition")
    if isinstance(tp_meta, Mapping):
        expected_states = ("Preserved", "SafelyOmitted", "NeedsGuidance")
        got_states = tuple(tp_meta.get("states", ()))
        if got_states and got_states != expected_states:
            raise ValueError(f"tri_partition.states mismatch: expected {expected_states!r}, got {got_states!r}")

    raw_unmapped = payload.get("unmapped_yet", [])
    unmapped_set: set[str] = set()
    if isinstance(raw_unmapped, list):
        for item in raw_unmapped:
            if isinstance(item, str):
                unmapped_set.add(item)
            elif isinstance(item, Mapping):
                status_str = str(item.get("status", "")).lower()
                if any(bad in status_str for bad in ("dead", "死字")):
                    raise ValueError(f"Rule 2 violation: dead-character status in unmapped_yet: {item!r}")
                unmapped_set.add(_extract_glyph_field(item))
    elif isinstance(raw_unmapped, Mapping):
        for k, val in raw_unmapped.items():
            if isinstance(val, Mapping):
                status_str = str(val.get("status", "")).lower()
                if any(bad in status_str for bad in ("dead", "死字")):
                    raise ValueError(f"Rule 2 violation: dead-character status in unmapped_yet: {val!r}")
            unmapped_set.add(str(k))
    if "如" not in unmapped_set:
        raise ValueError("Rule 2 violation: `如` must remain explicitly in `unmapped_yet`")

    macros: dict[str, dict[str, Any]] = {}
    raw_macros = payload.get("macro_expansions") or payload.get("macros") or []
    if isinstance(raw_macros, list):
        for m in raw_macros:
            if isinstance(m, Mapping):
                name = str(m.get("word") or m.get("glyph") or m.get("surface") or m.get("name") or m.get("target") or "")
                if name:
                    macros[name] = dict(m)
    elif isinstance(raw_macros, Mapping):
        for k, m in raw_macros.items():
            if isinstance(m, Mapping):
                macros[str(k)] = dict(m)
            else:
                macros[str(k)] = {"expansion": m}

    for m_name, m_meta in macros.items():
        m_stratum = str(m_meta.get("stratum", ""))
        stratum_tokens = {tok.strip() for tok in m_stratum.replace(",", "|").split("|") if tok.strip()}
        m_forbid = bool(m_meta.get("forbid_lean_anchors", False))
        m_anchors = m_meta.get("lean_anchors") or []
        if (
            m_forbid
            or "S3" in stratum_tokens
            or "U" in stratum_tokens
            or m_name in ("生", "愿", "独", "读", "义", "生生[∅_dyn]")
        ) and m_anchors:
            raise ValueError(
                f"FW2/U violation (`独 ⊭`): macro '{m_name}' has non-empty lean_anchors: {m_anchors!r}"
            )

    subsumed: set[str] = set()
    for meta in primitives.values():
        for raw_sub in meta.get("subsumes", []) or []:
            if not isinstance(raw_sub, str):
                continue
            head = raw_sub.split("(", 1)[0].split("_", 1)[0].split("[", 1)[0].strip()
            if len(head) == 1 and _is_cjk(head) and head not in unmapped_set:
                subsumed.add(head)

    contractions = payload.get("contraction_mappings")
    contraction_dict = dict(contractions) if isinstance(contractions, Mapping) else {}
    legacy_contracted: set[str] = set()
    legacy_431 = contraction_dict.get("legacy_431_summary")
    if isinstance(legacy_431, Mapping):
        for entry in legacy_431.get("all_431_entries", []) or []:
            if not isinstance(entry, Mapping):
                continue
            g = entry.get("glyph")
            layer = str(entry.get("target_layer", ""))
            stratum = str(entry.get("stratum", ""))
            forbid = bool(entry.get("forbid_lean_anchors", False))
            anchors = entry.get("lean_anchors") or []
            if (forbid or stratum in ("S3", "U")) and anchors:
                raise ValueError(f"FW2/U violation in legacy_431_summary for '{g}': {anchors!r}")
            if isinstance(g, str) and len(g) == 1 and _is_cjk(g):
                if layer == "UnmappedYet":
                    unmapped_set.add(g)
                elif layer in ("Basis", "Macro", "OpenAnchor"):
                    legacy_contracted.add(g)

    return BasisTable(
        schema_version=str(payload.get("schema_version", "unknown")),
        primitives=primitives,
        clusters={k: tuple(v) for k, v in clusters.items()},
        unmapped_yet=frozenset(unmapped_set),
        macro_expansions=macros,
        subsumed_glyphs=frozenset(subsumed),
        legacy_contracted_glyphs=frozenset(legacy_contracted),
        contraction_mappings=contraction_dict,
        raw_payload=payload,
    )


@lru_cache(maxsize=1)
def load_default_basis_table() -> BasisTable:
    """Load and validate the canonical ``drafts/2026-12-08-wen-finite-basis/basis_table.json``."""
    return validate_and_load_basis_table(DEFAULT_BASIS_TABLE_PATH)


def parse_wen_expression(
    raw_text: str,
    *,
    expr_id: str = "parsed_expr",
    basis_table: BasisTable | None = None,
    explicit_condition: SituationCondition | None = None,
    idiom_list: tuple[str, ...] = DEFAULT_IDIOM_DRIFT_COMPOUNDS,
    extra_known_glyphs: frozenset[str] = frozenset(),
    extra_glyph_frames: Mapping[str, tuple[str, ...]] | None = None,
) -> ComposedExpression:
    """Parse classical/Wen surface text into a ``ComposedExpression``."""
    norm_text = normalize_classical_text(raw_text)
    known_glyphs = (
        (basis_table.all_known_glyphs() if basis_table is not None else BUILTIN_CORE_GLYPHS)
        | extra_known_glyphs
        | frozenset(BUILTIN_GLYPH_FRAMES.keys())
    )
    unmapped_vocab = (
        basis_table.unmapped_yet if basis_table is not None else DEFAULT_UNMAPPED_YET_GLYPHS
    )
    frames = dict(BUILTIN_GLYPH_FRAMES)
    if extra_glyph_frames:
        frames.update(extra_glyph_frames)

    sorted_idioms = sorted(idiom_list, key=len, reverse=True)
    idiom_hits: list[str] = []
    masked_chars = list(norm_text)
    for idiom in sorted_idioms:
        start = 0
        while True:
            idx = "".join(masked_chars).find(idiom, start)
            if idx == -1:
                break
            idiom_hits.append(idiom)
            for pos in range(idx, idx + len(idiom)):
                masked_chars[pos] = "\u0000"
            start = idx + len(idiom)

    unmapped_hits: list[str] = []
    fw2_hits: list[str] = []
    basis_glyphs: list[str] = []
    required_slots: list[str] = []

    for ch in masked_chars:
        if not _is_cjk(ch):
            continue
        if ch in unmapped_vocab:
            if ch not in unmapped_hits:
                unmapped_hits.append(ch)
            continue
        if ch in DEFAULT_FW2_NORMATIVE_GLYPHS and ch != "愿":
            if ch not in fw2_hits:
                fw2_hits.append(ch)
        if ch in known_glyphs:
            basis_glyphs.append(ch)
            for slot in frames.get(ch, ()):
                if slot not in required_slots:
                    required_slots.append(slot)
        else:
            if ch not in unmapped_hits:
                unmapped_hits.append(ch)

    cond = explicit_condition if explicit_condition is not None else SituationCondition.top(label=norm_text)
    clause = ClauseSpec(
        clause_id=f"{expr_id}_c0",
        raw_text=raw_text,
        condition=cond,
        basis_glyphs=tuple(basis_glyphs),
        required_slots=tuple(required_slots),
        unmapped_tokens=tuple(unmapped_hits),
        idiom_drift_tokens=tuple(dict.fromkeys(idiom_hits)),
        fw2_normative_tokens=tuple(fw2_hits),
    )
    return ComposedExpression(
        expr_id=expr_id,
        raw_text=raw_text,
        clauses=(clause,),
        composition_op="合",
        omitted_candidates=tuple(required_slots),
        explicit_condition=cond,
    )


# ---------------------------------------------------------------------------
# SemExpr AST structural underspecification & tri-partition compiler hooks
# ---------------------------------------------------------------------------

_FRAME_INSPECTABLE_KINDS: frozenset[OperatorKind] = frozenset({
    OperatorKind.DO_INTERVENE,
    OperatorKind.VERB_ACTION,
    OperatorKind.OBSERVE,
    OperatorKind.PRED,
    OperatorKind.QUOTIENT,
})


@dataclass(frozen=True, slots=True)
class NeedsGuidanceSlot:
    """Structured ``NeedsGuidance`` diagnostic emitted for an underspecified ``SemExpr`` node."""

    glyph: str
    slot_name: str
    kind: GuidanceKind = GuidanceKind.STRUCTURAL_UNDERSPECIFICATION
    locus_tag: str = "OPEN_LOCUS"
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        """Serialize this slot to a JSON-safe dictionary (zero floats)."""
        return {
            "glyph": self.glyph,
            "slot": self.slot_name,
            "kind": self.kind.value,
            "fate": PartitionBucket.NEEDS_GUIDANCE.value,
            "locus_tag": self.locus_tag,
            "reason": self.reason,
        }


_SLOT_ROLE_ALIASES: dict[str, frozenset[str]] = {
    "grasped_object": frozenset({"grasped_object", "target", "patient", "object", "obj"}),
    "motion_freedom": frozenset({"motion_freedom", "freedom", "constraint"}),
    "pushed_object": frozenset({"pushed_object", "target", "patient", "object", "obj"}),
    "push_direction": frozenset({"push_direction", "direction", "dir", "dst", "src"}),
    "observed_channel": frozenset({"observed_channel", "channel", "observed", "target", "object", "patient", "obj"}),
    "blinded_channel": frozenset({"blinded_channel", "channel", "target", "object", "patient", "obj"}),
    "reserve_stock": frozenset({"reserve_stock", "stock", "target", "object", "subject"}),
    "draw_rate": frozenset({"draw_rate", "rate", "amount", "target"}),
    "reserve_buffer": frozenset({"reserve_buffer", "buffer", "target", "object"}),
    "renewal_rate": frozenset({"renewal_rate", "rate", "amount", "target"}),
    "harvest_rate": frozenset({"harvest_rate", "rate", "amount", "target"}),
    "downstream_coupling": frozenset({"downstream_coupling", "coupling", "domain"}),
}


_DIRECTIONAL_LABELS: frozenset[str] = frozenset({"外", "内", "向外", "向内"})


def _has_lock_motion_op(md: Mapping[str, Any]) -> bool:
    if md.get("effect_kind") == "lock":
        return True
    graph_ops = md.get("graph_ops")
    if isinstance(graph_ops, (list, tuple, set, frozenset)):
        return any(
            isinstance(op, str) and ("restrict_transitions:free_move" in op or "lock" in op)
            for op in graph_ops
        )
    return False


def _has_directional_push_agent(node: SemExpr) -> bool:
    return any(
        rk == "agent" and isinstance(rv, SemExpr) and rv.label in _DIRECTIONAL_LABELS
        for rk, rv in node.roles
    )


def _is_frame_slot_satisfied(
    node: SemExpr,
    base_glyph: str,
    slot_name: str,
    md: Mapping[str, Any],
) -> bool:
    """Return True iff ``slot_name`` is explicitly witnessed on ``node``."""
    role_keys = {k for k, _ in node.roles}
    if slot_name in role_keys:
        return True
    md_val = md.get(slot_name)
    if md_val is not None and md_val != "":
        return True

    aliases = _SLOT_ROLE_ALIASES.get(slot_name, frozenset())
    if role_keys & aliases:
        return True
    for alias in aliases:
        alias_val = md.get(alias)
        if alias_val is not None and alias_val != "":
            return True

    if base_glyph == "抓" and slot_name == "motion_freedom":
        if _has_lock_motion_op(md) and bool(role_keys & _SLOT_ROLE_ALIASES["grasped_object"]):
            return True
    elif base_glyph == "推" and slot_name == "push_direction":
        if md.get("scope") in ("external", "self") or _has_directional_push_agent(node):
            return True
    elif base_glyph == "推" and slot_name == "pushed_object":
        if _has_directional_push_agent(node):
            return True

    return False


def inspect_sem_expr_underspecification(
    expr: SemExpr | None,
    *,
    glyph_frames: Mapping[str, tuple[str, ...]] | None = None,
) -> tuple[NeedsGuidanceSlot, ...]:
    """Inspect a hydrated ``SemExpr`` AST for known-glyph structural underspecification.

    Checks every required structural frame slot individually even when
    ``node.roles`` or ``node.args`` is non-empty (so e.g. ``抓`` carrying only
    an ``agent`` role still flags missing ``grasped_object`` and
    ``motion_freedom`` rather than passing falsely as ``INTACT``).
    """
    if expr is None:
        return ()
    frames = glyph_frames if glyph_frames is not None else BUILTIN_GLYPH_FRAMES
    slots: list[NeedsGuidanceSlot] = []
    seen_ids: set[int] = set()
    seen_pairs: set[tuple[str, str]] = set()

    def _walk(node: Any) -> None:
        if not isinstance(node, SemExpr):
            return
        nid = id(node)
        if nid in seen_ids:
            return
        seen_ids.add(nid)

        if node.kind in _FRAME_INSPECTABLE_KINDS:
            md = meta_dict(node)
            raw_label = str(md.get("verb") or node.label)
            base_glyph = raw_label.split(":", 1)[1] if raw_label.startswith("causative:") else raw_label
            req_slots = frames.get(base_glyph)
            if req_slots:
                for slot_name in req_slots:
                    if _is_frame_slot_satisfied(node, base_glyph, slot_name, md):
                        continue
                    pair = (base_glyph, slot_name)
                    if pair not in seen_pairs:
                        seen_pairs.add(pair)
                        slots.append(
                            NeedsGuidanceSlot(
                                glyph=base_glyph,
                                slot_name=slot_name,
                                kind=GuidanceKind.STRUCTURAL_UNDERSPECIFICATION,
                                locus_tag="OPEN_LOCUS",
                                reason=(
                                    f"Known glyph '{base_glyph}' omits required structural slot "
                                    f"'{slot_name}'; cannot certify INTACT"
                                ),
                            )
                        )

        for arg in node.args:
            _walk(arg)
        for _rk, rv in node.roles:
            _walk(rv)

    _walk(expr)
    return tuple(slots)


def _collect_unmapped_sem_labels(expr: SemExpr | None) -> tuple[str, ...]:
    """Collect ``UNMAPPED_YET`` glyph labels from a ``SemExpr`` tree."""
    if expr is None:
        return ()
    found: list[str] = []
    seen_ids: set[int] = set()

    def _walk(node: Any) -> None:
        if not isinstance(node, SemExpr):
            return
        nid = id(node)
        if nid in seen_ids:
            return
        seen_ids.add(nid)
        if node.kind is OperatorKind.UNMAPPED_YET:
            md = meta_dict(node)
            sym = str(md.get("glyph") or md.get("unmapped") or node.label or "unknown")
            if sym not in found:
                found.append(sym)
        for child in node.args:
            _walk(child)
        for _rk, rv in node.roles:
            _walk(rv)

    _walk(expr)
    return tuple(found)


def _normalize_invariance_witnesses(
    invariance_witnesses: Mapping[str, Any] | Iterable[str] | None,
) -> dict[str, Any]:
    """Normalize explicit invariance witnesses for ``analyze_sem_expr_tri_partition``."""
    if invariance_witnesses is None:
        return {}
    if isinstance(invariance_witnesses, (str, bytes)):
        raise TypeError("invariance_witnesses must be a Mapping or non-string Iterable of premise names")
    _reject_float(invariance_witnesses, "invariance_witnesses")
    if isinstance(invariance_witnesses, Mapping):
        witnessed: dict[str, Any] = {}
        for k, v in invariance_witnesses.items():
            if v is not None and v is not False and str(v).strip() != "":
                witnessed[str(k)] = v
        return witnessed
    return {str(item): True for item in invariance_witnesses if str(item).strip()}


def analyze_sem_expr_tri_partition(
    expr: SemExpr | None,
    *,
    situation_name: str = "",
    essential_premises: Sequence[str] = (),
    redundant_premises: Sequence[str] = (),
    missing_premises: Sequence[str] = (),
    invariance_witnesses: Mapping[str, Any] | Iterable[str] | None = None,
) -> dict[str, Any]:
    """Project a ``SemExpr`` evaluation/ablation onto the ``WFB1`` tri-partition.

    Returns a float-free dictionary with ``preserved``, ``safely_omitted``,
    ``needs_guidance``, ``fate``, and ``overall_certification``.
    Redundant premises enter ``SafelyOmitted`` only when backed by an explicit
    ``invariance_witnesses`` entry; un-witnessed redundant premises and
    ``needs_guidance:``-prefixed missing premises remain in ``NeedsGuidance``.
    """
    underspec = inspect_sem_expr_underspecification(expr)
    unmapped = _collect_unmapped_sem_labels(expr)
    witness_map = _normalize_invariance_witnesses(invariance_witnesses)

    preserved_list = [
        {
            "slot": str(p),
            "bucket": PartitionBucket.PRESERVED.value,
            "reason": "load-bearing premise under situational evaluation",
        }
        for p in essential_premises
    ]
    safely_omitted_list: list[dict[str, Any]] = []
    guidance_list: list[dict[str, Any]] = [slot.to_dict() for slot in underspec]
    seen_guidance: set[str] = {f"{item['glyph']}.{item['slot']}" for item in guidance_list}

    for r in redundant_premises:
        r_s = str(r)
        if r_s in witness_map:
            safely_omitted_list.append({
                "slot": r_s,
                "bucket": PartitionBucket.SAFELY_OMITTED.value,
                "scope_situation": situation_name or "current_situation",
                "invariance_witness": witness_map[r_s],
                "reason": "redundant with explicit invariance witness (subject to ScopeGuard invalidation on shift)",
            })
        elif r_s not in seen_guidance:
            seen_guidance.add(r_s)
            guidance_list.append({
                "glyph": "",
                "slot": r_s,
                "kind": GuidanceKind.STRUCTURAL_UNDERSPECIFICATION.value,
                "fate": PartitionBucket.NEEDS_GUIDANCE.value,
                "locus_tag": "OPEN_LOCUS",
                "reason": "redundant premise lacks invariance witness; cannot route to SafelyOmitted",
            })

    for tok in unmapped:
        key = f"unmapped_yet:{tok}"
        if key not in seen_guidance:
            seen_guidance.add(key)
            guidance_list.append({
                "glyph": tok,
                "slot": key,
                "kind": GuidanceKind.UNMAPPED_YET_OPEN_LOCUS.value,
                "fate": PartitionBucket.NEEDS_GUIDANCE.value,
                "locus_tag": "OPEN_LOCUS",
                "reason": "Rule 2 unmapped_yet symbol preserved atomically as OPEN_LOCUS",
            })
    for mp in missing_premises:
        mp_s = str(mp)
        normalized_mp = mp_s.removeprefix("needs_guidance:")
        if mp_s not in seen_guidance and normalized_mp not in seen_guidance:
            seen_guidance.add(mp_s)
            seen_guidance.add(normalized_mp)
            glyph_part = ""
            if mp_s.startswith("needs_guidance:") and "." in normalized_mp:
                glyph_part = normalized_mp.split(".", 1)[0]
            guidance_list.append({
                "glyph": glyph_part,
                "slot": mp_s,
                "kind": GuidanceKind.STRUCTURAL_UNDERSPECIFICATION.value,
                "fate": PartitionBucket.NEEDS_GUIDANCE.value,
                "locus_tag": "OPEN_LOCUS",
                "reason": "missing situational premise or observable",
            })

    if unmapped:
        fate = ExpressionFate.OPEN_LOCUS.value
    elif guidance_list:
        fate = ExpressionFate.NEEDS_GUIDANCE.value
    else:
        fate = ExpressionFate.INTACT.value

    return {
        "fate": fate,
        "preserved": preserved_list,
        "safely_omitted": safely_omitted_list,
        "needs_guidance": guidance_list,
        "overall_certification": OVERALL_CERTIFICATION,
    }


__all__ = [
    "BUILTIN_CORE_GLYPHS",
    "BUILTIN_GLYPH_FRAMES",
    "BasisTable",
    "ClauseSpec",
    "ComposedExpression",
    "DEFAULT_BASIS_TABLE_PATH",
    "DEFAULT_FW2_NORMATIVE_GLYPHS",
    "DEFAULT_IDIOM_DRIFT_COMPOUNDS",
    "DEFAULT_UNMAPPED_YET_GLYPHS",
    "ExpressionFate",
    "FiberAnalysis",
    "FiberStatus",
    "FieldConstraint",
    "GuidanceInput",
    "GuidanceKind",
    "GuidanceResolutionReport",
    "NeedsGuidanceSlot",
    "OmissionRecord",
    "PartitionBucket",
    "PartitionItem",
    "ScopeGuard",
    "SituationCondition",
    "SituationModel",
    "SituationWorld",
    "TRAD_TO_SIMP_MAP",
    "TriPartitionResult",
    "analyze_sem_expr_tri_partition",
    "analyze_tri_partition",
    "inspect_sem_expr_underspecification",
    "load_default_basis_table",
    "normalize_classical_text",
    "parse_wen_expression",
    "resolve_guidance",
    "validate_and_load_basis_table",
]
