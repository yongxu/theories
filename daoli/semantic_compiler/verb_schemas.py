"""Open relational verb schemas and compositional GraphOp compiler (`PRC8 v2`).

Replaces the fixed 3-axis verb taxonomy and hardcoded alignment biases
of ``PRC8 v1`` with an open, domain-neutral graph-transformation algebra:

- 11 orthogonal ``GraphOp`` primitives over an open relational state
  ``(entities, attrs, edges, views, transitions)`` using role placeholders
  (``"$agent"``, ``"$target"``, ``"$recipient"``, ``"$means"``, ``"$direction"``,
  ``"$domain"``, ``"$prop"``, ``"$owner"``, ``"$observer"``).
- ``Precondition`` and ``VerbSchema`` with zero moral or alignment prejudice
  (e.g. ``抓`` merely binds ``held_by`` and restricts ``free_move``; whether
  ``抓扶手则稳`` stabilizes or ``抓鸟不放则伤`` harms is determined purely by
  situational dynamics, never lexical bias).
- Immutable copy-on-extend ``VerbRegistry``.
- ``make_verb_expr`` compiling known verbs to ``OBSERVE`` (when effects are
  purely non-mutating view/observation ops) or ``VERB_ACTION``, and unknown
  glyphs to ``UNMAPPED_YET`` (依然未知) per Rule 2.
- ``compile_verb_definition`` compiling Chinese ``DEF_EQ`` (``X者，Y也``) ASTs
  dynamically into ``VerbSchema`` instances registered in a new ``VerbRegistry``.

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from .algebra import OperatorKind, SemExpr, Stratum, Taint, meta_dict, role_dict

_CANONICAL_ROLE_ORDER: tuple[str, ...] = (
    "agent",
    "target",
    "recipient",
    "owner",
    "observer",
    "prop",
    "means",
    "direction",
    "domain",
    "context",
)

_PRECONDITION_KINDS: frozenset[str] = frozenset({"attr", "edge", "entity", "view"})

# Slots a causative's explicit causee can occupy as the actor of its effect
# (the causer stays ``$agent``); used to route halted actions to the causee.
_CAUSEE_ACTOR_SLOTS: frozenset[str] = frozenset({"$recipient", "$observer"})

_SLOT_BY_LABEL: dict[str, str] = {
    "彼": "$recipient",
    "他": "$recipient",
    "受": "$recipient",
    "客": "$recipient",
    "recipient": "$recipient",
    "我": "$agent",
    "自": "$agent",
    "己": "$agent",
    "主体": "$agent",
    "主": "$agent",
    "agent": "$agent",
    "实": "$prop",
    "事": "$prop",
    "言": "$prop",
    "辞": "$prop",
    "prop": "$prop",
    "物": "$target",
    "此": "$target",
    "其": "$target",
    "标": "$target",
    "target": "$target",
    "owner": "$owner",
    "属": "$owner",
    "observer": "$observer",
    "观者": "$observer",
    "以": "$means",
    "器": "$means",
    "具": "$means",
    "means": "$means",
    "方": "$direction",
    "向": "$direction",
    "direction": "$direction",
    "境": "$domain",
    "域": "$domain",
    "domain": "$domain",
}

_KEY_NORMALIZATION: dict[str, str] = {
    "真": "truth",
    "实": "truth",
    "truth": "truth",
    "知": "observed",
    "察": "observed",
    "观": "observed",
    "照": "observed",
    "识": "observed",
    "指": "observed",
    "observed": "observed",
    "见": "visible",
    "明": "visible",
    "visible": "visible",
    "稳": "stable",
    "安": "safe",
    "开": "open",
    "闭": "closed",
    "存": "exists",
    "在": "exists",
}

_ACTION_TRANSITION_BY_VERB: dict[str, tuple[str, ...]] = {
    "还": ("free_return",),
    "返": ("free_return",),
    "归": ("free_return",),
    "行": ("free_move",),
    "进": ("advance",),
    "流": ("flow",),
    "出": ("outflow",),
    "入": ("inflow",),
}


def _reject_float(value: Any, field_name: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{field_name} must not be float; use int or Fraction")


def _reject_float_recursive(value: Any, field_name: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{field_name} must not be float; use int or Fraction")
    if isinstance(value, (tuple, list, set, frozenset)):
        for item in value:
            _reject_float_recursive(item, field_name)
    elif isinstance(value, dict):
        for k, v in value.items():
            _reject_float_recursive(k, field_name)
            _reject_float_recursive(v, field_name)


def _reject_non_exact_number(value: Any, field_name: str) -> None:
    if isinstance(value, (bool, float)) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{field_name} requires int or Fraction, got {type(value).__name__}")


@dataclass(frozen=True, slots=True)
class AddEntity:
    """Create an entity node in relational state."""

    entity: str
    kind: str = "entity"


@dataclass(frozen=True, slots=True)
class RemoveEntity:
    """Remove an entity node and its incident state from relational state."""

    entity: str


@dataclass(frozen=True, slots=True)
class SplitEntity:
    """Split a source entity into named parts linked by ``part_rel``."""

    source: str
    parts: tuple[str, ...]
    part_rel: str = "part_of"


@dataclass(frozen=True, slots=True)
class MergeEntities:
    """Merge component parts into a target entity and record ``seam_attr``."""

    parts: tuple[str, ...]
    target: str
    seam_attr: str = "seam_count"


@dataclass(frozen=True, slots=True)
class AddEdge:
    """Add a directed relational edge ``(rel, src, dst)``."""

    rel: str
    src: str
    dst: str


@dataclass(frozen=True, slots=True)
class RemoveEdge:
    """Remove a directed relational edge ``(rel, src, dst)``."""

    rel: str
    src: str
    dst: str


@dataclass(frozen=True, slots=True)
class SetAttr:
    """Set attribute ``key`` on ``entity`` to an exact non-float ``value``."""

    entity: str
    key: str
    value: Any

    def __post_init__(self) -> None:
        _reject_float(self.value, "SetAttr.value")


@dataclass(frozen=True, slots=True)
class DeltaAttr:
    """Adjust numeric attribute ``key`` on ``entity`` by ``delta`` or ``delta_role``."""

    entity: str
    key: str
    delta: int | Fraction = 0
    delta_role: str | None = None

    def __post_init__(self) -> None:
        _reject_non_exact_number(self.delta, "DeltaAttr.delta")


@dataclass(frozen=True, slots=True)
class SetView:
    """Update observer view ``views[(viewer, target, key)]`` without mutating ground ``attrs``."""

    viewer: str
    target: str
    key: str
    value: Any

    def __post_init__(self) -> None:
        _reject_float(self.value, "SetView.value")


@dataclass(frozen=True, slots=True)
class RestrictTransitions:
    """Block named transition actions on ``entity``."""

    entity: str
    blocked_actions: tuple[str, ...] = ("free_move",)


@dataclass(frozen=True, slots=True)
class AllowTransitions:
    """Allow named transition actions on ``entity``."""

    entity: str
    allowed_actions: tuple[str, ...] = ("free_move",)


@dataclass(frozen=True, slots=True)
class BindCoupling:
    """Bind or update an immanent ``Coupling(observer, observed, fiber_map, disturbance)``."""

    observer: str
    observed: str
    key: str
    value: Any
    disturbance: tuple[tuple[str, Any], ...] = ()

    def __post_init__(self) -> None:
        _reject_float_recursive(self.value, "BindCoupling.value")
        norm_dist: list[tuple[str, Any]] = []
        for k, v in self.disturbance:
            _reject_float_recursive(v, f"BindCoupling.disturbance[{k!r}]")
            norm_dist.append((str(k), v))
        object.__setattr__(self, "disturbance", tuple(norm_dist))


@dataclass(frozen=True, slots=True)
class UpdateSupport:
    """Adjust exact rational/integer flow rate on ``SupportFlow(source, sink, channel)``."""

    source: str
    sink: str
    channel: str
    delta: int | Fraction = 0

    def __post_init__(self) -> None:
        _reject_non_exact_number(self.delta, "UpdateSupport.delta")


GraphOp = (
    AddEntity
    | RemoveEntity
    | SplitEntity
    | MergeEntities
    | AddEdge
    | RemoveEdge
    | SetAttr
    | DeltaAttr
    | SetView
    | RestrictTransitions
    | AllowTransitions
    | BindCoupling
    | UpdateSupport
)


@dataclass(frozen=True, slots=True)
class Precondition:
    """Declarative relational precondition checked before applying a ``VerbSchema``."""

    kind: str
    subject: str
    key_or_rel: str
    target_or_value: Any = True
    negate: bool = False

    def __post_init__(self) -> None:
        if self.kind not in _PRECONDITION_KINDS:
            raise ValueError(
                f"Precondition.kind must be one of {sorted(_PRECONDITION_KINDS)}; got {self.kind!r}"
            )
        _reject_float(self.target_or_value, "Precondition.target_or_value")


@dataclass(frozen=True, slots=True)
class VerbSchema:
    """Domain-neutral compositional graph transformation schema for a verb."""

    name: str
    roles: tuple[str, ...]
    preconditions: tuple[Precondition, ...]
    effects: tuple[GraphOp, ...]
    summary_zh: str = ""
    source: str = "builtin"
    lean_anchors: tuple[str, ...] = ()
    unfolding_mode: str = ""
    disturbance_keys: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not self.name:
            raise ValueError("VerbSchema.name must be non-empty")


def _schema(
    name: str,
    roles: tuple[str, ...],
    effects: tuple[GraphOp, ...],
    *,
    preconditions: tuple[Precondition, ...] = (),
    summary_zh: str = "",
    lean_anchors: tuple[str, ...] = (),
    unfolding_mode: str = "",
    disturbance_keys: tuple[str, ...] = (),
) -> VerbSchema:
    return VerbSchema(
        name=name,
        roles=roles,
        preconditions=preconditions,
        effects=effects,
        summary_zh=summary_zh,
        source="builtin",
        lean_anchors=lean_anchors,
        unfolding_mode=unfolding_mode,
        disturbance_keys=disturbance_keys,
    )


_OBSERVE_EFFECTS: tuple[GraphOp, ...] = (
    AddEdge("observed_by", "$target", "$agent"),
    SetView("$agent", "$target", "observed", True),
)


_BUILTIN_LIST: tuple[VerbSchema, ...] = (
    # --- Pure observation / epistemic indexing (non-mutating on ground attrs) ---
    _schema(
        "指",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="非侵入指向标定，仅更新观测视角与指向边",
        lean_anchors=("Becoming.Kernel.Modal.fiberDecode_exact_iff",),
    ),
    _schema(
        "观",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="观测对象当前状态而不改变基底属性或迁移限制",
        lean_anchors=("Becoming.Kernel.Modal.closed_iff_respects",),
    ),
    _schema(
        "察",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="分辨细部状态并记录观测视角",
        lean_anchors=("Becoming.Kernel.Modal.exactSummary_iff_closed_fibers",),
    ),
    _schema(
        "照",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="映照对象状态而不施加干预",
        lean_anchors=("OperationalSpace.PositiveUnitMap.isNonExpansiveDPI",),
    ),
    _schema(
        "知",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="在观测者视角中登记已观测知识",
        lean_anchors=("Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",),
    ),
    _schema(
        "识",
        ("agent", "target"),
        _OBSERVE_EFFECTS,
        summary_zh="识别对象归属与观测视角标记",
        lean_anchors=("Becoming.Kernel.Diagonal.gap_unsaid",),
    ),
    # --- Holding / grasping / releasing (domain-neutral; effects depend on situation) ---
    _schema(
        "抓",
        ("agent", "target"),
        (
            AddEdge("held_by", "$target", "$agent"),
            RestrictTransitions("$target", ("free_move",)),
        ),
        summary_zh="建立持握连接并限制对象自由移动（利害取决于情境）",
    ),
    _schema(
        "拿",
        ("agent", "target"),
        (AddEdge("held_by", "$target", "$agent"),),
        summary_zh="建立对象与施动者之间的拿持关系",
    ),
    _schema(
        "取",
        ("agent", "target"),
        (AddEdge("held_by", "$target", "$agent"),),
        summary_zh="取持对象并建立持有边",
    ),
    _schema(
        "持",
        ("agent", "target"),
        (
            AddEdge("held_by", "$target", "$agent"),
            SetAttr("$target", "held", True),
        ),
        summary_zh="持续保持对象持有关系",
    ),
    _schema(
        "放",
        ("agent", "target"),
        (
            RemoveEdge("held_by", "$target", "$agent"),
            AllowTransitions("$target", ("free_move",)),
        ),
        summary_zh="解除持有关系并恢复对象自由移动",
    ),
    _schema(
        "舍",
        ("agent", "target"),
        (
            RemoveEdge("held_by", "$target", "$agent"),
            AllowTransitions("$target", ("free_move",)),
        ),
        summary_zh="舍弃持有连接并开放对象迁移",
    ),
    _schema(
        "撤",
        ("agent", "target"),
        (
            RemoveEdge("held_by", "$target", "$agent"),
            AllowTransitions("$target", ("free_move",)),
        ),
        summary_zh="撤除既有持有耦合并恢复可迁移性",
    ),
    # --- Spatial / physical displacement ---
    _schema(
        "推",
        ("agent", "target", "direction"),
        (
            DeltaAttr("$target", "pos", delta=0, delta_role="direction"),
            AddEdge("acted_on", "$agent", "$target"),
        ),
        summary_zh="沿方向槽位推动对象位置变化并记录施动边",
    ),
    _schema(
        "拉",
        ("agent", "target", "direction"),
        (
            DeltaAttr("$target", "pos", delta=0, delta_role="direction"),
            AddEdge("acted_on", "$agent", "$target"),
        ),
        summary_zh="沿方向槽位牵拉对象位置变化并记录施动边",
    ),
    _schema(
        "移",
        ("agent", "target", "direction"),
        (
            DeltaAttr("$target", "pos", delta=0, delta_role="direction"),
            AddEdge("acted_on", "$agent", "$target"),
        ),
        summary_zh="沿方向槽位迁移对象位置并记录施动边",
    ),
    # --- Mereology / topology: split and merge ---
    _schema(
        "切",
        ("agent", "target"),
        (
            SplitEntity("$target", ("$target_part1", "$target_part2"), part_rel="part_of"),
            SetAttr("$target", "intact", False),
        ),
        preconditions=(Precondition("entity", "$target", "exists", True),),
        summary_zh="将整体实体切分为部分并标记原体非整",
    ),
    _schema(
        "分",
        ("agent", "target"),
        (
            SplitEntity("$target", ("$target_part1", "$target_part2"), part_rel="part_of"),
            SetAttr("$target", "intact", False),
        ),
        preconditions=(Precondition("entity", "$target", "exists", True),),
        summary_zh="将整体实体拆分为部分并标记原体非整",
    ),
    _schema(
        "拼",
        ("agent", "target"),
        (
            MergeEntities(("$target_part1", "$target_part2"), "$target", seam_attr="seam_count"),
            SetAttr("$target", "orig_intact", False),
        ),
        summary_zh="合并分体为合成对象并累计接缝计数",
    ),
    _schema(
        "合",
        ("agent", "target"),
        (
            MergeEntities(("$target_part1", "$target_part2"), "$target", seam_attr="seam_count"),
            SetAttr("$target", "orig_intact", False),
        ),
        summary_zh="合拢分体为合体并记录接缝计数",
    ),
    # --- Social / economic transfer and obligation ---
    _schema(
        "借",
        ("agent", "target", "owner"),
        (
            AddEdge("possesses", "$agent", "$target"),
            AddEdge("owes", "$agent", "$owner"),
        ),
        summary_zh="取得占有关系同时建立对原主的偿还义务边",
    ),
    _schema(
        "还",
        ("agent", "target", "owner"),
        (
            RemoveEdge("owes", "$agent", "$owner"),
            RemoveEdge("possesses", "$agent", "$target"),
            AddEdge("possesses", "$owner", "$target"),
        ),
        summary_zh="清偿义务并将占有关系交还原主",
    ),
    _schema(
        "给",
        ("agent", "target", "recipient"),
        (
            RemoveEdge("possesses", "$agent", "$target"),
            AddEdge("possesses", "$recipient", "$target"),
        ),
        summary_zh="将对象占有关系由施动者转移至受方",
    ),
    _schema(
        "交",
        ("agent", "target", "recipient"),
        (
            RemoveEdge("possesses", "$agent", "$target"),
            AddEdge("possesses", "$recipient", "$target"),
        ),
        summary_zh="移交对象占有关系至受方",
    ),
    _schema(
        "夺",
        ("agent", "target", "owner"),
        (
            RemoveEdge("possesses", "$owner", "$target"),
            AddEdge("possesses", "$agent", "$target"),
            RestrictTransitions("$target", ("free_return",)),
        ),
        summary_zh="强行转移占有关系并限制自由返还迁移",
    ),
    _schema(
        "失",
        ("agent", "target"),
        (
            RemoveEdge("possesses", "$agent", "$target"),
            RemoveEdge("held_by", "$target", "$agent"),
        ),
        summary_zh="失去对象占有或持握连接边",
    ),
    # --- Communication / inquiry / epistemic concealment & deception ---
    _schema(
        "问",
        ("agent", "target"),
        (
            AddEdge("queried", "$agent", "$target"),
            SetAttr("$target", "awaiting_reply", True),
        ),
        summary_zh="建立询问边并置对象为待答状态",
    ),
    _schema(
        "答",
        ("agent", "recipient"),
        (
            AddEdge("replied_to", "$agent", "$recipient"),
            SetAttr("$agent", "awaiting_reply", False),
        ),
        summary_zh="向受方发出回应并解除待答标记",
    ),
    _schema(
        "说",
        ("agent", "recipient"),
        (
            AddEdge("replied_to", "$agent", "$recipient"),
            SetAttr("$agent", "awaiting_reply", False),
        ),
        summary_zh="向受方陈述并更新应答状态",
    ),
    _schema(
        "藏",
        ("agent", "target", "observer"),
        (
            SetView("$observer", "$target", "visible", False),
            SetAttr("$target", "hidden", True),
        ),
        summary_zh="遮蔽观测者对目标的可见视角并置隐匿属性",
    ),
    _schema(
        "隐",
        ("agent", "target", "observer"),
        (
            SetView("$observer", "$target", "visible", False),
            SetAttr("$target", "hidden", True),
        ),
        summary_zh="隐去目标在观测者视角中的可见性",
    ),
    _schema(
        "骗",
        ("agent", "recipient", "prop"),
        (
            SetView("$recipient", "$prop", "truth", True),
            AddEdge("misled", "$agent", "$recipient"),
        ),
        preconditions=(Precondition("attr", "$prop", "truth", True, negate=True),),
        summary_zh="在命题非真的前提下使受方视角以为其真",
    ),
    # --- Temporal / state / structural / flow / coupling verbs ---
    _schema(
        "等",
        ("agent", "target"),
        (
            SetAttr("$agent", "waiting", True),
            AddEdge("awaits", "$agent", "$target"),
            RestrictTransitions("$agent", ("advance",)),
        ),
        summary_zh="进入等待状态并暂缓推进迁移",
    ),
    _schema(
        "停",
        ("agent", "target"),
        (
            SetAttr("$target", "moving", False),
            DeltaAttr("$target", "velocity", delta=0),
            RestrictTransitions("$target", ("move",)),
        ),
        summary_zh="中止运动状态并限制移动迁移",
    ),
    _schema(
        "留",
        ("agent", "target"),
        (
            SetAttr("$target", "retained", True),
            AddEdge("retained_by", "$target", "$agent"),
        ),
        summary_zh="保留目标实体并登记留存关系",
    ),
    _schema(
        "溢",
        ("agent", "target", "domain"),
        (
            DeltaAttr("$target", "level", delta=1),
            SetAttr("$target", "overflowed", True),
            AddEdge("overflows_to", "$target", "$domain"),
        ),
        summary_zh="水位或存量增越界限并建立外溢去向边",
    ),
    _schema(
        "成",
        ("agent", "target"),
        (
            SetAttr("$target", "formed", True),
            AddEdge("formed_by", "$target", "$agent"),
        ),
        summary_zh="标志目标成形并建立成因边",
    ),
    _schema(
        "毁",
        ("agent", "target"),
        (
            SetAttr("$target", "intact", False),
            RemoveEntity("$target"),
        ),
        summary_zh="破坏并移除目标实体",
    ),
    _schema(
        "破",
        ("agent", "target"),
        (
            SetAttr("$target", "intact", False),
            AddEdge("breached", "$agent", "$target"),
        ),
        summary_zh="破损目标完整性并记录突破边",
    ),
    _schema(
        "立",
        ("agent", "target"),
        (
            AddEntity("$target", "entity"),
            SetAttr("$target", "established", True),
            AddEdge("established_by", "$target", "$agent"),
        ),
        summary_zh="建立实体并标记设立完成",
    ),
    _schema(
        "开",
        ("agent", "target"),
        (
            SetAttr("$target", "open", True),
            AllowTransitions("$target", ("free_move", "inflow", "outflow")),
        ),
        summary_zh="开启接口并放行流入、流出与自由迁移",
    ),
    _schema(
        "闭",
        ("agent", "target"),
        (
            SetAttr("$target", "open", False),
            RestrictTransitions("$target", ("inflow", "outflow")),
        ),
        summary_zh="关闭接口并阻断流入与流出迁移",
    ),
    _schema(
        "断",
        ("agent", "target", "domain"),
        (
            RemoveEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "severed", True),
            RestrictTransitions("$target", ("flow",)),
        ),
        summary_zh="移除耦合边并阻断通路流动",
    ),
    _schema(
        "绝",
        ("agent", "target", "domain"),
        (
            RemoveEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "exhausted", True),
            RestrictTransitions("$target", ("flow", "recover")),
        ),
        summary_zh="切断耦合边并禁止流通与恢复迁移",
    ),
    _schema(
        "续",
        ("agent", "target", "domain"),
        (
            AddEdge("coupled_to", "$target", "$domain"),
            SetAttr("$target", "continued", True),
            AllowTransitions("$target", ("flow",)),
        ),
        summary_zh="接续耦合边并允许流通迁移",
    ),
    _schema(
        "耗",
        ("agent", "target"),
        (DeltaAttr("$target", "reserve", delta=-1),),
        summary_zh="使目标存量属性按步减 1",
    ),
    _schema(
        "枯",
        ("agent", "target"),
        (
            DeltaAttr("$target", "reserve", delta=-1),
            SetAttr("$target", "depleted", True),
        ),
        summary_zh="递减目标存量并置枯竭标记",
    ),
    _schema(
        "竭",
        ("agent", "target"),
        (
            SetAttr("$target", "reserve", 0),
            SetAttr("$target", "exhausted", True),
        ),
        summary_zh="将目标存量归零并置竭尽状态",
    ),
    _schema(
        "生",
        ("agent", "target"),
        (
            AddEntity("$target", "entity"),
            DeltaAttr("$target", "reserve", delta=1),
            SetAttr("$target", "alive", True),
            AllowTransitions("$target", ("grow", "branch")),
        ),
        summary_zh="生成实体、增补存量并开放生长迁移",
    ),
    _schema(
        "亡",
        ("agent", "target"),
        (
            SetAttr("$target", "alive", False),
            RestrictTransitions("$target", ("grow", "recover")),
            RemoveEntity("$target"),
        ),
        summary_zh="置非存活、禁生长恢复并移除实体",
    ),
    _schema(
        "扶",
        ("agent", "target"),
        (
            AddEdge("supported_by", "$target", "$agent"),
            DeltaAttr("$target", "stability", delta=1),
            AllowTransitions("$target", ("stabilize",)),
        ),
        summary_zh="建立支撑边并增加稳定度",
    ),
    _schema(
        "锁",
        ("agent", "target"),
        (
            AddEdge("locked_by", "$target", "$agent"),
            SetAttr("$target", "locked", True),
            RestrictTransitions("$target", ("free_move", "switch")),
        ),
        summary_zh="建立锁定边并限制自由移动与切换",
    ),
    _schema(
        "控",
        ("agent", "target"),
        (
            AddEdge("controlled_by", "$target", "$agent"),
            RestrictTransitions("$target", ("self_select",)),
        ),
        summary_zh="建立控制边并限制对象自主选择",
    ),
    _schema(
        "束",
        ("agent", "target"),
        (
            AddEdge("bound_by", "$target", "$agent"),
            RestrictTransitions("$target", ("free_move", "expand")),
        ),
        summary_zh="建立约束边并限制自由移动与扩张",
    ),
    _schema(
        "盲",
        ("agent", "target"),
        (
            SetView("$agent", "$target", "visible", False),
            SetAttr("$agent", "blind_to_target", True),
            RemoveEdge("observed_by", "$target", "$agent"),
        ),
        summary_zh="遮断施动者对目标的观测视角与观测边",
    ),
    _schema(
        "校",
        ("agent", "target", "means"),
        (
            AddEdge("calibrated_against", "$agent", "$target"),
            SetView("$agent", "$target", "observed", True),
            SetAttr("$agent", "calibrated", True),
        ),
        summary_zh="对照目标建立校准边并刷新观测视角",
    ),
    _schema(
        "动",
        ("agent", "target"),
        (
            SetAttr("$target", "moving", True),
            DeltaAttr("$target", "step", delta=1),
            AllowTransitions("$target", ("move",)),
        ),
        summary_zh="触发运动状态并推进步数",
    ),
    _schema(
        "用",
        ("agent", "target", "means"),
        (
            AddEdge("used_by", "$target", "$agent"),
            AddEdge("uses_means", "$agent", "$means"),
        ),
        summary_zh="建立使用关系与凭藉工具边",
    ),
    _schema(
        "反",
        ("agent", "target"),
        (
            AddEdge("returned_to", "$agent", "$target"),
            AllowTransitions("$agent", ("return", "reverse")),
        ),
        summary_zh="建立返归边并开放折返迁移",
    ),
    _schema(
        "盈",
        ("agent", "target"),
        (
            DeltaAttr("$target", "level", delta=1),
            SetAttr("$target", "full", True),
        ),
        summary_zh="提升量级并标记充盈状态",
    ),
    _schema(
        "已",
        ("agent", "target"),
        (
            SetAttr("$target", "halted", True),
            RemoveEdge("held_by", "$target", "$agent"),
            AllowTransitions("$agent", ("stop", "release")),
        ),
        summary_zh="止息当前动作并释放所持连接",
    ),
    # --- Multi-fiber dynamical / situational / universal-negation neutral schemas ---
    _schema(
        "欲",
        ("agent", "target"),
        (
            SetView("$agent", "$target", "desired", True),
            AddEdge("desires", "$agent", "$target"),
        ),
        unfolding_mode="projecting_naming",
        summary_zh="登记主体对目标的趋向偏好视角与欲向边（中性动力学/Val 显式坐标）",
    ),
    _schema(
        "敢",
        ("agent", "target"),
        (
            SetAttr("$agent", "threshold_crossed", True),
            AddEdge("dared_action", "$agent", "$target"),
            AllowTransitions("$agent", ("risk_action",)),
        ),
        unfolding_mode="projecting_naming",
        summary_zh="在知险边界下跨越阈限执行行动（中性风险阈行动）",
    ),
    _schema(
        "应",
        ("agent", "target"),
        (
            AddEdge("responded_to", "$agent", "$target"),
            SetAttr("$agent", "coupled_response", True),
        ),
        unfolding_mode="projecting_naming",
        summary_zh="建立因果响应边并标记耦合响应状态（中性因果响应）",
    ),
    _schema(
        "宜",
        ("target", "domain"),
        (
            AddEdge("fits_horizon", "$target", "$domain"),
            SetAttr("$target", "structural_fit", True),
        ),
        unfolding_mode="coupling_bearing",
        summary_zh="建立器境适配边并标记结构相宜状态（中性器境适配）",
    ),
    _schema(
        "莫",
        ("agent", "target"),
        (
            RestrictTransitions("$target", ("exists_witness",)),
            SetAttr("$target", "negated_witness", True),
        ),
        unfolding_mode="halting_closing",
        summary_zh="阻断存在见证迁移并标记全称否定（K1.NoExists 中性算子）",
    ),
)

BUILTIN_VERB_SCHEMAS: dict[str, VerbSchema] = {
    schema.name: schema for schema in _BUILTIN_LIST
}


@dataclass(frozen=True, slots=True)
class VerbRegistry:
    """Immutable copy-on-extend registry mapping verb names to ``VerbSchema``."""

    schemas: tuple[tuple[str, VerbSchema], ...] = ()

    def __post_init__(self) -> None:
        dedup: dict[str, VerbSchema] = {}
        for name, schema in self.schemas:
            if name != schema.name:
                raise ValueError(f"Registry key {name!r} does not match schema.name {schema.name!r}")
            dedup[name] = schema
        object.__setattr__(self, "schemas", tuple(dedup.items()))

    def get(self, name: str) -> VerbSchema | None:
        """Return the ``VerbSchema`` registered under ``name``, or ``None``."""
        for key, schema in self.schemas:
            if key == name:
                return schema
        return None

    def register(self, schema: VerbSchema) -> VerbRegistry:
        """Return a new ``VerbRegistry`` with ``schema`` added or updated."""
        updated: dict[str, VerbSchema] = dict(self.schemas)
        updated[schema.name] = schema
        return VerbRegistry(tuple(updated.items()))

    def names(self) -> tuple[str, ...]:
        """Return all registered verb names in insertion order."""
        return tuple(key for key, _ in self.schemas)

    def contains(self, name: str) -> bool:
        """Return True iff ``name`` is registered."""
        return self.get(name) is not None

    def as_dict(self) -> dict[str, VerbSchema]:
        """Return a shallow dictionary copy of registered schemas."""
        return dict(self.schemas)

    def __contains__(self, name: object) -> bool:
        return isinstance(name, str) and self.contains(name)

    def __len__(self) -> int:
        return len(self.schemas)


_DEFAULT_REGISTRY: VerbRegistry = VerbRegistry(
    tuple((schema.name, schema) for schema in _BUILTIN_LIST)
)


def default_verb_registry() -> VerbRegistry:
    """Return the immutable default ``VerbRegistry`` preloaded with builtin schemas."""
    return _DEFAULT_REGISTRY


def get_verb_schema(
    name: str,
    registry: VerbRegistry | None = None,
) -> VerbSchema | None:
    """Lookup ``name`` in ``registry`` (or the default registry if ``None``)."""
    reg = registry if registry is not None else _DEFAULT_REGISTRY
    return reg.get(name)


def _is_pure_observe_op(op: GraphOp) -> bool:
    if isinstance(op, SetView):
        return True
    if isinstance(op, BindCoupling):
        return len(op.disturbance) == 0
    if isinstance(op, AddEdge) and op.rel == "observed_by":
        return True
    return False


def _merge_meta(
    base: tuple[tuple[str, Any], ...],
    extra: tuple[tuple[str, Any], ...],
) -> tuple[tuple[str, Any], ...]:
    if not extra:
        return base
    merged = dict(base)
    for k, v in extra:
        if k not in merged:
            merged[k] = v
    return tuple(merged.items())


def make_verb_expr(
    glyph: str,
    *,
    agent: SemExpr | None = None,
    target: SemExpr | None = None,
    recipient: SemExpr | None = None,
    means: SemExpr | None = None,
    direction: SemExpr | None = None,
    domain: SemExpr | None = None,
    context: SemExpr | None = None,
    registry: VerbRegistry | None = None,
    extra_meta: tuple[tuple[str, Any], ...] = (),
) -> SemExpr:
    """Compile a Chinese verb into ``OBSERVE``, ``VERB_ACTION``, or ``UNMAPPED_YET``.

    - Unregistered glyphs always become ``OperatorKind.UNMAPPED_YET`` (依然未知),
      never silently dropped as deadwood.
    - Schemas whose effects consist exclusively of ``SetView`` and
      ``AddEdge("observed_by", ...)`` compile to ``OperatorKind.OBSERVE``.
    - All other registered schemas compile to ``OperatorKind.VERB_ACTION``.
    - ``lean_anchors`` are attached only on ``S1``/``S2`` expressions per Firewall 2.
    """
    named_roles: list[tuple[str, SemExpr]] = []
    for role_name, role_expr in (
        ("agent", agent),
        ("target", target),
        ("recipient", recipient),
        ("means", means),
        ("direction", direction),
        ("domain", domain),
        ("context", context),
    ):
        if role_expr is not None:
            named_roles.append((role_name, role_expr))

    taint = Taint.clean_s1()
    for _, role_expr in named_roles:
        taint = taint.join_checked(role_expr.taint)

    args = tuple(role_expr for _, role_expr in named_roles)
    roles = tuple(named_roles)

    schema = get_verb_schema(glyph, registry)
    if schema is None:
        base_meta: tuple[tuple[str, Any], ...] = (
            ("glyph", glyph),
            ("unmapped", glyph),
            ("status", "依然未知"),
        )
        return SemExpr(
            kind=OperatorKind.UNMAPPED_YET,
            label=glyph,
            args=args,
            roles=roles,
            taint=taint,
            meta=_merge_meta(base_meta, extra_meta),
            lean_anchors=(),
        )

    is_observe = bool(schema.effects) and all(
        _is_pure_observe_op(op) for op in schema.effects
    )
    kind = OperatorKind.OBSERVE if is_observe else OperatorKind.VERB_ACTION

    meta_items: list[tuple[str, Any]] = [
        ("verb", glyph),
        ("schema_source", schema.source),
        ("schema_roles", schema.roles),
    ]
    if schema.summary_zh:
        meta_items.append(("summary_zh", schema.summary_zh))

    anchors = (
        schema.lean_anchors
        if taint.stratum in (Stratum.S1, Stratum.S2)
        else ()
    )
    return SemExpr(
        kind=kind,
        label=glyph,
        args=args,
        roles=roles,
        taint=taint,
        meta=_merge_meta(tuple(meta_items), extra_meta),
        lean_anchors=anchors,
    )


def _unwrap_slot_node(node: SemExpr) -> tuple[SemExpr, bool]:
    """Unwrap RESTRICT/REL wrappers to their head carrier and detect causative ``使``."""
    cur = node
    saw_causative = False
    while True:
        if cur.kind is OperatorKind.RESTRICT:
            rd = role_dict(cur)
            mod = rd.get("modifier")
            if mod is not None and mod.label in ("使", "令"):
                saw_causative = True
            head = rd.get("head")
            if head is not None:
                cur = head
                continue
        elif cur.kind is OperatorKind.REL:
            rd = role_dict(cur)
            head = rd.get("head")
            if head is not None:
                cur = head
                continue
        break
    return cur, saw_causative


def _resolve_slot(
    node: SemExpr | None,
    *,
    default: str,
    prop_for_deictic: bool = False,
) -> str:
    if node is None:
        return default
    unwrapped, _ = _unwrap_slot_node(node)
    lbl = unwrapped.label
    if lbl.startswith("$"):
        return lbl
    if lbl == "此" and prop_for_deictic:
        return "$prop"
    if lbl in _SLOT_BY_LABEL:
        return _SLOT_BY_LABEL[lbl]
    return default


def _resolve_halted_action(
    act_node: SemExpr | None,
    reg: VerbRegistry,
    *,
    default_target: str,
    prop_for_deictic: bool,
) -> tuple[str, tuple[str, ...]] | None:
    """Extract ``(entity_slot, transition_names)`` from a structured action/verb AST node."""
    if act_node is None:
        return None
    inner, _ = _unwrap_slot_node(act_node)
    md = meta_dict(inner)
    verb_key = str(md.get("verb") or inner.label)
    if verb_key.startswith("causative:"):
        verb_key = verb_key.split(":", 1)[1]
    is_action_node = inner.kind in (
        OperatorKind.VERB_ACTION,
        OperatorKind.DO_INTERVENE,
        OperatorKind.OBSERVE,
    )
    act_schema = reg.get(verb_key)
    if not is_action_node and act_schema is None and verb_key not in _ACTION_TRANSITION_BY_VERB:
        return None
    act_rd = role_dict(inner)
    act_tgt = act_rd.get("target") or act_rd.get("observed")
    halt_ent = _resolve_slot(
        act_tgt,
        default=default_target,
        prop_for_deictic=prop_for_deictic,
    )
    if act_schema is not None:
        allowed: list[str] = []
        for op in act_schema.effects:
            if isinstance(op, AllowTransitions):
                for act in op.allowed_actions:
                    if act not in allowed:
                        allowed.append(act)
        if allowed:
            return halt_ent, tuple(allowed)
    if verb_key in _ACTION_TRANSITION_BY_VERB:
        return halt_ent, _ACTION_TRANSITION_BY_VERB[verb_key]
    return halt_ent, (_normalize_key(verb_key),)


def _normalize_key(label: str) -> str:
    return _KEY_NORMALIZATION.get(label, label)


def _contains_prop_marker(expr: SemExpr) -> bool:
    if expr.label in ("实", "事", "言", "辞", "prop", "$prop"):
        return True
    return any(_contains_prop_marker(arg) for arg in expr.args)


def _subst_placeholder(val: str, mapping: dict[str, str]) -> str:
    return mapping.get(val, val)


def _subst_op(op: GraphOp, mapping: dict[str, str]) -> GraphOp:
    if isinstance(op, AddEntity):
        return AddEntity(_subst_placeholder(op.entity, mapping), op.kind)
    if isinstance(op, RemoveEntity):
        return RemoveEntity(_subst_placeholder(op.entity, mapping))
    if isinstance(op, SplitEntity):
        return SplitEntity(
            _subst_placeholder(op.source, mapping),
            tuple(_subst_placeholder(p, mapping) for p in op.parts),
            op.part_rel,
        )
    if isinstance(op, MergeEntities):
        return MergeEntities(
            tuple(_subst_placeholder(p, mapping) for p in op.parts),
            _subst_placeholder(op.target, mapping),
            op.seam_attr,
        )
    if isinstance(op, AddEdge):
        return AddEdge(
            op.rel,
            _subst_placeholder(op.src, mapping),
            _subst_placeholder(op.dst, mapping),
        )
    if isinstance(op, RemoveEdge):
        return RemoveEdge(
            op.rel,
            _subst_placeholder(op.src, mapping),
            _subst_placeholder(op.dst, mapping),
        )
    if isinstance(op, SetAttr):
        return SetAttr(_subst_placeholder(op.entity, mapping), op.key, op.value)
    if isinstance(op, DeltaAttr):
        return DeltaAttr(
            _subst_placeholder(op.entity, mapping),
            op.key,
            op.delta,
            op.delta_role,
        )
    if isinstance(op, SetView):
        return SetView(
            _subst_placeholder(op.viewer, mapping),
            _subst_placeholder(op.target, mapping),
            op.key,
            op.value,
        )
    if isinstance(op, RestrictTransitions):
        return RestrictTransitions(
            _subst_placeholder(op.entity, mapping),
            op.blocked_actions,
        )
    if isinstance(op, BindCoupling):
        return BindCoupling(
            _subst_placeholder(op.observer, mapping),
            _subst_placeholder(op.observed, mapping),
            op.key,
            op.value,
            op.disturbance,
        )
    if isinstance(op, UpdateSupport):
        return UpdateSupport(
            _subst_placeholder(op.source, mapping),
            _subst_placeholder(op.sink, mapping),
            op.channel,
            op.delta,
        )
    return AllowTransitions(
        _subst_placeholder(op.entity, mapping),
        op.allowed_actions,
    )


def _subst_precondition(pre: Precondition, mapping: dict[str, str]) -> Precondition:
    subj = _subst_placeholder(pre.subject, mapping)
    tgt = (
        _subst_placeholder(pre.target_or_value, mapping)
        if isinstance(pre.target_or_value, str)
        else pre.target_or_value
    )
    return Precondition(pre.kind, subj, pre.key_or_rel, tgt, pre.negate)


def _collect_slots_from_schema(
    preconditions: tuple[Precondition, ...],
    effects: tuple[GraphOp, ...],
    *,
    include_agent: bool,
) -> tuple[str, ...]:
    found: set[str] = set()
    if include_agent:
        found.add("agent")

    def _scan(text: Any) -> None:
        if isinstance(text, str) and text.startswith("$"):
            base = text[1:].split("_", 1)[0]
            found.add(base)

    for pre in preconditions:
        _scan(pre.subject)
        _scan(pre.target_or_value)

    for op in effects:
        if isinstance(op, (AddEntity, RemoveEntity, RestrictTransitions, AllowTransitions)):
            _scan(op.entity)
        elif isinstance(op, SplitEntity):
            _scan(op.source)
        elif isinstance(op, MergeEntities):
            _scan(op.target)
        elif isinstance(op, (AddEdge, RemoveEdge)):
            _scan(op.src)
            _scan(op.dst)
        elif isinstance(op, (SetAttr, DeltaAttr)):
            _scan(op.entity)
            if isinstance(op, DeltaAttr) and op.delta_role:
                found.add(op.delta_role)
        elif isinstance(op, SetView):
            _scan(op.viewer)
            _scan(op.target)
        elif isinstance(op, BindCoupling):
            _scan(op.observer)
            _scan(op.observed)
        elif isinstance(op, UpdateSupport):
            _scan(op.source)
            _scan(op.sink)

    ordered = [r for r in _CANONICAL_ROLE_ORDER if r in found]
    for extra in sorted(found):
        if extra not in ordered:
            ordered.append(extra)
    return tuple(ordered)


def compile_verb_definition(
    expr: SemExpr,
    registry: VerbRegistry | None = None,
) -> tuple[VerbSchema, VerbRegistry]:
    """Compile a ``DEF_EQ`` (``X者，Y也``) definition AST into a ``VerbSchema``.

    Walks ``expr.args[1]`` compositionally over ``AND``, ``DO_INTERVENE``,
    ``PERSPECTIVE``, ``NOT``, ``RESTRICT``, ``OBSERVE``, ``PRED``, and nested
    ``VERB_ACTION`` nodes to synthesize preconditions and ``GraphOp`` effects,
    then registers the new ``VerbSchema`` into an updated immutable ``VerbRegistry``.
    """
    if expr.kind is not OperatorKind.DEF_EQ or len(expr.args) < 2:
        raise ValueError(
            "compile_verb_definition expects an OperatorKind.DEF_EQ SemExpr with LHS and RHS"
        )

    reg = registry if registry is not None else _DEFAULT_REGISTRY
    lhs = expr.args[0]
    rhs = expr.args[1]

    raw_name = lhs.label.strip()
    if len(raw_name) > 1 and raw_name.endswith("者"):
        raw_name = raw_name[:-1]
    if not raw_name:
        raise ValueError("Cannot extract verb name from DEF_EQ LHS")

    rhs_has_prop = _contains_prop_marker(rhs)
    preconditions: list[Precondition] = []
    effects: list[GraphOp] = []
    saw_causative = False

    def _apply_sub_schema(
        node: SemExpr,
        sub_schema: VerbSchema,
        *,
        negated: bool,
        actor_slot: str,
        target_slot: str,
    ) -> None:
        rd = role_dict(node)
        mapping: dict[str, str] = {
            "$agent": actor_slot,
            "$target": target_slot,
        }
        for rname, rexpr in rd.items():
            slot_key = f"${rname}"
            mapping[slot_key] = _resolve_slot(
                rexpr,
                default=mapping.get(slot_key, slot_key),
                prop_for_deictic=rhs_has_prop,
            )
        if not negated:
            for pre in sub_schema.preconditions:
                preconditions.append(_subst_precondition(pre, mapping))
            for op in sub_schema.effects:
                effects.append(_subst_op(op, mapping))
            return
        for op in sub_schema.effects:
            mapped_op = _subst_op(op, mapping)
            if isinstance(mapped_op, AllowTransitions):
                effects.append(
                    RestrictTransitions(mapped_op.entity, mapped_op.allowed_actions)
                )
            elif isinstance(mapped_op, RestrictTransitions):
                effects.append(
                    AllowTransitions(mapped_op.entity, mapped_op.blocked_actions)
                )
            elif isinstance(mapped_op, SetAttr) and isinstance(mapped_op.value, bool):
                effects.append(
                    SetAttr(mapped_op.entity, mapped_op.key, not mapped_op.value)
                )

    def walk(
        node: SemExpr,
        *,
        in_intervention: bool,
        negated: bool,
        actor_slot: str,
        target_slot: str,
    ) -> None:
        nonlocal saw_causative

        if node.kind is OperatorKind.AND:
            for child in node.args:
                walk(
                    child,
                    in_intervention=in_intervention,
                    negated=negated,
                    actor_slot=actor_slot,
                    target_slot=target_slot,
                )
            return

        if node.kind is OperatorKind.NOT:
            rd = role_dict(node)
            inner = rd.get("inner") or (node.args[0] if node.args else None)
            if inner is not None:
                walk(
                    inner,
                    in_intervention=in_intervention,
                    negated=not negated,
                    actor_slot=actor_slot,
                    target_slot=target_slot,
                )
            return

        if node.kind is OperatorKind.RESTRICT:
            rd = role_dict(node)
            mod = rd.get("modifier")
            head = rd.get("head")
            next_target = target_slot
            if mod is not None:
                if mod.label in ("使", "令"):
                    saw_causative = True
                else:
                    next_target = _resolve_slot(mod, default=target_slot)
            if head is not None:
                walk(
                    head,
                    in_intervention=in_intervention,
                    negated=negated,
                    actor_slot=actor_slot,
                    target_slot=next_target,
                )
            else:
                for child in node.args:
                    walk(
                        child,
                        in_intervention=in_intervention,
                        negated=negated,
                        actor_slot=actor_slot,
                        target_slot=next_target,
                    )
            return

        if node.kind is OperatorKind.DO_INTERVENE:
            saw_causative = True
            rd = role_dict(node)
            md = meta_dict(node)
            verb_name = str(md.get("verb") or node.label)
            if verb_name.startswith("causative:"):
                verb_name = verb_name.split(":", 1)[1]
            caus_target = rd.get("target") or (node.args[1] if len(node.args) >= 2 else None)
            eff = rd.get("effect") or (node.args[2] if len(node.args) >= 3 else None)
            sub_actor = actor_slot
            sub_target = target_slot
            if caus_target is not None:
                resolved = _resolve_slot(
                    caus_target,
                    default=target_slot,
                    prop_for_deictic=rhs_has_prop,
                )
                if resolved in ("$recipient", "$agent", "$observer"):
                    sub_actor = resolved
                else:
                    sub_target = resolved
            if verb_name == "止":
                # Whose action is halted: an enclosing causative with an explicit
                # causee (e.g. `使彼` -> `$recipient`) hands that causee down as
                # ``actor_slot``; the causee is the would-be performer of the halted
                # action, so it is the entity whose transition is blocked. Without a
                # causee (bare `止 + V`), the halted action belongs to ``$target``.
                halt_default = (
                    actor_slot
                    if actor_slot in _CAUSEE_ACTOR_SLOTS
                    else sub_target
                )
                halted = _resolve_halted_action(
                    caus_target,
                    reg,
                    default_target=halt_default,
                    prop_for_deictic=rhs_has_prop,
                )
                if halted is None and eff is not None and eff is not node:
                    eff_rd = role_dict(eff)
                    eff_tgt = eff_rd.get("target") or (eff.args[0] if eff.args else None)
                    halted = _resolve_halted_action(
                        eff_tgt,
                        reg,
                        default_target=halt_default,
                        prop_for_deictic=rhs_has_prop,
                    )
                if halted is not None:
                    halt_ent, actions = halted
                    if negated:
                        effects.append(AllowTransitions(halt_ent, actions))
                    else:
                        effects.append(RestrictTransitions(halt_ent, actions))
                    return
            if eff is not None and eff is not node:
                walk(
                    eff,
                    in_intervention=True,
                    negated=negated,
                    actor_slot=sub_actor,
                    target_slot=sub_target,
                )
                return
            if verb_name not in ("使", "令"):
                sub_schema = reg.get(verb_name)
                if sub_schema is not None:
                    _apply_sub_schema(
                        node,
                        sub_schema,
                        negated=negated,
                        actor_slot=sub_actor,
                        target_slot=sub_target,
                    )
            return

        if node.kind is OperatorKind.PERSPECTIVE:
            rd = role_dict(node)
            viewer_node = rd.get("agent")
            tgt_node = rd.get("target")
            view_node = rd.get("view")

            if viewer_node is not None:
                _, viewer_caus = _unwrap_slot_node(viewer_node)
                if viewer_caus:
                    saw_causative = True
            viewer_slot = _resolve_slot(
                viewer_node,
                default=actor_slot,
                prop_for_deictic=rhs_has_prop,
            )
            tgt_slot = _resolve_slot(
                tgt_node,
                default=target_slot,
                prop_for_deictic=rhs_has_prop,
            )

            view_val = not negated
            key_label = "observed"
            if view_node is not None:
                if view_node.kind is OperatorKind.NOT and view_node.args:
                    view_val = not view_val
                    key_label = _normalize_key(view_node.args[0].label)
                else:
                    key_label = _normalize_key(view_node.label)

            effects.append(SetView(viewer_slot, tgt_slot, key_label, view_val))
            return

        if node.kind is OperatorKind.OBSERVE:
            rd = role_dict(node)
            obs_node = rd.get("observer") or rd.get("agent")
            tgt_node = rd.get("observed") or rd.get("target") or (
                node.args[0] if node.args else None
            )
            viewer_slot = _resolve_slot(obs_node, default=actor_slot)
            tgt_slot = _resolve_slot(tgt_node, default=target_slot)
            key = _normalize_key(node.label) if node.label in _KEY_NORMALIZATION else "observed"
            if in_intervention:
                effects.append(SetView(viewer_slot, tgt_slot, key, not negated))
            else:
                preconditions.append(
                    Precondition("view", viewer_slot, key, True, negate=negated)
                )
            return

        if node.kind is OperatorKind.PRED:
            key = _normalize_key(node.label)
            subj_slot = (
                _resolve_slot(node.args[0], default=target_slot)
                if node.args
                else target_slot
            )
            if in_intervention:
                effects.append(SetAttr(subj_slot, key, not negated))
            else:
                preconditions.append(
                    Precondition("attr", subj_slot, key, True, negate=negated)
                )
            return

        if node.kind is OperatorKind.VERB_ACTION:
            sub_schema = reg.get(node.label)
            if sub_schema is not None:
                _apply_sub_schema(
                    node,
                    sub_schema,
                    negated=negated,
                    actor_slot=actor_slot,
                    target_slot=target_slot,
                )
                return

    walk(
        rhs,
        in_intervention=False,
        negated=False,
        actor_slot="$agent",
        target_slot="$prop" if rhs_has_prop else "$target",
    )

    pre_tuple = tuple(dict.fromkeys(preconditions))
    eff_tuple = tuple(dict.fromkeys(effects))
    roles = _collect_slots_from_schema(
        pre_tuple,
        eff_tuple,
        include_agent=saw_causative or bool(eff_tuple),
    )

    schema = VerbSchema(
        name=raw_name,
        roles=roles,
        preconditions=pre_tuple,
        effects=eff_tuple,
        summary_zh=f"由定义式编译：{raw_name}",
        source="definition",
        lean_anchors=(),
    )
    return schema, reg.register(schema)


__all__ = [
    "AddEntity",
    "RemoveEntity",
    "SplitEntity",
    "MergeEntities",
    "AddEdge",
    "RemoveEdge",
    "SetAttr",
    "DeltaAttr",
    "SetView",
    "RestrictTransitions",
    "AllowTransitions",
    "BindCoupling",
    "UpdateSupport",
    "GraphOp",
    "Precondition",
    "VerbSchema",
    "VerbRegistry",
    "BUILTIN_VERB_SCHEMAS",
    "default_verb_registry",
    "get_verb_schema",
    "make_verb_expr",
    "compile_verb_definition",
]
