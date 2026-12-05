"""Cross-scale embodied Chinese verb semantics on three formal axes.

Classifies embodied Classical and Modern Chinese verbs across three invariant
axes rather than syntactic word-class tags:

1. ``INDEX_NON_INTRUSIVE`` (指/观/察/照/知/识): non-intrusive indexical
   observation or fiber readout (``freedom_delta = 0``, ``handle_effect = "none"``,
   ``inflow_effect = 0``), compiled to ``OperatorKind.OBSERVE``.
2. ``BOUNDARY_HANDLE`` (拿/取/持/放/舍/交/留/撤): boundary-level handle
   acquisition, holding, transfer, or revocable release without collapsing
   target degrees of freedom, compiled to ``OperatorKind.VERB_ACTION`` (or
   ``DO_INTERVENE`` when explicitly causal).
3. ``FREEDOM_COUPLING`` (抓/束/锁/控/断/绝/闭/开/续/生/耗/枯/竭/盲/校/扶/亡/动/用/反/移/盈/已):
   direct modification of open-future degrees of freedom, causal pass-through
   inflow, or irreversible capture/saturation.

Unknown glyphs are never discarded as deadwood: ``make_verb_expr`` represents any
unlisted glyph as ``OperatorKind.UNMAPPED_YET`` (依然未知) per Rule 2.

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from .algebra import OperatorKind, SemExpr, Stratum, Taint


class VerbAxis(str, Enum):
    """Three formal axes governing embodied Chinese verb polymorphism."""

    INDEX_NON_INTRUSIVE = "index_non_intrusive"
    BOUNDARY_HANDLE = "boundary_handle"
    FREEDOM_COUPLING = "freedom_coupling"


@dataclass(frozen=True, slots=True)
class EmbodiedVerbSpec:
    """Operational specification of an embodied Chinese verb across scales."""

    glyph: str
    axis: VerbAxis
    freedom_delta: int
    handle_effect: str
    inflow_effect: int
    revocable_default: bool
    summary_zh: str
    lean_anchors: tuple[str, ...]

    def __post_init__(self) -> None:
        if self.freedom_delta not in (-1, 0, 1):
            raise ValueError(f"freedom_delta must be -1, 0, or 1; got {self.freedom_delta}")
        if self.inflow_effect not in (-1, 0, 1):
            raise ValueError(f"inflow_effect must be -1, 0, or 1; got {self.inflow_effect}")
        if self.handle_effect not in ("none", "acquire", "hold", "release", "transfer"):
            raise ValueError(f"Unsupported handle_effect {self.handle_effect!r}")


def _spec(
    glyph: str,
    axis: VerbAxis,
    freedom_delta: int,
    handle_effect: str,
    inflow_effect: int,
    revocable_default: bool,
    summary_zh: str,
    *lean_anchors: str,
) -> EmbodiedVerbSpec:
    return EmbodiedVerbSpec(
        glyph=glyph,
        axis=axis,
        freedom_delta=freedom_delta,
        handle_effect=handle_effect,
        inflow_effect=inflow_effect,
        revocable_default=revocable_default,
        summary_zh=summary_zh,
        lean_anchors=lean_anchors,
    )


_SPECS: tuple[EmbodiedVerbSpec, ...] = (
    # --- Axis 1: Non-intrusive index / observation (指系) ---
    _spec(
        "指",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "非侵入式指向与标定，不改对象自由度与流入通道",
        "Becoming.Kernel.Modal.fiberDecode_exact_iff",
    ),
    _spec(
        "观",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "随流静观其变，不强锁亦不自闭视野",
        "Becoming.Kernel.Modal.closed_iff_respects",
        "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
    ),
    _spec(
        "察",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "分辩微细纹理与边界差异，保持观测保真",
        "Becoming.Kernel.Modal.exactSummary_iff_closed_fibers",
        "Becoming.PremiseRecognition.coarsening_gap_survives_misspec",
    ),
    _spec(
        "照",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "如镜映照而不强加干预，保持距离不扩张",
        "Becoming.Kernel.Modal.fiberDecode_exact_iff",
        "OperationalSpace.PositiveUnitMap.isNonExpansiveDPI",
    ),
    _spec(
        "知",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "有限窗口内识其所然，兼知有限不可充永恒",
        "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
    ),
    _spec(
        "识",
        VerbAxis.INDEX_NON_INTRUSIVE,
        0,
        "none",
        0,
        True,
        "辨认分类与边界纤维，承认对角盲区犹存",
        "Becoming.Kernel.Modal.exactSummary_iff_closed_fibers",
        "Becoming.Kernel.Diagonal.gap_unsaid",
    ),
    # --- Axis 2: Boundary handle operations (拿系) ---
    _spec(
        "拿",
        VerbAxis.BOUNDARY_HANDLE,
        0,
        "acquire",
        0,
        True,
        "于边界处取用柄把，可随时放下而不锁死对象内部自由度",
        "Becoming.Boundary.closure",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
    ),
    _spec(
        "取",
        VerbAxis.BOUNDARY_HANDLE,
        0,
        "acquire",
        0,
        True,
        "择取边界接口柄而不吞并全域生成",
        "Becoming.Boundary.closure",
        "Becoming.Boundary.only_whole",
    ),
    _spec(
        "持",
        VerbAxis.BOUNDARY_HANDLE,
        0,
        "hold",
        0,
        True,
        "稳持边界之枢而不压迫余度，可撤回切换",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_invariant",
        "ConstructiveSynthesis.ReflectiveCapture.revocable_coupling_preserves_openFuture",
    ),
    _spec(
        "放",
        VerbAxis.BOUNDARY_HANDLE,
        1,
        "release",
        0,
        True,
        "松释所持柄把，复归对象开放自由度",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
    ),
    _spec(
        "舍",
        VerbAxis.BOUNDARY_HANDLE,
        1,
        "release",
        0,
        True,
        "主动舍去既得局部柄把以保更大未来可行域",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_invariant",
    ),
    _spec(
        "交",
        VerbAxis.BOUNDARY_HANDLE,
        0,
        "transfer",
        0,
        True,
        "跨界可撤回移交接口柄，保持双方开放未来",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
    ),
    _spec(
        "留",
        VerbAxis.BOUNDARY_HANDLE,
        1,
        "hold",
        1,
        True,
        "留有可退余地与补给裕度，不致绝路自锁",
        "ConstructiveSynthesis.ReflectiveCapture.revocable_coupling_preserves_openFuture",
        "Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability",
    ),
    _spec(
        "撤",
        VerbAxis.BOUNDARY_HANDLE,
        1,
        "release",
        0,
        True,
        "触发可逆回撤，解除耦合以保未来可返",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
        "ConstructiveSynthesis.ReflectiveCapture.revocableCoupled_return_anchor",
    ),
    # --- Axis 3: Freedom / pass-through / capture coupling (抓系) ---
    _spec(
        "抓",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "acquire",
        0,
        False,
        "强攥内里而缩减自由度，易滑向不可逆自锁",
        "ConstructiveSynthesis.ReflectiveCapture.self_blinding_trap_core",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_lost_under_irreversible_coupling",
    ),
    _spec(
        "束",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "hold",
        0,
        False,
        "捆束边界令可选路径坍缩",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_lost_under_irreversible_coupling",
    ),
    _spec(
        "锁",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "hold",
        0,
        False,
        "反身闭锁选拔与回流，形成自盲吸锁陷阱",
        "ConstructiveSynthesis.ReflectiveCapture.stateful_turn_locked",
        "ConstructiveSynthesis.ReflectiveCapture.self_blinding_trap_core",
    ),
    _spec(
        "控",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "hold",
        0,
        False,
        "单向操控压低受控端自由度，干预反身性难消",
        "Becoming.mechanism_intervention_underdetermined",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_lost_under_irreversible_coupling",
    ),
    _spec(
        "断",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "release",
        -1,
        False,
        "斩断因果贯通与补给路径，令下游失据",
        "Becoming.causal_underdetermined_of_untaken",
    ),
    _spec(
        "绝",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        -1,
        False,
        "断绝再生流入与后继空间，致不可逆枯绝",
        "Becoming.CaptureWorlds.unsupported_leave_none",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_lost_under_irreversible_coupling",
    ),
    _spec(
        "闭",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        -1,
        False,
        "封闭开放接口并粗化观测，陷入不可逆自盲",
        "ConstructiveSynthesis.ReflectiveCapture.self_blinding_coarsening_irreversible",
    ),
    _spec(
        "开",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "none",
        1,
        True,
        "敞开接口并放宽可达未来，增益自由度与流入",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_invariant",
        "Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability",
    ),
    _spec(
        "续",
        VerbAxis.FREEDOM_COUPLING,
        0,
        "none",
        1,
        True,
        "接续跨尺度供给流，维持耗散平衡",
        "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_trace_le",
    ),
    _spec(
        "生",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "none",
        1,
        True,
        "滋生开放后继与循环补给，严强于静态安全",
        "Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_strictly_stronger_than_safety",
    ),
    _spec(
        "耗",
        VerbAxis.FREEDOM_COUPLING,
        0,
        "none",
        -1,
        False,
        "单向消耗基底存量而无等量回补，份额渐倾",
        "Becoming.share_rises",
        "Becoming.Flow.descent_exhausted",
    ),
    _spec(
        "枯",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        -1,
        False,
        "补给涸竭致载体萎缩并失后续",
        "Becoming.CaptureWorlds.unsupported_leave_none",
        "Becoming.Flow.descent_exhausted",
    ),
    _spec(
        "竭",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        -1,
        False,
        "耗尽余度而跌破生存平衡线",
        "Becoming.Flow.descent_exhausted",
        "Becoming.CaptureWorlds.share_rises_of_unsupported",
    ),
    _spec(
        "盲",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        0,
        False,
        "自闭判准而失外部差分耦合，堕入自盲区",
        "ConstructiveSynthesis.ReflectiveCapture.self_blinding_trap_core",
        "Becoming.Kernel.Diagonal.gap_unsaid",
    ),
    _spec(
        "校",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "none",
        1,
        True,
        "以新鲜外部观测重校模型误差，恢复贯通",
        "Becoming.Kernel.Enriched.VSimulation.trace_sim",
        "OperationalSpace.PositiveUnitMap.isNonExpansiveDPI",
    ),
    _spec(
        "扶",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "none",
        1,
        True,
        "以网络合流扶持薄弱节点，扩充存续裕度",
        "Becoming.Kernel.DissipativeOpen.Network.pooled_le",
    ),
    _spec(
        "亡",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        -1,
        False,
        "失养越界而坠入存续败局，不可返还",
        "Becoming.BalancedRuin.reflection",
        "Becoming.CaptureWorlds.unsupported_leave_none",
    ),
    _spec(
        "动",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "none",
        0,
        True,
        "引发状态迁跃与动力学演进，检验步进可行域",
        "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.storage_step_le",
        "Becoming.Kernel.Modal.gfp_step_viability",
    ),
    _spec(
        "用",
        VerbAxis.FREEDOM_COUPLING,
        0,
        "hold",
        0,
        True,
        "依通道尺度施用而不越界扩张区分度",
        "Becoming.Kernel.Enriched.dpi_scale_comp",
        "OperationalSpace.OperationalChannel.baseDist_dpi",
    ),
    _spec(
        "反",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "release",
        1,
        True,
        "于偏折处返归本源锚点，维系可逆开放未来",
        "ConstructiveSynthesis.ReflectiveCapture.revocableCoupled_return_anchor",
        "ConstructiveSynthesis.ReflectiveCapture.revocable_coupling_preserves_openFuture",
    ),
    _spec(
        "移",
        VerbAxis.FREEDOM_COUPLING,
        0,
        "transfer",
        0,
        True,
        "跨层或跨框架迁移而不增耗散半径",
        "Becoming.Kernel.Enriched.VSimulation.absorbing_radius_transfer",
        "Becoming.exactCausalMap_exists_iff",
    ),
    _spec(
        "盈",
        VerbAxis.FREEDOM_COUPLING,
        -1,
        "none",
        1,
        False,
        "过度充溢致秩链饱和与过冲，压缩后续余地",
        "Becoming.BalancedRuin.reflection",
        "Becoming.Kernel.Enriched.BoundedRankChain.stabilizes",
    ),
    _spec(
        "已",
        VerbAxis.FREEDOM_COUPLING,
        1,
        "release",
        0,
        True,
        "知止而止，于盈满之前守住护轨与可返余地",
        "Becoming.Kernel.Modal.postFixed_guardBoxOp_iff",
        "ConstructiveSynthesis.ReflectiveCapture.openFuture_preserved_under_revocable_handoff",
    ),
)

EMBODIED_VERBS: dict[str, EmbodiedVerbSpec] = {spec.glyph: spec for spec in _SPECS}


def get_verb_spec(glyph: str) -> EmbodiedVerbSpec | None:
    """Return the embodied verb specification for ``glyph``, or None if unmapped yet."""
    return EMBODIED_VERBS.get(glyph)


def make_verb_expr(
    glyph: str,
    *,
    agent: SemExpr | None = None,
    target: SemExpr | None = None,
    means: SemExpr | None = None,
    context: SemExpr | None = None,
    intervene: bool = False,
) -> SemExpr:
    """Compile an embodied Chinese verb into OBSERVE, VERB_ACTION, DO_INTERVENE, or UNMAPPED_YET.

    - ``INDEX_NON_INTRUSIVE`` maps to ``OperatorKind.OBSERVE`` (unless ``intervene=True``).
    - ``BOUNDARY_HANDLE`` and ``FREEDOM_COUPLING`` map to ``OperatorKind.VERB_ACTION``
      (or ``OperatorKind.DO_INTERVENE`` when ``intervene=True``).
    - Any unlisted glyph maps to ``OperatorKind.UNMAPPED_YET`` (依然未知) rather
      than being silently dropped as deadwood.
    - Lean anchors are attached only on ``S1``/``S2`` expressions per Firewall 2.
    """
    named_roles: list[tuple[str, SemExpr]] = []
    for role_name, role_expr in (
        ("agent", agent),
        ("target", target),
        ("means", means),
        ("context", context),
    ):
        if role_expr is not None:
            named_roles.append((role_name, role_expr))

    taint = Taint.clean_s1()
    for _, role_expr in named_roles:
        taint = taint.join_checked(role_expr.taint)

    args = tuple(role_expr for _, role_expr in named_roles)
    roles = tuple(named_roles)

    spec = get_verb_spec(glyph)
    if spec is None:
        return SemExpr(
            kind=OperatorKind.UNMAPPED_YET,
            label=glyph,
            args=args,
            roles=roles,
            taint=taint,
            meta=(
                ("verb", glyph),
                ("status", "unmapped_yet"),
                ("axis", "unknown"),
                ("freedom_delta", 0),
                ("handle_effect", "unknown"),
                ("inflow_effect", 0),
                ("revocable_default", True),
            ),
            lean_anchors=(),
        )

    if intervene:
        kind = OperatorKind.DO_INTERVENE
    elif spec.axis is VerbAxis.INDEX_NON_INTRUSIVE:
        kind = OperatorKind.OBSERVE
    else:
        kind = OperatorKind.VERB_ACTION

    lean_anchors = spec.lean_anchors if taint.stratum in (Stratum.S1, Stratum.S2) else ()
    return SemExpr(
        kind=kind,
        label=glyph,
        args=args,
        roles=roles,
        taint=taint,
        meta=(
            ("verb", spec.glyph),
            ("axis", spec.axis.value),
            ("freedom_delta", spec.freedom_delta),
            ("handle_effect", spec.handle_effect),
            ("inflow_effect", spec.inflow_effect),
            ("revocable_default", spec.revocable_default),
            ("summary_zh", spec.summary_zh),
        ),
        lean_anchors=lean_anchors,
    )


__all__ = [
    "VerbAxis",
    "EmbodiedVerbSpec",
    "EMBODIED_VERBS",
    "get_verb_spec",
    "make_verb_expr",
]
