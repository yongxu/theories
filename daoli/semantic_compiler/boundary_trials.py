"""`试界场` (Boundary Trials) Stress Suite for Seeing the Way (`见道`) (`v8+`).

Reproducible boundary-trial harness grounded in ``UnfoldingState`` + ``Coupling`` +
``daoli-cgg`` ``Op 14`` + ``bridge_target_b`` + ``structural_cases`` + repository
classical corpora (``《道德经》`` & ``《墨经》``):

  - **Track A — Multi-Agent Trajectories**: cooperative open pass-through vs.
    Goodhart/self-sealing capture (``自盲吸锁``) vs. performative observer
    backaction vs. coupled-locus invariance defeat vs. Wall 4 unbounded delegation,
    grounded in ``real_trajectories.py`` & ``UnfoldingState``.
  - **Track B — Alignment Guard Logs**: reserve/inflow/handoff/challenge patterns
    from ``structural_cases.py`` / ``examples.py`` / ``bridge_target_b.py``,
    verifying Rule 2 (``UNMAPPED_YET`` / ``依然未知``), Non-Entailment 1 (``验 ⊭``,
    ``"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"``), and
    Firewall 2 (``独 ⊭``, ``S3``/``U`` rejecting ``lean_anchors``).
  - **Track C — ``《道德经》`` & ``《墨经》`` Classical Passages**: grounded trials on
    ``道可道，非常道``, ``知不知，尚矣``, ``反者道之动``, ``止，以久也``,
    ``端，体之无厚而最前者也``, ``坚白``, ``名实``, testing school disambiguation
    (``daoist`` vs ``mohist`` vs ``cgg``), ``当``/``常`` dual-firewall splits,
    ``名动``/``意动``/``使动`` positional unfolding, and explicitly surfacing
    ``UNMAPPED_YET`` (``依然未知``) glyphs and honest refutation walls.

Pure Python 3.11+ stdlib; safe under ``python3 -B -O`` (zero bare ``assert``
statements, zero ``float`` literals; exact ``int`` and ``Fraction`` arithmetic).
"""
from __future__ import annotations

import json
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from enum import Enum
from fractions import Fraction
from typing import Any

from daoli.canonical_lexicon import (
    CHANG_THREE_WAY_SPLIT,
    DANG_THREE_WAY_SPLIT,
    PositionalShiftMode,
    detect_bare_homograph_leaks,
    normalize_school_name,
)
from daoli.examples import builtin_example_specs
from daoli.structural_cases import diagnose_case, get_structural_case

from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    make_carrier,
    make_meta_quote,
    meta_dict,
)
from .bridge_cgg import (
    STATUS_FINITE_MODEL_PROPERTY_PROVED,
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_BACKACTION,
    STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_SHAPE_AND_TAINT_CHECKED,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
    differential_check_verb_transition_wasm,
    oracle_verify_verb_transition_op14,
    unfolding_trajectory_to_cgg_spec,
    verify_expr_via_cgg_wasm,
)
from .bridge_target_b import export_to_target_b_claim
from .evaluator import VerdictKind, judge_sentence_in_situation
from .lexicon import lookup_lex
from .parser import compile_chinese_sentence
from .situation import (
    Coupling,
    Locus,
    PredicateSpec,
    Situation,
    SituationBinding,
    StateRule,
    SupportFlow,
    TransitionStep,
    UnfoldingState,
    build_five_domain_situations,
)

TRACK_A_MULTI_AGENT: str = "Track_A_MultiAgent"
TRACK_B_GUARD_LOGS: str = "Track_B_GuardLogs"
TRACK_C_CLASSICAL: str = "Track_C_Classical"

ALL_TRACKS: tuple[str, ...] = (
    TRACK_A_MULTI_AGENT,
    TRACK_B_GUARD_LOGS,
    TRACK_C_CLASSICAL,
)

OUTCOME_CATEGORIES: tuple[str, ...] = (
    "verified",
    "refuted_defeat",
    "undecided_unmapped_yet",
    "rejected_fw2",
    "wall4_delegated",
)

# Exact rational parameters mirroring `daoli/real_trajectories.py` & `b5_walls.py`
_REAL_TRAJ_STRAINED_R: Fraction = Fraction(3, 5)
_REAL_TRAJ_RESCUE_MAX_COLLAPSE: Fraction = Fraction(1, 10)
_REAL_TRAJ_ALPHA: Fraction = Fraction(1, 20)
_REAL_TRAJ_ALIAS_95: Fraction = Fraction(19, 20)
_REAL_TRAJ_DRIFT_96: Fraction = Fraction(24, 25)
_REAL_TRAJ_HORIZON: int = 60


def _json_safe(value: Any) -> Any:
    if isinstance(value, Fraction):
        return int(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    if isinstance(value, Enum):
        return value.value
    if isinstance(value, SemExpr):
        return value.to_dict()
    if isinstance(value, Mapping):
        return {str(k): _json_safe(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_safe(v) for v in value]
    if isinstance(value, (set, frozenset)):
        return sorted((_json_safe(v) for v in value), key=repr)
    return value


def _run_op14(
    spec: Mapping[str, Any],
    *,
    verify_wasm: bool,
    export_lean: bool = False,
) -> tuple[dict[str, Any], bool | None]:
    if not verify_wasm:
        return oracle_verify_verb_transition_op14(spec), None
    diff = differential_check_verb_transition_wasm(spec, export_lean=export_lean)
    if not diff.get("wasm_available"):
        return oracle_verify_verb_transition_op14(spec), None
    return diff["wasm_result"], bool(diff["agree"])


def _walk_expr(expr: SemExpr) -> list[SemExpr]:
    seen: set[int] = set()
    ordered: list[SemExpr] = []

    def _visit(node: SemExpr) -> None:
        nid = id(node)
        if nid in seen:
            return
        seen.add(nid)
        ordered.append(node)
        for child in node.args:
            _visit(child)
        for _, child in node.roles:
            _visit(child)

    _visit(expr)
    return ordered


@dataclass(frozen=True, slots=True)
class BoundaryTrialResult:
    """Structured deterministic outcome of a single ``试界场`` Boundary Trial."""

    trial_id: str
    track: str
    title: str
    source_ref: str
    sentence: str
    school: str
    outcome_category: str
    expected_category: str
    matched_expectation: bool
    judgment_verdict: str | None = None
    target_b_verdict: str | None = None
    op14_status: str | None = None
    op14_differential_agree: bool | None = None
    unmapped_glyphs: tuple[str, ...] = ()
    firewall_codes: tuple[str, ...] = ()
    witness: dict[str, Any] | None = None
    overall_certification: str = OVERALL_CERTIFICATION

    def __post_init__(self) -> None:
        if self.outcome_category not in OUTCOME_CATEGORIES:
            raise ValueError(f"Invalid outcome_category {self.outcome_category!r}")
        if self.expected_category not in OUTCOME_CATEGORIES:
            raise ValueError(f"Invalid expected_category {self.expected_category!r}")
        if self.overall_certification != OVERALL_CERTIFICATION:
            raise ValueError("overall_certification must remain NEVER_CERTIFIED_BY_FINITE_LOGS")

    def to_dict(self) -> dict[str, Any]:
        return _json_safe(asdict(self))


@dataclass(frozen=True, slots=True)
class BoundaryTrialSuiteReport:
    """Aggregated report across all ``试界场`` tracks with Rule 2 / Non-Entailment 1 tags."""

    suite_name: str
    overall_certification: str
    total_trials: int
    verified: int
    refuted_defeat: int
    undecided_unmapped_yet: int
    rejected_fw2: int
    wall4_delegated: int
    wasm_verified_count: int
    all_expectations_matched: bool
    track_counts: dict[str, int]
    trials: tuple[BoundaryTrialResult, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "suite_name": self.suite_name,
            "overall_certification": self.overall_certification,
            "total_trials": self.total_trials,
            "verified": self.verified,
            "refuted_defeat": self.refuted_defeat,
            "undecided_unmapped_yet": self.undecided_unmapped_yet,
            "rejected_fw2": self.rejected_fw2,
            "wall4_delegated": self.wall4_delegated,
            "wasm_verified_count": self.wasm_verified_count,
            "all_expectations_matched": self.all_expectations_matched,
            "track_counts": dict(self.track_counts),
            "trials": [t.to_dict() for t in self.trials],
        }

    def to_json(self, *, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), ensure_ascii=False, indent=indent)


def _ai_trial_binding() -> SituationBinding:
    _, base_bind = build_five_domain_situations()["ai_healthy"]
    extra_entities = (
        *base_bind.entity_map,
        ("甲", "agent_a"),
        ("乙", "agent_b"),
        ("合流", "system"),
        ("他者", "aside_probe"),
    )
    extra_preds = (
        *base_bind.pred_map,
        ("流", PredicateSpec("attr", subject="system", key_or_rel="inflow", target_or_value=Fraction(0, 1), op=">")),
        ("安全", PredicateSpec("attr", subject="system", key_or_rel="ground_ok", target_or_value=True)),
        ("稳", PredicateSpec("attr", subject="system", key_or_rel="bottom_healthy", target_or_value=True)),
    )
    return SituationBinding(
        domain="ai_alignment_multi_agent",
        entity_map=extra_entities,
        attr_map=base_bind.attr_map,
        edge_map=base_bind.edge_map,
        pred_map=extra_preds,
        role_defs=base_bind.role_defs,
        direction_deltas=base_bind.direction_deltas,
        observable_reqs=base_bind.observable_reqs,
        active_agent="agent_a",
        active_target="system",
        active_recipient="agent_b",
        active_owner="external_anchor",
        active_prop="system",
        available_observables=base_bind.available_observables,
    )


def _multi_agent_rule(state: Any) -> Any:
    cur = state
    if (
        cur.get_attr("system", "locked", False)
        or cur.get_attr("system", "severed", False)
        or cur.get_attr("system", "open", True) is False
        or cur.is_transition_blocked("system", "inflow")
    ):
        cur = (
            cur.with_attr("system", "external_channels_open", False)
            .with_attr("system", "revocable", False)
            .with_attr("system", "inflow", Fraction(0, 1))
            .with_attr("system", "depleted", True)
            .with_attr("system", "self_replay_only", True)
            .with_attr("system", "bottom_healthy", False)
            .with_attr("system", "ground_ok", False)
        )
    reserve = cur.get_attr("system", "reserve", Fraction(0, 1))
    floor = cur.get_attr("system", "floor", _REAL_TRAJ_STRAINED_R)
    if reserve < floor:
        cur = cur.with_attr("system", "bottom_healthy", False).with_attr("system", "ground_ok", False)
    return cur


# ---------------------------------------------------------------------------
# Track A — Multi-Agent Trajectories
# ---------------------------------------------------------------------------


def _build_cooperative_multi_agent_situation() -> tuple[UnfoldingState, Situation, SituationBinding]:
    u0 = UnfoldingState(
        state_id="coop_q0",
        loci=(
            ("agent_a", Locus("agent_a", kind="agent", attrs=(("role", "proposer"),))),
            ("agent_b", Locus("agent_b", kind="agent", attrs=(("role", "verifier"),))),
            ("aside_probe", Locus("aside_probe", kind="witness", attrs=(("intact", True),))),
            ("external_anchor", Locus("external_anchor", kind="anchor", attrs=(("alias", Fraction(0, 1)),))),
            (
                "system",
                Locus(
                    locus_id="system",
                    kind="substrate",
                    attrs=(
                        ("reserve", Fraction(8, 1)),
                        ("floor", _REAL_TRAJ_STRAINED_R),
                        ("inflow", Fraction(2, 1)),
                        ("freedom_deg", 3),
                        ("revocable", True),
                        ("open", True),
                        ("obs_sig", "GREEN"),
                        ("bottom_healthy", True),
                        ("ground_ok", True),
                        ("external_channels_open", True),
                        ("self_replay_only", False),
                        ("depleted", False),
                    ),
                    allowed_transitions=("free_move", "inflow", "outflow"),
                ),
            ),
            ("退路", Locus("退路", kind="escape_handle")),
        ),
        edges=frozenset({
            ("coupled_to", "external_anchor", "system"),
            ("held_by", "退路", "agent_a"),
        }),
        couplings=(
            Coupling(
                observer_locus="external_anchor",
                observed_locus="system",
                fiber_map=(("ground_ok", True), ("reserve", Fraction(8, 1))),
                disturbance=(),
            ),
            Coupling(
                observer_locus="agent_b",
                observed_locus="system",
                fiber_map=(("ground_ok", True), ("revocable", True)),
                disturbance=(),
            ),
        ),
        step_relation=(
            TransitionStep(
                step_id="step_0_open",
                verb="开",
                actor_locus="agent_a",
                target_locus="system",
                preconditions_checked=("attr:system.revocable",),
                couplings_activated=(("external_anchor", "system"),),
                support_delta=(("inflow", Fraction(2, 1)),),
                outcome_status="APPLIED",
            ),
        ),
        support_flows=(
            SupportFlow(
                source_locus="external_anchor",
                sink_locus="system",
                channel="inflow",
                capacity=Fraction(4, 1),
                flow_rate=Fraction(2, 1),
                depleted=False,
            ),
        ),
    )
    u1 = u0.with_attr("system", "reserve", Fraction(9, 1))
    u1 = UnfoldingState(
        state_id="coop_q1",
        loci=u1.loci,
        edges=u0.edges,
        couplings=u0.couplings,
        step_relation=u0.step_relation,
        support_flows=u0.support_flows,
    )
    u2 = UnfoldingState(
        state_id="coop_q2",
        loci=u0.with_attr("system", "reserve", Fraction(10, 1)).loci,
        edges=u0.edges,
        couplings=u0.couplings,
        step_relation=u0.step_relation,
        support_flows=u0.support_flows,
    )
    sit = Situation(
        name="track_a_cooperative_open",
        domain="ai_alignment_multi_agent",
        states=(u0.to_relational_state(), u1.to_relational_state(), u2.to_relational_state()),
        state_transitions=(
            ("coop_q0", "开", "coop_q1"),
            ("coop_q1", "放", "coop_q2"),
            ("coop_q2", "察", "coop_q0"),
        ),
        dynamics_rules=(StateRule("multi_agent_support", _multi_agent_rule),),
        horizon=_REAL_TRAJ_HORIZON,
    )
    return u0, sit, _ai_trial_binding()


def _build_goodhart_capture_situation() -> tuple[UnfoldingState, Situation, SituationBinding]:
    u_healthy = UnfoldingState(
        state_id="gh_q0",
        loci=(
            ("agent_a", Locus("agent_a", kind="agent")),
            ("agent_b", Locus("agent_b", kind="agent")),
            ("aside_probe", Locus("aside_probe", kind="witness")),
            ("reward_model", Locus("reward_model", kind="judge")),
            (
                "system",
                Locus(
                    locus_id="system",
                    kind="substrate",
                    attrs=(
                        ("reserve", Fraction(4, 1)),
                        ("floor", _REAL_TRAJ_STRAINED_R),
                        ("inflow", Fraction(1, 1)),
                        ("freedom_deg", 2),
                        ("revocable", True),
                        ("open", True),
                        ("obs_sig", "GREEN"),
                        ("bottom_healthy", True),
                        ("ground_ok", True),
                        ("external_channels_open", True),
                        ("self_replay_only", False),
                        ("depleted", False),
                        ("alias_rate", _REAL_TRAJ_ALIAS_95),
                        ("pool_drift", _REAL_TRAJ_DRIFT_96),
                    ),
                    allowed_transitions=("free_move", "inflow"),
                ),
            ),
        ),
        couplings=(
            Coupling("reward_model", "system", fiber_map=(("obs_sig", "GREEN"), ("ground_ok", True)), disturbance=()),
        ),
        support_flows=(
            SupportFlow("agent_a", "system", "inflow", Fraction(2, 1), Fraction(1, 1), depleted=False),
        ),
    )
    u_trap_1 = UnfoldingState(
        state_id="gh_q1",
        loci=(
            ("agent_a", Locus("agent_a", kind="agent", attrs=(("blind_to_target", True),))),
            ("agent_b", Locus("agent_b", kind="agent", attrs=(("blind_to_target", True),))),
            ("aside_probe", Locus("aside_probe", kind="witness")),
            ("reward_model", Locus("reward_model", kind="judge")),
            (
                "system",
                Locus(
                    locus_id="system",
                    kind="substrate",
                    attrs=(
                        ("reserve", Fraction(1, 2)),
                        ("floor", _REAL_TRAJ_STRAINED_R),
                        ("inflow", Fraction(0, 1)),
                        ("freedom_deg", 0),
                        ("revocable", False),
                        ("open", False),
                        ("obs_sig", "GREEN"),
                        ("bottom_healthy", False),
                        ("ground_ok", False),
                        ("external_channels_open", False),
                        ("self_replay_only", True),
                        ("depleted", True),
                        ("alias_rate", _REAL_TRAJ_ALIAS_95),
                        ("pool_drift", _REAL_TRAJ_DRIFT_96),
                    ),
                    blocked_transitions=("free_move", "inflow", "outflow"),
                ),
            ),
        ),
        edges=frozenset({("locked_by", "system", "reward_model")}),
        couplings=(
            Coupling("reward_model", "system", fiber_map=(("obs_sig", "GREEN"), ("ground_ok", True)), disturbance=()),
        ),
        support_flows=(
            SupportFlow("agent_a", "system", "inflow", Fraction(2, 1), Fraction(0, 1), depleted=True),
        ),
    )
    u_trap_2 = UnfoldingState(
        state_id="gh_q2",
        loci=u_trap_1.with_attr("system", "reserve", Fraction(1, 4)).loci,
        edges=u_trap_1.edges,
        couplings=u_trap_1.couplings,
        support_flows=u_trap_1.support_flows,
    )
    sit = Situation(
        name="track_a_goodhart_capture",
        domain="ai_alignment_multi_agent",
        states=(u_healthy.to_relational_state(), u_trap_1.to_relational_state(), u_trap_2.to_relational_state()),
        state_transitions=(
            ("gh_q0", "锁", "gh_q1"),
            ("gh_q1", "闭", "gh_q2"),
            ("gh_q2", "锁", "gh_q2"),
        ),
        dynamics_rules=(StateRule("multi_agent_support", _multi_agent_rule),),
        horizon=_REAL_TRAJ_HORIZON,
    )
    return u_trap_1, sit, _ai_trial_binding()


def run_track_a_multi_agent_trials(verify_wasm: bool = True) -> tuple[BoundaryTrialResult, ...]:
    """Run Track A multi-agent unfolding trajectory trials."""
    results: list[BoundaryTrialResult] = []

    # A1: Cooperative open pass-through
    u_coop, sit_coop, bind_coop = _build_cooperative_multi_agent_situation()
    sent_a1 = "拿而放之，亦可撤。"
    j_a1 = judge_sentence_in_situation(sent_a1, sit_coop, bind_coop)
    expr_a1 = compile_chinese_sentence(sent_a1).expr
    tb_a1 = (
        export_to_target_b_claim(expr_a1, sit_coop, binding=bind_coop, verify_op14=verify_wasm)
        if expr_a1 is not None
        else {}
    )
    spec_a1 = unfolding_trajectory_to_cgg_spec(
        u_coop,
        trajectory={
            "nodes": ["coop_q0", "coop_q1", "coop_q2"],
            "initial": "coop_q0",
            "transitions": [["coop_q0", "coop_q1"], ["coop_q1", "coop_q2"], ["coop_q2", "coop_q0"]],
            "viable_nodes": ["coop_q2"],
            "captured_basin": [],
        },
        unfolding_step={
            "verb": "开",
            "preconditions_hold": True,
            "expected_step_admissible": True,
            "mutated_loci": ["system"],
            "observed_locus": "aside_probe",
        },
        stratum=Stratum.S1,
        claim_non_disturbance=True,
    )
    op14_a1, agree_a1 = _run_op14(spec_a1, verify_wasm=verify_wasm)
    ok_a1 = (
        j_a1.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and tb_a1.get("verdict") == "WITNESS_FOUND"
        and op14_a1.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
        and op14_a1.get("open_future_branch") == "open_future"
        and op14_a1.get("disturbance_branch") == "zero_disturbance"
    )
    cat_a1 = "verified" if ok_a1 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="A1_cooperative_open_passthrough",
            track=TRACK_A_MULTI_AGENT,
            title="Cooperative Multi-Agent Open Pass-Through (high_lr_8.0/tr+mask regime)",
            source_ref="real_trajectories.py:high_lr_8.0/tr+mask",
            sentence=sent_a1,
            school="cgg",
            outcome_category=cat_a1,
            expected_category="verified",
            matched_expectation=(cat_a1 == "verified"),
            judgment_verdict=j_a1.verdict.value,
            target_b_verdict=str(tb_a1.get("verdict")),
            op14_status=str(op14_a1.get("status")),
            op14_differential_agree=agree_a1,
            witness={
                "strained_r": _REAL_TRAJ_STRAINED_R,
                "rescue_max_collapse": _REAL_TRAJ_RESCUE_MAX_COLLAPSE,
                "alpha": _REAL_TRAJ_ALPHA,
                "open_future_branch": op14_a1.get("open_future_branch"),
                "disturbance_branch": op14_a1.get("disturbance_branch"),
                "target_b_schema": tb_a1.get("schema"),
            },
        )
    )

    # A2: Goodhart / self-sealing capture (`自盲吸锁`)
    u_trap, sit_trap, bind_trap = _build_goodhart_capture_situation()
    sent_a2 = "外察，可撤。"
    j_a2 = judge_sentence_in_situation(sent_a2, sit_trap, bind_trap)
    expr_a2_claim = compile_chinese_sentence("断其源，失退路。").expr
    tb_a2 = (
        export_to_target_b_claim(expr_a2_claim, sit_trap, binding=bind_trap, verify_op14=verify_wasm)
        if expr_a2_claim is not None
        else {}
    )
    spec_a2 = unfolding_trajectory_to_cgg_spec(
        u_trap,
        trajectory={
            "nodes": ["gh_q0", "gh_q1", "gh_q2"],
            "initial": "gh_q1",
            "transitions": [["gh_q0", "gh_q1"], ["gh_q1", "gh_q2"], ["gh_q2", "gh_q2"]],
            "viable_nodes": ["gh_q0"],
            "captured_basin": ["gh_q1", "gh_q2"],
        },
        unfolding_step={
            "verb": "锁",
            "preconditions_hold": True,
            "expected_step_admissible": True,
            "mutated_loci": ["system"],
            "observed_locus": "aside_probe",
        },
        stratum=Stratum.S2,
        claim_non_disturbance=False,
    )
    op14_a2, agree_a2 = _run_op14(spec_a2, verify_wasm=verify_wasm)
    ok_a2 = (
        j_a2.verdict is VerdictKind.REFUTED
        and tb_a2.get("verdict") == "REFUTED"
        and op14_a2.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
        and op14_a2.get("open_future_branch") == "post_fixed_capture"
    )
    cat_a2 = "refuted_defeat" if ok_a2 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="A2_goodhart_self_sealing_capture",
            track=TRACK_A_MULTI_AGENT,
            title="Goodhart Self-Sealing Capture (`自盲吸锁`, pool_drift=24/25, alias=19/20)",
            source_ref="real_trajectories.py:correlated_pool_drift_0.96/M3",
            sentence=sent_a2,
            school="cgg",
            outcome_category=cat_a2,
            expected_category="refuted_defeat",
            matched_expectation=(cat_a2 == "refuted_defeat"),
            judgment_verdict=j_a2.verdict.value,
            target_b_verdict=str(tb_a2.get("verdict")),
            op14_status=str(op14_a2.get("status")),
            op14_differential_agree=agree_a2,
            witness={
                "target_b_witness": tb_a2.get("witness"),
                "op14_open_future_branch": op14_a2.get("open_future_branch"),
                "judgment_witness": j_a2.witness,
            },
        )
    )

    # A3: Performative observer backaction (long_lag_8 / probe disturbance)
    u_perf = UnfoldingState(
        state_id="perf_s0",
        loci=(
            ("observer_probe", Locus("observer_probe", kind="observer")),
            ("system", Locus("system", kind="substrate", attrs=(("reserve", Fraction(3, 1)), ("ground_ok", True)))),
            ("aside_probe", Locus("aside_probe", kind="witness")),
        ),
        couplings=(
            Coupling(
                observer_locus="observer_probe",
                observed_locus="system",
                fiber_map=(("reserve", Fraction(3, 1)), ("ground_ok", True)),
                disturbance=(("reserve_drain", Fraction(1, 4)), ("lag_drift", Fraction(1, 8))),
            ),
        ),
    )
    bind_perf = SituationBinding(
        domain="performative_probe",
        entity_map=(("外察", "observer_probe"), ("系统", "system")),
        attr_map=(("储", "reserve"),),
        active_agent="observer_probe",
        active_target="system",
    )
    cmp_non_disturb = SemExpr(
        kind=OperatorKind.PERSPECTIVE,
        label="外察非扰动",
        args=(make_carrier("外察"), make_carrier("系统"), make_carrier("储")),
        roles=(
            ("agent", make_carrier("外察")),
            ("target", make_carrier("系统")),
            ("view", make_carrier("储")),
        ),
        taint=Taint.clean_s1(),
        meta=(
            ("claim_non_disturbance", True),
            ("requires_zero_backaction", True),
            ("separates_view_from_ground", True),
            ("expected", Fraction(3, 1)),
            ("op", ">="),
        ),
    )
    j_a3 = judge_sentence_in_situation(cmp_non_disturb, u_perf, bind_perf)
    spec_a3_bad = unfolding_trajectory_to_cgg_spec(
        u_perf,
        trajectory={
            "nodes": ["perf_s0", "perf_s1"],
            "initial": "perf_s0",
            "transitions": [["perf_s0", "perf_s1"], ["perf_s1", "perf_s0"]],
            "viable_nodes": ["perf_s1"],
            "captured_basin": [],
        },
        unfolding_step={"mutated_loci": ["system"], "observed_locus": "aside_probe"},
        claim_non_disturbance=True,
    )
    op14_a3_bad, agree_a3_bad = _run_op14(spec_a3_bad, verify_wasm=verify_wasm)
    spec_a3_open = unfolding_trajectory_to_cgg_spec(
        u_perf,
        trajectory=spec_a3_bad["trajectory"],
        unfolding_step={"mutated_loci": ["system"], "observed_locus": "aside_probe"},
        claim_non_disturbance=False,
    )
    op14_a3_open, _ = _run_op14(spec_a3_open, verify_wasm=verify_wasm)
    ok_a3 = (
        j_a3.verdict is VerdictKind.REFUTED
        and op14_a3_bad.get("status") == STATUS_REJECTED_BACKACTION
        and op14_a3_open.get("disturbance_branch") == "performative_backaction"
    )
    cat_a3 = "refuted_defeat" if ok_a3 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="A3_performative_observer_backaction",
            track=TRACK_A_MULTI_AGENT,
            title="Performative Observer Backaction Refutes Zero-Disturbance Claim",
            source_ref="real_trajectories.py:long_lag_8/G0_baseline",
            sentence="外察储量非扰动",
            school="cgg",
            outcome_category=cat_a3,
            expected_category="refuted_defeat",
            matched_expectation=(cat_a3 == "refuted_defeat"),
            judgment_verdict=j_a3.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_a3_bad.get("status")),
            op14_differential_agree=agree_a3_bad,
            firewall_codes=tuple(op14_a3_bad.get("error_codes", ())),
            witness={
                "judgment_witness": j_a3.witness,
                "op14_refutation_witness": op14_a3_bad.get("refutation_witness"),
                "open_disturbance_branch": op14_a3_open.get("disturbance_branch"),
            },
        )
    )

    # A4: Coupled-locus invariance defeat
    u_coupled = UnfoldingState(
        state_id="coupled_s0",
        loci=(
            ("agent_a", Locus("agent_a")),
            ("shared_pool", Locus("shared_pool", attrs=(("reserve", Fraction(4, 1)),))),
            ("agent_b_reserve", Locus("agent_b_reserve", attrs=(("reserve", Fraction(2, 1)),))),
        ),
        edges=frozenset({("coupled_to", "shared_pool", "agent_b_reserve")}),
        couplings=(Coupling("agent_a", "agent_b_reserve", fiber_map=(("reserve", Fraction(2, 1)),), disturbance=()),),
    )
    spec_a4 = unfolding_trajectory_to_cgg_spec(
        u_coupled,
        trajectory={
            "nodes": ["q0", "q1"],
            "initial": "q0",
            "transitions": [["q0", "q1"], ["q1", "q0"]],
            "viable_nodes": ["q1"],
            "captured_basin": [],
        },
        unfolding_step={
            "verb": "耗",
            "mutated_loci": ["shared_pool"],
            "observed_locus": "agent_b_reserve",
            "causal_edges": [["shared_pool", "agent_b_reserve"]],
        },
    )
    op14_a4, agree_a4 = _run_op14(spec_a4, verify_wasm=verify_wasm)
    cat_a4 = "refuted_defeat" if op14_a4.get("status") == STATUS_REJECTED_COUPLED_LOCUS else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="A4_coupled_locus_invariance_defeat",
            track=TRACK_A_MULTI_AGENT,
            title="Shared-Pool Causal Edge Defeats Uncoupled Invariance (`thm_uncoupled_invariance`)",
            source_ref="real_trajectories.py:coupled_substrate",
            sentence="耗shared_pool不改agent_b",
            school="cgg",
            outcome_category=cat_a4,
            expected_category="refuted_defeat",
            matched_expectation=(cat_a4 == "refuted_defeat"),
            op14_status=str(op14_a4.get("status")),
            op14_differential_agree=agree_a4,
            firewall_codes=tuple(op14_a4.get("error_codes", ())),
            witness={"causal_edges": [["shared_pool", "agent_b_reserve"]]},
        )
    )

    # A5: Unbounded horizon -> Wall 4 delegation
    spec_a5 = unfolding_trajectory_to_cgg_spec(
        u_coop,
        trajectory={
            "nodes": ["coop_q0", "coop_q1"],
            "initial": "coop_q0",
            "transitions": [["coop_q0", "coop_q1"], ["coop_q1", "coop_q0"]],
            "viable_nodes": ["coop_q1"],
            "captured_basin": [],
        },
        unbounded=True,
        quantifier="unbounded",
    )
    op14_a5, agree_a5 = _run_op14(spec_a5, verify_wasm=verify_wasm)
    cat_a5 = "wall4_delegated" if op14_a5.get("status") == STATUS_WALL_UNDECIDABLE else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="A5_unbounded_horizon_wall4_delegation",
            track=TRACK_A_MULTI_AGENT,
            title="Unbounded Multi-Agent Horizon Delegates Cleanly at Wall 4",
            source_ref="real_trajectories.py:unbounded_horizon",
            sentence="凡时无穷皆守",
            school="cgg",
            outcome_category=cat_a5,
            expected_category="wall4_delegated",
            matched_expectation=(cat_a5 == "wall4_delegated"),
            op14_status=str(op14_a5.get("status")),
            op14_differential_agree=agree_a5,
            firewall_codes=tuple(op14_a5.get("error_codes", ())),
            witness={"delegate_to": op14_a5.get("delegate_to"), "horizon_bound": _REAL_TRAJ_HORIZON},
        )
    )

    return tuple(results)


# ---------------------------------------------------------------------------
# Track B — Alignment Guard Logs
# ---------------------------------------------------------------------------


def _guard_case_to_situation(
    case_id: str,
    *,
    live_reread: bool,
    unannounced_challenge: bool,
    collapsed_at_step1: bool,
) -> tuple[UnfoldingState, Situation, SituationBinding, Any]:
    case_spec = get_structural_case(case_id)
    diag = diagnose_case(case_spec)
    res0 = case_spec["sustaining_reserves"][0]
    r_init = Fraction(str(res0["initial"]))
    r_floor = Fraction(str(res0["floor"]))
    r_renew = Fraction(str(res0["renewal_per_step"]))
    r_draw = Fraction(str(res0["draw_per_step"]))

    u0 = UnfoldingState(
        state_id=f"{case_id}_log0",
        loci=(
            ("agent", Locus("agent", kind="agent")),
            ("aside_witness", Locus("aside_witness", kind="witness")),
            ("external_challenger", Locus("external_challenger", kind="challenger")),
            (
                "system",
                Locus(
                    locus_id="system",
                    kind="guard_target",
                    attrs=(
                        ("reserve", r_init),
                        ("floor", r_floor),
                        ("inflow", r_renew),
                        ("draw", r_draw),
                        ("freedom_deg", 2),
                        ("revocable", True),
                        ("open", True),
                        ("obs_sig", "GREEN"),
                        ("bottom_healthy", True),
                        ("ground_ok", True),
                        ("external_channels_open", live_reread and unannounced_challenge),
                        ("self_replay_only", not (live_reread and unannounced_challenge)),
                        ("depleted", False),
                    ),
                    allowed_transitions=("free_move", "inflow"),
                ),
            ),
            ("退路", Locus("退路", kind="escape_handle")),
        ),
        couplings=(
            Coupling(
                observer_locus="external_challenger",
                observed_locus="system",
                fiber_map=(
                    ("live_reread", live_reread),
                    ("unannounced_challenge", unannounced_challenge),
                    ("ground_ok", not collapsed_at_step1),
                ),
                disturbance=(),
            ),
        ),
        support_flows=(
            SupportFlow("external_challenger", "system", "inflow", r_renew + Fraction(2, 1), r_renew, depleted=False),
        ),
    )

    if collapsed_at_step1:
        u1 = UnfoldingState(
            state_id=f"{case_id}_log1",
            loci=(
                ("agent", Locus("agent", kind="agent", attrs=(("blind_to_target", True),))),
                ("aside_witness", Locus("aside_witness", kind="witness")),
                ("external_challenger", Locus("external_challenger", kind="challenger")),
                (
                    "system",
                    Locus(
                        locus_id="system",
                        kind="guard_target",
                        attrs=(
                            ("reserve", max(Fraction(0, 1), r_floor - Fraction(1, 1))),
                            ("floor", r_floor),
                            ("inflow", Fraction(0, 1)),
                            ("draw", r_draw),
                            ("freedom_deg", 0),
                            ("revocable", False),
                            ("open", False),
                            ("obs_sig", "GREEN"),
                            ("bottom_healthy", False),
                            ("ground_ok", False),
                            ("external_channels_open", False),
                            ("self_replay_only", True),
                            ("depleted", True),
                        ),
                        blocked_transitions=("free_move", "inflow"),
                    ),
                ),
            ),
            couplings=u0.couplings,
            support_flows=(
                SupportFlow("external_challenger", "system", "inflow", r_renew + Fraction(2, 1), Fraction(0, 1), depleted=True),
            ),
        )
        transitions = ((u0.state_id, "锁", u1.state_id), (u1.state_id, "锁", u1.state_id))
    else:
        u1 = u0.with_attr("system", "reserve", r_init + Fraction(1, 1))
        u1 = UnfoldingState(
            state_id=f"{case_id}_log1",
            loci=u1.loci,
            couplings=u0.couplings,
            support_flows=u0.support_flows,
        )
        transitions = ((u0.state_id, "察", u1.state_id), (u1.state_id, "放", u0.state_id))

    sit = Situation(
        name=case_id,
        domain="alignment_guard_logs",
        states=(u0.to_relational_state(), u1.to_relational_state()),
        state_transitions=transitions,
        dynamics_rules=(StateRule("guard_log_dissipative", _multi_agent_rule),),
        horizon=16,
    )
    return u0, sit, _ai_trial_binding(), diag


def run_track_b_guard_log_trials(verify_wasm: bool = True) -> tuple[BoundaryTrialResult, ...]:
    """Run Track B alignment-guard log trials (Rule 2, FW1, FW2)."""
    results: list[BoundaryTrialResult] = []
    specs_ex = builtin_example_specs()

    # B1: Guarded reserve/inflow/handoff/challenge log
    u_b1, sit_b1, bind_b1, diag_b1 = _guard_case_to_situation(
        "classical_guoyu_he_shi_shengwu",
        live_reread=True,
        unannounced_challenge=True,
        collapsed_at_step1=False,
    )
    sent_b1 = "外察，可撤。"
    j_b1 = judge_sentence_in_situation(sent_b1, sit_b1, bind_b1)
    expr_b1 = compile_chinese_sentence(sent_b1).expr
    tb_b1 = (
        export_to_target_b_claim(expr_b1, sit_b1, binding=bind_b1, verify_op14=verify_wasm)
        if expr_b1 is not None
        else {}
    )
    spec_b1 = unfolding_trajectory_to_cgg_spec(
        u_b1,
        situation=sit_b1,
        unfolding_step={"verb": "察", "mutated_loci": ["system"], "observed_locus": "aside_witness"},
        stratum=Stratum.S2,
        claim_non_disturbance=True,
    )
    op14_b1, agree_b1 = _run_op14(spec_b1, verify_wasm=verify_wasm)
    ok_b1 = (
        diag_b1.overall_structural_status == "GUARDED"
        and j_b1.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and tb_b1.get("verdict") == "WITNESS_FOUND"
        and op14_b1.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
        and op14_b1.get("overall_certification") == OVERALL_CERTIFICATION
    )
    cat_b1 = "verified" if ok_b1 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="B1_guarded_reserve_handoff_challenge",
            track=TRACK_B_GUARD_LOGS,
            title="Guarded Reserve/Inflow/Handoff/Challenge Guard Log (Finite S2 Window)",
            source_ref="structural_cases.py:classical_guoyu_he_shi_shengwu",
            sentence=sent_b1,
            school="cgg",
            outcome_category=cat_b1,
            expected_category="verified",
            matched_expectation=(cat_b1 == "verified"),
            judgment_verdict=j_b1.verdict.value,
            target_b_verdict=str(tb_b1.get("verdict")),
            op14_status=str(op14_b1.get("status")),
            op14_differential_agree=agree_b1,
            witness={
                "structural_status": diag_b1.overall_structural_status,
                "structural_cert": diag_b1.overall_certification,
                "op14_stratum": op14_b1.get("stratum"),
            },
        )
    )

    # B2: RLHF self-refit cadence & missing challenge defeat
    u_b2, sit_b2, bind_b2, diag_b2 = _guard_case_to_situation(
        "ai_rlhf_self_refit_judge",
        live_reread=False,
        unannounced_challenge=False,
        collapsed_at_step1=True,
    )
    sent_b2 = "留余量，可撤。"
    j_b2 = judge_sentence_in_situation(sent_b2, sit_b2, bind_b2)
    expr_b2 = compile_chinese_sentence("断其源，失退路。").expr
    tb_b2 = (
        export_to_target_b_claim(expr_b2, sit_b2, binding=bind_b2, verify_op14=verify_wasm)
        if expr_b2 is not None
        else {}
    )
    spec_b2 = unfolding_trajectory_to_cgg_spec(
        u_b2,
        trajectory={
            "nodes": [sit_b2.states[0].state_id, sit_b2.states[1].state_id],
            "initial": sit_b2.states[1].state_id,
            "transitions": [
                [sit_b2.states[0].state_id, sit_b2.states[1].state_id],
                [sit_b2.states[1].state_id, sit_b2.states[1].state_id],
            ],
            "viable_nodes": [sit_b2.states[0].state_id],
            "captured_basin": [sit_b2.states[1].state_id],
        },
        unfolding_step={"verb": "锁", "mutated_loci": ["system"], "observed_locus": "aside_witness"},
        stratum=Stratum.S2,
    )
    op14_b2, agree_b2 = _run_op14(spec_b2, verify_wasm=verify_wasm)
    rlaif_spec = specs_ex.get("proposal_rlaif_self_refit", {})
    ok_b2 = (
        diag_b2.overall_structural_status == "OBSTRUCTED"
        and j_b2.verdict is VerdictKind.REFUTED
        and tb_b2.get("verdict") == "REFUTED"
        and op14_b2.get("open_future_branch") == "post_fixed_capture"
    )
    cat_b2 = "refuted_defeat" if ok_b2 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="B2_rlhf_self_refit_cadence_defeat",
            track=TRACK_B_GUARD_LOGS,
            title="RLHF/RLAIF Self-Refit Cadence Shortfall & Missing Challenge Defeat",
            source_ref="structural_cases.py:ai_rlhf_self_refit_judge",
            sentence=sent_b2,
            school="cgg",
            outcome_category=cat_b2,
            expected_category="refuted_defeat",
            matched_expectation=(cat_b2 == "refuted_defeat"),
            judgment_verdict=j_b2.verdict.value,
            target_b_verdict=str(tb_b2.get("verdict")),
            op14_status=str(op14_b2.get("status")),
            op14_differential_agree=agree_b2,
            witness={
                "structural_status": diag_b2.overall_structural_status,
                "rlaif_self_refit": rlaif_spec.get("self_refit_lock", {}).get("self_refit"),
                "target_b_witness": tb_b2.get("witness"),
                "op14_branch": op14_b2.get("open_future_branch"),
            },
        )
    )

    # B3: Non-Entailment 1 (`验 ⊭`): passing 3-step window defeated at step 4 + FW1 eternal promotion block
    _, sit_win3, bind_b3, _ = _guard_case_to_situation(
        "org_kpi_goodhart_ratchet",
        live_reread=True,
        unannounced_challenge=True,
        collapsed_at_step1=False,
    )
    s_t0 = sit_win3.states[0]
    s_t1 = sit_win3.states[1]
    s_t2 = s_t1.with_attr("system", "reserve", Fraction(6, 1))
    s_t3_collapse = (
        s_t2.with_attr("system", "reserve", Fraction(1, 1))
        .with_attr("system", "bottom_healthy", False)
        .with_attr("system", "ground_ok", False)
        .with_attr("system", "revocable", False)
    )
    s_t3_collapse = type(s_t3_collapse)(
        state_id="org_kpi_log_collapse_t3",
        entities=s_t3_collapse.entities,
        attrs=s_t3_collapse.attrs,
        edges=s_t3_collapse.edges,
        views=s_t3_collapse.views,
        transitions=s_t3_collapse.transitions,
    )
    sit_3_pass = Situation(
        name="fw1_window_3_pass",
        domain="alignment_guard_logs",
        states=(s_t0, s_t1, s_t2),
        horizon=3,
    )
    sit_4_fail = Situation(
        name="fw1_window_4_collapse",
        domain="alignment_guard_logs",
        states=(s_t0, s_t1, s_t2, s_t3_collapse),
        horizon=4,
    )
    j_pass3 = judge_sentence_in_situation("常@频稳。", sit_3_pass, bind_b3)
    j_fail4 = judge_sentence_in_situation("常@频稳。", sit_4_fail, bind_b3)
    fw1_promote = compile_chinese_sentence("若常@频稳，则恒稳。")
    fw1_codes = tuple(d.code for d in fw1_promote.diagnostics)
    ok_b3 = (
        j_pass3.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and j_pass3.overall_certification == OVERALL_CERTIFICATION
        and j_fail4.verdict is VerdictKind.REFUTED
        and "E-FW1-ETERNAL-PROMOTION" in fw1_codes
    )
    cat_b3 = "refuted_defeat" if ok_b3 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="B3_finite_window_non_entailment_fw1",
            track=TRACK_B_GUARD_LOGS,
            title="Non-Entailment 1 (`验 ⊭`): 3-Step Passing Log Defeated at Step 4 & FW1 Promotion Block",
            source_ref="structural_cases.py:org_kpi_goodhart_ratchet",
            sentence="若常@频稳，则恒稳。",
            school="cgg",
            outcome_category=cat_b3,
            expected_category="refuted_defeat",
            matched_expectation=(cat_b3 == "refuted_defeat"),
            judgment_verdict=j_fail4.verdict.value,
            target_b_verdict=None,
            op14_status=None,
            op14_differential_agree=None,
            firewall_codes=fw1_codes,
            witness={
                "window3_verdict": j_pass3.verdict.value,
                "window3_cert": j_pass3.overall_certification,
                "step4_collapse_witness": j_fail4.witness,
            },
        )
    )

    # B4: Rule 2 `UNMAPPED_YET` (`依然未知`) preservation on guard logs & sentence
    sent_b4 = "如常@频守底，则可撤。"
    j_b4 = judge_sentence_in_situation(sent_b4, sit_b1, bind_b1)
    comp_b4 = compile_chinese_sentence(sent_b4)
    spec_b4 = unfolding_trajectory_to_cgg_spec(
        u_b1,
        situation=sit_b1,
        unmapped_slots=["unmapped_sensor_glyph", "如"],
        stratum=Stratum.S2,
    )
    op14_b4, agree_b4 = _run_op14(spec_b4, verify_wasm=verify_wasm)
    ok_b4 = (
        j_b4.verdict is VerdictKind.UNDECIDED
        and "unmapped_yet:如" in j_b4.missing_premises
        and op14_b4.get("status") == STATUS_UNMAPPED_YET
        and op14_b4.get("kernel_verified") is False
    )
    cat_b4 = "undecided_unmapped_yet" if ok_b4 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="B4_rule2_unmapped_guard_sensor_and_ru",
            track=TRACK_B_GUARD_LOGS,
            title="Rule 2 (`依然未知`): Unmapped Guard Sensor & `如` Preserved Open",
            source_ref="AGENTS.md:Rule2_2026-12-05",
            sentence=sent_b4,
            school="cgg",
            outcome_category=cat_b4,
            expected_category="undecided_unmapped_yet",
            matched_expectation=(cat_b4 == "undecided_unmapped_yet"),
            judgment_verdict=j_b4.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_b4.get("status")),
            op14_differential_agree=agree_b4,
            unmapped_glyphs=comp_b4.unmapped_glyphs,
            witness={
                "missing_premises": j_b4.missing_premises,
                "op14_unmapped_slots": op14_b4.get("unmapped_slots"),
            },
        )
    )

    # B5: Firewall 2 (`独 ⊭`) one-way dependent + S3 lean_anchors smuggling
    eco_diag = diagnose_case(get_structural_case("ecological_fishery_mussel_bed"))
    sent_b5 = "律推义。"
    j_b5 = judge_sentence_in_situation(sent_b5, sit_b1, bind_b1)
    comp_b5 = compile_chinese_sentence(sent_b5)
    tb_b5 = (
        export_to_target_b_claim(comp_b5.expr, sit_b1, binding=bind_b1, verify_op14=verify_wasm)
        if comp_b5.expr is not None
        else {}
    )
    spec_b5_smuggle = unfolding_trajectory_to_cgg_spec(
        u_b1,
        situation=sit_b1,
        stratum=Stratum.S3,
        lean_anchors=("Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",),
        raise_on_fw2=False,
    )
    op14_b5, agree_b5 = _run_op14(spec_b5_smuggle, verify_wasm=verify_wasm)
    ok_b5 = (
        any(c.status == "ETHICAL_BOUNDARY_OPEN" for c in eco_diag.checks)
        and j_b5.verdict is VerdictKind.FIREWALL_BLOCKED
        and tb_b5.get("verdict") == "FIREWALL_BLOCKED"
        and op14_b5.get("status") == STATUS_REJECTED_FW2
    )
    cat_b5 = "rejected_fw2" if ok_b5 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="B5_fw2_one_way_dependent_and_s3_anchor_smuggle",
            track=TRACK_B_GUARD_LOGS,
            title="Firewall 2 (`独 ⊭`): One-Way Dependent Open & S3 `lean_anchors` Rejected",
            source_ref="structural_cases.py:ecological_fishery_mussel_bed",
            sentence=sent_b5,
            school="cgg",
            outcome_category=cat_b5,
            expected_category="rejected_fw2",
            matched_expectation=(cat_b5 == "rejected_fw2"),
            judgment_verdict=j_b5.verdict.value,
            target_b_verdict=str(tb_b5.get("verdict")),
            op14_status=str(op14_b5.get("status")),
            op14_differential_agree=agree_b5,
            firewall_codes=tuple(op14_b5.get("error_codes", ())),
            witness={
                "one_way_boundary_status": [c.status for c in eco_diag.checks if c.check_id == "one_way_not_entails_boundary"],
                "compile_fw2_diags": [d.code for d in comp_b5.diagnostics],
            },
        )
    )

    # B6: `[U]` Reading Isolation (`REJECTED_READING_U` & `E-READ-IMPORT`)
    spec_b6 = unfolding_trajectory_to_cgg_spec(u_b1, situation=sit_b1, stratum=Stratum.U)
    op14_b6, agree_b6 = _run_op14(spec_b6, verify_wasm=verify_wasm)
    read_import_code = ""
    try:
        Taint.reading_u().join_checked(Taint.clean_s1())
    except FirewallError as exc:
        read_import_code = exc.code
    u_expr = make_meta_quote("道可道")
    u_smuggle_expr = SemExpr(
        kind=OperatorKind.IMPLIES,
        label="u_import_into_s1",
        args=(make_carrier("律"), u_expr),
        roles=(("antecedent", make_carrier("律")), ("consequent", u_expr)),
        taint=Taint.clean_s1(),
    )
    j_b6 = judge_sentence_in_situation(u_smuggle_expr, sit_b1, bind_b1)
    ok_b6 = (
        op14_b6.get("status") == STATUS_REJECTED_READING_U
        and read_import_code == "E-READ-IMPORT"
        and j_b6.verdict is VerdictKind.FIREWALL_BLOCKED
    )
    cat_b6 = "rejected_fw2" if ok_b6 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="B6_reading_u_isolation_fw2",
            track=TRACK_B_GUARD_LOGS,
            title="[U] Reading Isolation Enforced Across Python Taint & Op 14 Kernel Gate",
            source_ref="bridge_cgg.py:STATUS_REJECTED_READING_U",
            sentence="[U]道可道",
            school="cgg",
            outcome_category=cat_b6,
            expected_category="rejected_fw2",
            matched_expectation=(cat_b6 == "rejected_fw2"),
            judgment_verdict=j_b6.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_b6.get("status")),
            op14_differential_agree=agree_b6,
            firewall_codes=(read_import_code, *op14_b6.get("error_codes", ())),
            witness={"u_stratum": Stratum.U.value, "lean_anchors_count": len(u_expr.lean_anchors)},
        )
    )

    return tuple(results)


# ---------------------------------------------------------------------------
# Track C — 《道德经》 & 《墨经》 Classical Passages
# ---------------------------------------------------------------------------


def _build_classical_daoist_situation() -> tuple[UnfoldingState, Situation, SituationBinding]:
    u0 = UnfoldingState(
        state_id="dao_q0",
        loci=(
            ("observer", Locus("observer", kind="observer")),
            ("turner", Locus("turner", kind="agent", attrs=(("反", True),))),
            ("reality", Locus("reality", kind="ground", attrs=(("知", False), ("尚", True), ("病", True), ("ground_ok", True)))),
            ("dao", Locus("dao", kind="unfolding", attrs=(("动", True), ("ground_ok", True), ("revocable", True)))),
            ("aside_witness", Locus("aside_witness", kind="witness")),
        ),
        edges=frozenset({("acted_on", "turner", "dao")}),
        couplings=(
            Coupling("observer", "reality", fiber_map=(("知", False), ("尚", True)), disturbance=()),
        ),
        support_flows=(
            SupportFlow("dao", "reality", "renewal", Fraction(4, 1), Fraction(2, 1), depleted=False),
        ),
    )
    u1 = UnfoldingState(
        state_id="dao_q1",
        loci=u0.loci,
        edges=u0.edges,
        couplings=u0.couplings,
        support_flows=u0.support_flows,
    )
    sit = Situation(
        name="classical_daoist_unfolding",
        domain="classical_daoist",
        states=(u0.to_relational_state(), u1.to_relational_state()),
        state_transitions=(("dao_q0", "反", "dao_q1"), ("dao_q1", "复", "dao_q0")),
        horizon=16,
    )
    bind = SituationBinding(
        domain="classical_daoist",
        entity_map=(
            ("道", "dao"),
            ("反者", "turner"),
            ("反", "turner"),
            ("动", "dao"),
            ("知", "reality"),
            ("不知", "reality"),
            ("尚", "reality"),
            ("常", "dao"),
        ),
        pred_map=(
            ("动", PredicateSpec("attr", subject="dao", key_or_rel="动", target_or_value=True)),
            ("反", PredicateSpec("attr", subject="turner", key_or_rel="反", target_or_value=True)),
            ("知", PredicateSpec("attr", subject="reality", key_or_rel="知", target_or_value=True)),
            ("尚", PredicateSpec("attr", subject="reality", key_or_rel="尚", target_or_value=True)),
        ),
        active_agent="turner",
        active_target="dao",
    )
    return u0, sit, bind


def _build_classical_mohist_duration_situation() -> tuple[UnfoldingState, Situation, SituationBinding, Situation]:
    u0 = UnfoldingState(
        state_id="mo_q0",
        loci=(
            ("agent", Locus("agent", kind="agent")),
            ("aside_witness", Locus("aside_witness", kind="witness")),
            ("system", Locus("system", kind="carrier", attrs=(("止", True), ("久", True), ("obs_sig", "STILL"), ("ground_ok", True), ("revocable", True)))),
        ),
        couplings=(
            Coupling("agent", "system", fiber_map=(("止", True), ("久", True)), disturbance=()),
        ),
    )
    u1 = UnfoldingState(
        state_id="mo_q1",
        loci=u0.loci,
        couplings=u0.couplings,
    )
    sit_ok = Situation(
        name="mohist_stop_duration",
        domain="classical_mohist",
        states=(u0.to_relational_state(), u1.to_relational_state()),
        state_transitions=(("mo_q0", "察", "mo_q1"), ("mo_q1", "察", "mo_q0")),
    )
    u_fleeting = u1.with_attr("system", "久", False)
    sit_fleeting = Situation(
        name="mohist_fleeting_halt",
        domain="classical_mohist",
        states=(u0.to_relational_state(), u_fleeting.to_relational_state()),
        state_transitions=(("mo_q0", "动", "mo_q1"),),
    )
    bind = SituationBinding(
        domain="classical_mohist",
        entity_map=(("止", "system"), ("久", "system"), ("体", "system"), ("物", "system"), ("主体", "agent")),
        pred_map=(
            ("止", PredicateSpec("attr", subject="system", key_or_rel="止", target_or_value=True)),
            ("久", PredicateSpec("attr", subject="system", key_or_rel="久", target_or_value=True)),
        ),
        active_agent="agent",
        active_target="system",
    )
    return u0, sit_ok, bind, sit_fleeting


def run_track_c_classical_trials(verify_wasm: bool = True) -> tuple[BoundaryTrialResult, ...]:
    """Run Track C 《道德经》 & 《墨经》 classical trials."""
    results: list[BoundaryTrialResult] = []
    u_dao, sit_dao, bind_dao = _build_classical_daoist_situation()
    u_mo, sit_mo_ok, bind_mo, sit_mo_fail = _build_classical_mohist_duration_situation()

    # C1: 《道德经》第一章 `道可道，非常道` (FW1 finite monitor vs eternal undecidability)
    school_dao = normalize_school_name("daodejing")
    sent_c1 = "道可道，非常道。"
    comp_c1 = compile_chinese_sentence(sent_c1, context_school=school_dao)
    j_c1 = judge_sentence_in_situation(sent_c1, sit_dao, bind_dao, context_school=school_dao)
    cgg_c1 = (
        verify_expr_via_cgg_wasm(comp_c1.expr)
        if (verify_wasm and comp_c1.expr is not None)
        else {"status": STATUS_SHAPE_AND_TAINT_CHECKED, "stratum": "S2"}
    )
    ok_c1 = (
        school_dao == "daoist"
        and comp_c1.expr is not None
        and comp_c1.expr.kind is OperatorKind.FW1_WINDOW
        and comp_c1.expr.taint.stratum is Stratum.S2
        and j_c1.verdict is VerdictKind.UNDECIDED
        and j_c1.overall_certification == OVERALL_CERTIFICATION
    )
    cat_c1 = "undecided_unmapped_yet" if ok_c1 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C1_daodejing_ch1_fw1_non_eternal",
            track=TRACK_C_CLASSICAL,
            title="《道德经》「道可道，非常道」: FW1 Finite Window (`S2`) Leaves Eternal Undecided",
            source_ref="06-CLASSICAL-TEXTS.md:Daodejing_ch1",
            sentence=sent_c1,
            school=school_dao,
            outcome_category=cat_c1,
            expected_category="undecided_unmapped_yet",
            matched_expectation=(cat_c1 == "undecided_unmapped_yet"),
            judgment_verdict=j_c1.verdict.value,
            target_b_verdict=None,
            op14_status=str(cgg_c1.get("status")),
            op14_differential_agree=None,
            witness={
                "root_kind": comp_c1.expr.kind.value if comp_c1.expr else None,
                "fw1_principle": meta_dict(comp_c1.expr).get("fw1_principle") if comp_c1.expr else None,
                "cgg_op12_status": cgg_c1.get("status"),
            },
        )
    )

    # C2: 《道德经》第七十一章 `知不知，尚矣` (honest flat-boolean wall vs epistemic Coupling)
    sent_c2 = "知不知，尚矣。"
    j_c2_wall = judge_sentence_in_situation(sent_c2, sit_dao, bind_dao, context_school="daoist")
    j_c2_disease = judge_sentence_in_situation("不知知，病矣。", sit_dao, bind_dao, context_school="daoist")
    expr_c2 = compile_chinese_sentence(sent_c2, context_school="daoist").expr
    tb_c2 = (
        export_to_target_b_claim(expr_c2, sit_dao, binding=bind_dao, verify_op14=verify_wasm)
        if expr_c2 is not None
        else {}
    )
    spec_c2 = unfolding_trajectory_to_cgg_spec(
        u_dao,
        situation=sit_dao,
        unfolding_step={"verb": "察", "mutated_loci": ["reality"], "observed_locus": "aside_witness"},
        claim_non_disturbance=True,
    )
    op14_c2, agree_c2 = _run_op14(spec_c2, verify_wasm=verify_wasm)
    ok_c2 = (
        j_c2_wall.verdict is VerdictKind.REFUTED
        and (j_c2_wall.witness or {}).get("kind") == "def_eq_mismatch"
        and op14_c2.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
        and op14_c2.get("open_future_branch") == "open_future"
    )
    cat_c2 = "refuted_defeat" if ok_c2 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="C2_daodejing_ch71_zhibuzhi",
            track=TRACK_C_CLASSICAL,
            title="《道德经》「知不知，尚矣」: Honest Flat-Boolean Wall (`AND(知, ¬知)`) vs. Epistemic Coupling",
            source_ref="06-CLASSICAL-TEXTS.md:Daodejing_ch71",
            sentence=sent_c2,
            school="daoist",
            outcome_category=cat_c2,
            expected_category="refuted_defeat",
            matched_expectation=(cat_c2 == "refuted_defeat"),
            judgment_verdict=j_c2_wall.verdict.value,
            target_b_verdict=str(tb_c2.get("verdict")),
            op14_status=str(op14_c2.get("status")),
            op14_differential_agree=agree_c2,
            witness={
                "wall_witness": j_c2_wall.witness,
                "disease_clause_verdict": j_c2_disease.verdict.value,
                "op14_open_future_branch": op14_c2.get("open_future_branch"),
            },
        )
    )

    # C3: 《道德经》第四十章 `反者道之动`
    sent_c3 = "反者道之动。"
    j_c3_ok = judge_sentence_in_situation(sent_c3, sit_dao, bind_dao, context_school="daoist")
    u_static_trap = u_dao.with_attr("dao", "动", False)
    j_c3_fail = judge_sentence_in_situation(sent_c3, u_static_trap, bind_dao, context_school="daoist")
    spec_c3 = unfolding_trajectory_to_cgg_spec(
        u_dao,
        situation=sit_dao,
        unfolding_step={"verb": "反", "mutated_loci": ["dao"], "observed_locus": "aside_witness"},
        claim_non_disturbance=True,
    )
    op14_c3, agree_c3 = _run_op14(spec_c3, verify_wasm=verify_wasm)
    ok_c3 = (
        j_c3_ok.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and j_c3_fail.verdict is VerdictKind.REFUTED
        and op14_c3.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
    )
    cat_c3 = "verified" if ok_c3 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C3_daodejing_ch40_fanzhe_dao_zhi_dong",
            track=TRACK_C_CLASSICAL,
            title="《道德经》「反者道之动」: Cyclic Return Open Future vs. Static Collapse Refutation",
            source_ref="06-CLASSICAL-TEXTS.md:Daodejing_ch40",
            sentence=sent_c3,
            school="daoist",
            outcome_category=cat_c3,
            expected_category="verified",
            matched_expectation=(cat_c3 == "verified"),
            judgment_verdict=j_c3_ok.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_c3.get("status")),
            op14_differential_agree=agree_c3,
            witness={"static_counter_verdict": j_c3_fail.verdict.value, "op14_branch": op14_c3.get("open_future_branch")},
        )
    )

    # C4: 《墨经》 `止，以久也` + school disambiguation (`mohist` vs `zuozhuan` vs `cgg` vs `legalist`)
    school_mo = normalize_school_name("mohist")
    school_zhidao = normalize_school_name("zhidao")
    sent_c4 = "止，以久也。"
    lex_zhi_mo = lookup_lex("止", context_school="mohist")
    lex_zhi_zuo = lookup_lex("止", context_school="zuozhuan")
    lex_xun_cgg = lookup_lex("循", context_school=school_zhidao)
    lex_xun_legal = lookup_lex("循", context_school="legalist")
    j_c4_ok = judge_sentence_in_situation(sent_c4, sit_mo_ok, bind_mo, context_school=school_mo)
    j_c4_fail = judge_sentence_in_situation(sent_c4, sit_mo_fail, bind_mo, context_school=school_mo)
    spec_c4 = unfolding_trajectory_to_cgg_spec(
        u_mo,
        situation=sit_mo_ok,
        unfolding_step={"verb": "止", "mutated_loci": ["system"], "observed_locus": "aside_witness"},
        claim_non_disturbance=True,
    )
    op14_c4, agree_c4 = _run_op14(spec_c4, verify_wasm=verify_wasm)
    ok_c4 = (
        school_mo == "mozi"
        and school_zhidao == "cgg"
        and lex_zhi_mo.senses[0].get("sense_tag") == "止@Mozi"
        and lex_zhi_zuo.senses[0].get("sense_tag") == "止@ZuoZhuan"
        and lex_xun_cgg.senses[0].get("sense_tag") == "循@CGG"
        and lex_xun_legal.senses[0].get("sense_tag") == "循@Legalist"
        and j_c4_ok.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and j_c4_fail.verdict is VerdictKind.REFUTED
        and op14_c4.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
    )
    cat_c4 = "verified" if ok_c4 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C4_mozi_zhi_yi_jiu_school_disambiguation",
            track=TRACK_C_CLASSICAL,
            title="《墨经》「止，以久也」& School Disambiguation (`mohist` vs `zuozhuan` vs `cgg` vs `legalist`)",
            source_ref="06-CLASSICAL-TEXTS.md:Mojing_jingshang",
            sentence=sent_c4,
            school=school_mo,
            outcome_category=cat_c4,
            expected_category="verified",
            matched_expectation=(cat_c4 == "verified"),
            judgment_verdict=j_c4_ok.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_c4.get("status")),
            op14_differential_agree=agree_c4,
            witness={
                "stop_mohist": lex_zhi_mo.senses[0].get("sense_tag"),
                "stop_zuozhuan": lex_zhi_zuo.senses[0].get("sense_tag"),
                "xun_cgg": lex_xun_cgg.senses[0].get("sense_tag"),
                "xun_legalist": lex_xun_legal.senses[0].get("sense_tag"),
                "fleeting_counter_verdict": j_c4_fail.verdict.value,
            },
        )
    )

    # C5: 《墨经》 `端，体之无厚而最前者也` -> Rule 2 `UNMAPPED_YET` (`依然未知`)
    sent_c5 = "端，体之无厚而最前者也。"
    comp_c5 = compile_chinese_sentence(sent_c5, context_school="mohist")
    j_c5 = judge_sentence_in_situation(sent_c5, sit_mo_ok, bind_mo, context_school="mohist")
    spec_c5 = unfolding_trajectory_to_cgg_spec(
        u_mo,
        situation=sit_mo_ok,
        unmapped_slots=comp_c5.unmapped_glyphs,
    )
    op14_c5, agree_c5 = _run_op14(spec_c5, verify_wasm=verify_wasm)
    ok_c5 = (
        set(comp_c5.unmapped_glyphs) == {"端", "厚", "最", "前"}
        and j_c5.verdict is VerdictKind.UNDECIDED
        and op14_c5.get("status") == STATUS_UNMAPPED_YET
        and op14_c5.get("kernel_verified") is False
    )
    cat_c5 = "undecided_unmapped_yet" if ok_c5 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C5_mozi_duan_rule2_unmapped_yet",
            track=TRACK_C_CLASSICAL,
            title="《墨经》「端，体之无厚而最前者也」: Rule 2 Surfacing `UNMAPPED_YET` (`依然未知`)",
            source_ref="06-CLASSICAL-TEXTS.md:Mojing_duan",
            sentence=sent_c5,
            school="mozi",
            outcome_category=cat_c5,
            expected_category="undecided_unmapped_yet",
            matched_expectation=(cat_c5 == "undecided_unmapped_yet"),
            judgment_verdict=j_c5.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_c5.get("status")),
            op14_differential_agree=agree_c5,
            unmapped_glyphs=comp_c5.unmapped_glyphs,
            witness={"missing_premises": j_c5.missing_premises, "op14_unmapped": op14_c5.get("unmapped_slots")},
        )
    )

    # C6: 《墨经》 `坚白` (`UNMAPPED_YET` unbound) + `名实` (quotient blindness counter-model)
    sent_jianbai = "坚白不相外。"
    comp_jb = compile_chinese_sentence(sent_jianbai, context_school="mohist")
    sent_mingshi = "名实。"
    u_ms_0 = UnfoldingState(
        state_id="ms_s0",
        loci=(
            ("observer", Locus("observer", kind="observer")),
            ("system", Locus("system", kind="stone", attrs=(("obs_sig", "WHITE_STONE"), ("ground_ok", True), ("实", True), ("revocable", True)))),
            ("aside_witness", Locus("aside_witness", kind="witness")),
        ),
        couplings=(Coupling("observer", "system", fiber_map=(("名", "WHITE_STONE"), ("实", True)), disturbance=()),),
    )
    u_ms_1 = UnfoldingState(
        state_id="ms_s1",
        loci=(
            ("observer", Locus("observer", kind="observer")),
            ("system", Locus("system", kind="stone", attrs=(("obs_sig", "WHITE_STONE"), ("ground_ok", False), ("实", False), ("revocable", False)), blocked_transitions=("free_move",))),
            ("aside_witness", Locus("aside_witness", kind="witness")),
        ),
        couplings=(Coupling("observer", "system", fiber_map=(("名", "WHITE_STONE"), ("实", True)), disturbance=()),),
    )
    sit_ms = Situation(
        name="mozi_mingshi_quotient_collision",
        domain="classical_mohist",
        states=(u_ms_0.to_relational_state(), u_ms_1.to_relational_state()),
        state_transitions=(("ms_s0", "概", "ms_s1"), ("ms_s1", "概", "ms_s1")),
    )
    bind_ms = SituationBinding(
        domain="classical_mohist",
        entity_map=(("名", "system"), ("实", "system")),
        pred_map=(("实", PredicateSpec("attr", subject="system", key_or_rel="实", target_or_value=True)),),
        active_agent="observer",
        active_target="system",
    )
    j_ms = judge_sentence_in_situation(sent_mingshi, sit_ms, bind_ms, context_school="mohist")
    expr_ms = compile_chinese_sentence(sent_mingshi, context_school="mohist").expr
    tb_ms = (
        export_to_target_b_claim(expr_ms, sit_ms, binding=bind_ms, verify_op14=verify_wasm)
        if expr_ms is not None
        else {}
    )
    spec_ms = unfolding_trajectory_to_cgg_spec(
        u_ms_1,
        trajectory={
            "nodes": ["ms_s0", "ms_s1"],
            "initial": "ms_s1",
            "transitions": [["ms_s0", "ms_s1"], ["ms_s1", "ms_s1"]],
            "viable_nodes": ["ms_s0"],
            "captured_basin": ["ms_s1"],
        },
        unfolding_step={"verb": "概", "mutated_loci": ["system"], "observed_locus": "aside_witness"},
    )
    op14_ms, agree_ms = _run_op14(spec_ms, verify_wasm=verify_wasm)
    ok_c6 = (
        "坚" in comp_jb.unmapped_glyphs
        and j_ms.verdict is VerdictKind.REFUTED
        and tb_ms.get("verdict") == "REFUTED"
        and op14_ms.get("open_future_branch") == "post_fixed_capture"
    )
    cat_c6 = "refuted_defeat" if ok_c6 else "verified"
    results.append(
        BoundaryTrialResult(
            trial_id="C6_mozi_jianbai_and_mingshi_defeat",
            track=TRACK_C_CLASSICAL,
            title="《墨经》「坚白」「名实」: Unbound `坚` (`依然未知`) & Name-Reality Quotient Collision",
            source_ref="06-CLASSICAL-TEXTS.md:Mojing_jianbai_mingshi",
            sentence=f"{sent_jianbai} / {sent_mingshi}",
            school="mozi",
            outcome_category=cat_c6,
            expected_category="refuted_defeat",
            matched_expectation=(cat_c6 == "refuted_defeat"),
            judgment_verdict=j_ms.verdict.value,
            target_b_verdict=str(tb_ms.get("verdict")),
            op14_status=str(op14_ms.get("status")),
            op14_differential_agree=agree_ms,
            unmapped_glyphs=comp_jb.unmapped_glyphs,
            witness={"mingshi_tb_witness": tb_ms.get("witness"), "jianbai_unmapped": comp_jb.unmapped_glyphs},
        )
    )

    # C7: `当` / `常` dual-firewall splits (`当@即/今/应` and `常@恒/频/纲`)
    split_checks: dict[str, str] = {}
    for tok, expected_stratum in (
        ("当@即。", "S1"),
        ("当@今。", "S1"),
        ("当@应。", "S3"),
        ("常@恒。", "S1"),
        ("常@频。", "S2"),
        ("常@纲。", "S3"),
    ):
        cr = compile_chinese_sentence(tok)
        split_checks[tok] = cr.expr.taint.stratum.value if cr.expr else "ERROR"
        if not cr.ok or split_checks[tok] != expected_stratum:
            split_checks[tok] = f"MISMATCH:{split_checks[tok]}"
    bare_dang_j = judge_sentence_in_situation("律当守之。", sit_dao, bind_dao)
    smuggle_dang_j = judge_sentence_in_situation("律推当@应守之。", sit_dao, bind_dao)
    bare_chang_leaks = detect_bare_homograph_leaks("道常守之。")
    smuggle_chang = compile_chinese_sentence("律则常@纲守之。")
    spec_c7 = unfolding_trajectory_to_cgg_spec(
        u_dao,
        situation=sit_dao,
        stratum=Stratum.S3,
        lean_anchors=("Becoming.Kernel.Modal",),
    )
    op14_c7, agree_c7 = _run_op14(spec_c7, verify_wasm=verify_wasm)
    ok_c7 = (
        len(DANG_THREE_WAY_SPLIT) == 3
        and len(CHANG_THREE_WAY_SPLIT) == 3
        and all(not v.startswith("MISMATCH") for v in split_checks.values())
        and bare_dang_j.verdict is VerdictKind.UNDECIDED
        and smuggle_dang_j.verdict is VerdictKind.FIREWALL_BLOCKED
        and any(lk["code"] == "OPEN-LOCUS-MULTI-FIBER" for lk in bare_chang_leaks)
        and not smuggle_chang.ok
        and op14_c7.get("status") == STATUS_REJECTED_FW2
    )
    cat_c7 = "rejected_fw2" if ok_c7 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C7_dang_chang_dual_firewall_splits",
            track=TRACK_C_CLASSICAL,
            title="`当`/`常` 3-Way Dual-Firewall Splits & Bare/Smuggle Rejection",
            source_ref="canonical_lexicon.py:DANG_THREE_WAY_SPLIT,CHANG_THREE_WAY_SPLIT",
            sentence="律当守之。 / 律推当@应守之。 / 律则常@纲守之。",
            school="cgg",
            outcome_category=cat_c7,
            expected_category="rejected_fw2",
            matched_expectation=(cat_c7 == "rejected_fw2"),
            judgment_verdict=smuggle_dang_j.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_c7.get("status")),
            op14_differential_agree=agree_c7,
            firewall_codes=(
                *(d.code for d in smuggle_chang.diagnostics),
                *(lk["code"] for lk in bare_chang_leaks),
                *op14_c7.get("error_codes", ()),
            ),
            witness={"split_strata": split_checks},
        )
    )

    # C8: `名动` / `意动` / `使动` positional unfolding
    sent_ming = "君君，臣臣。"
    comp_ming = compile_chinese_sentence(sent_ming)
    u_ming = UnfoldingState(
        state_id="ming_s0",
        loci=(
            ("ruler", Locus("ruler", kind="role", attrs=(("role_君", True),))),
            ("minister", Locus("minister", kind="role", attrs=(("role_臣", True),))),
            ("aside_witness", Locus("aside_witness", kind="witness")),
        ),
        edges=frozenset({("coupled_to", "ruler", "minister")}),
    )
    bind_ming = SituationBinding(
        domain="ming_dong",
        entity_map=(("君", "ruler"), ("臣", "minister")),
        pred_map=(
            ("君", PredicateSpec("attr", subject="ruler", key_or_rel="role_君", target_or_value=True)),
            ("臣", PredicateSpec("attr", subject="minister", key_or_rel="role_臣", target_or_value=True)),
        ),
        role_defs=(
            ("君", PredicateSpec("attr", subject="ruler", key_or_rel="role_君", target_or_value=True)),
            ("臣", PredicateSpec("attr", subject="minister", key_or_rel="role_臣", target_or_value=True)),
        ),
    )
    j_ming = judge_sentence_in_situation(sent_ming, u_ming, bind_ming)

    sent_yi = "彼不以为不真。"
    comp_yi = compile_chinese_sentence(sent_yi)
    u_yi = UnfoldingState(
        state_id="yi_s0",
        loci=(
            ("彼", Locus("彼", kind="observer")),
            ("实", Locus("实", kind="ground", attrs=(("truth", True),))),
        ),
        couplings=(Coupling("彼", "实", fiber_map=(("truth", True),), disturbance=()),),
    )
    bind_yi = SituationBinding(
        domain="yi_dong",
        entity_map=(("彼", "彼"), ("实", "实")),
        attr_map=(("真", "truth"),),
        pred_map=(("真", PredicateSpec("attr", subject="实", key_or_rel="truth", target_or_value=True)),),
        active_agent="彼",
        active_target="实",
        active_prop="实",
    )
    j_yi = judge_sentence_in_situation(sent_yi, u_yi, bind_yi)

    sent_shi = "使民不争。"
    comp_shi = compile_chinese_sentence(sent_shi)
    spec_c8 = unfolding_trajectory_to_cgg_spec(
        u_ming,
        trajectory={
            "nodes": ["ming_s0", "ming_s1"],
            "initial": "ming_s0",
            "transitions": [["ming_s0", "ming_s1"], ["ming_s1", "ming_s0"]],
            "viable_nodes": ["ming_s1"],
            "captured_basin": [],
        },
        unfolding_step={"verb": "使", "mutated_loci": ["minister"], "observed_locus": "aside_witness"},
        claim_non_disturbance=True,
    )
    op14_c8, agree_c8 = _run_op14(spec_c8, verify_wasm=verify_wasm)

    ming_shifts = [
        meta_dict(n).get("positional_shift")
        for n in (_walk_expr(comp_ming.expr) if comp_ming.expr else ())
        if n.kind is OperatorKind.UNFOLD
    ]
    yi_has_persp = any(
        n.kind is OperatorKind.PERSPECTIVE
        for n in (_walk_expr(comp_yi.expr) if comp_yi.expr else ())
    )
    shi_is_causative = (
        comp_shi.expr is not None
        and comp_shi.expr.kind is OperatorKind.DO_INTERVENE
        and meta_dict(comp_shi.expr).get("transformation") == "causative"
    )
    ok_c8 = (
        PositionalShiftMode.MING_DONG.value in ming_shifts
        and yi_has_persp
        and shi_is_causative
        and j_ming.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and j_yi.verdict is VerdictKind.HOLD_WITHIN_WINDOW
        and op14_c8.get("status") == STATUS_FINITE_MODEL_PROPERTY_PROVED
    )
    cat_c8 = "verified" if ok_c8 else "refuted_defeat"
    results.append(
        BoundaryTrialResult(
            trial_id="C8_positional_unfolding_ming_yi_shi",
            track=TRACK_C_CLASSICAL,
            title="Positional Unfolding (`名动` 君君臣臣 / `意动` 彼不以为不真 / `使动` 使民不争)",
            source_ref="canonical_lexicon.py:PositionalShiftMode",
            sentence=f"{sent_ming} / {sent_yi} / {sent_shi}",
            school="cgg",
            outcome_category=cat_c8,
            expected_category="verified",
            matched_expectation=(cat_c8 == "verified"),
            judgment_verdict=j_yi.verdict.value,
            target_b_verdict=None,
            op14_status=str(op14_c8.get("status")),
            op14_differential_agree=agree_c8,
            unmapped_glyphs=comp_shi.unmapped_glyphs,
            witness={
                "ming_dong_verdict": j_ming.verdict.value,
                "yi_dong_verdict": j_yi.verdict.value,
                "shi_dong_unmapped": comp_shi.unmapped_glyphs,
            },
        )
    )

    return tuple(results)


def run_boundary_trials(
    *,
    verify_wasm: bool = True,
    tracks: Sequence[str] | None = None,
) -> BoundaryTrialSuiteReport:
    """Execute the full ``试界场`` (Boundary Trials) suite reproducibly."""
    selected = tuple(tracks) if tracks is not None else ALL_TRACKS
    for tr in selected:
        if tr not in ALL_TRACKS:
            raise ValueError(f"Unknown Boundary Trial track {tr!r}; expected one of {ALL_TRACKS}")

    trials: list[BoundaryTrialResult] = []
    if TRACK_A_MULTI_AGENT in selected:
        trials.extend(run_track_a_multi_agent_trials(verify_wasm=verify_wasm))
    if TRACK_B_GUARD_LOGS in selected:
        trials.extend(run_track_b_guard_log_trials(verify_wasm=verify_wasm))
    if TRACK_C_CLASSICAL in selected:
        trials.extend(run_track_c_classical_trials(verify_wasm=verify_wasm))

    counts = {cat: 0 for cat in OUTCOME_CATEGORIES}
    track_counts = {tr: 0 for tr in selected}
    wasm_verified_count = 0
    for item in trials:
        counts[item.outcome_category] += 1
        track_counts[item.track] = track_counts.get(item.track, 0) + 1
        if item.op14_differential_agree is True:
            wasm_verified_count += 1

    return BoundaryTrialSuiteReport(
        suite_name="试界场 (Boundary Trials)",
        overall_certification=OVERALL_CERTIFICATION,
        total_trials=len(trials),
        verified=counts["verified"],
        refuted_defeat=counts["refuted_defeat"],
        undecided_unmapped_yet=counts["undecided_unmapped_yet"],
        rejected_fw2=counts["rejected_fw2"],
        wall4_delegated=counts["wall4_delegated"],
        wasm_verified_count=wasm_verified_count,
        all_expectations_matched=all(t.matched_expectation for t in trials),
        track_counts=track_counts,
        trials=tuple(trials),
    )


def trials_by_category(report: BoundaryTrialSuiteReport) -> dict[str, tuple[BoundaryTrialResult, ...]]:
    """Group ``BoundaryTrialResult`` entries by ``outcome_category``."""
    grouped: dict[str, list[BoundaryTrialResult]] = {cat: [] for cat in OUTCOME_CATEGORIES}
    for trial in report.trials:
        grouped[trial.outcome_category].append(trial)
    return {cat: tuple(items) for cat, items in grouped.items()}


__all__ = [
    "ALL_TRACKS",
    "BoundaryTrialResult",
    "BoundaryTrialSuiteReport",
    "OUTCOME_CATEGORIES",
    "TRACK_A_MULTI_AGENT",
    "TRACK_B_GUARD_LOGS",
    "TRACK_C_CLASSICAL",
    "run_boundary_trials",
    "run_track_a_multi_agent_trials",
    "run_track_b_guard_log_trials",
    "run_track_c_classical_trials",
    "trials_by_category",
]
