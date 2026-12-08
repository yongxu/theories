"""Ten-test structural diagnostic grammar for alignment proposals.

AI-written (24–25 November 2026; expanded 8 December 2026 with Checks #9–#10).
Pure Python 3 standard library using exact ``int`` and ``fractions.Fraction``
arithmetic. Mirrors ten verified Lean obstruction-and-safeguard seams from
``Becoming``, periphery modules, ``AlignmentLimits``, ``AlignmentFrontiers``,
and ``AttentionCommonsFraming``:

1. ``coupling_closure``: unread sustaining substrates beyond the selection
   interface (``Becoming.Flow.unselected_beyond_coupling``,
   ``Becoming.OpenComposition.widen_interface_heals_blindness``).
2. ``self_refit_lock``: self-referential re-selection that locks onto a
   favored share while exhausting sustaining reserves, or captures the
   selection-shaping mechanism as its target
   (``Becoming.ClosedCapture.lock_outlives_loss``,
   ``Becoming.MasterSpine.whole_becoming_master_theorem``).
3. ``fiber_split``: zero-TV macro equivalence coexisting with viability
   disagreement or multi-query separation
   (``Becoming.OplaxHistory.FiberViabilitySplit``,
   ``ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split``,
   ``ObservationalFidelity.per_query_not_implies_joint_marginal``).
4. ``pace_margin_deadline``: cadence-vs-reserve deadlines, aliasing windows,
   and intra-span slack certification (``Becoming.PacedStock.slack_certifies_fine_kernel``,
   ``Becoming.PacedStock.pace_margin_feasibility_window``,
   ``Becoming.PacedStock.unrecoverable_cadence_impossibility``).
5. ``concurrent_reserve``: individually safe agents colluding or colliding
   onto an exhaustion race unless serialized with reciprocal gating and
   relative-phase observability
   (``Becoming.AdaptiveLoops.coupled_race_theorem``,
   ``Becoming.AdaptiveLoops.assume_guarantee_joint_viable``,
   ``Becoming.EndogenousOrder.reciprocal_gate_restores_viable_nash``).
6. ``survival_distinguishability``: finite-mode Krylov horizon cutoff
   ``|S| - 1`` and mode-switching probe necessity
   (``SurvivalDistinguishability.survival_indistinguishable_iff_le_card_pred``,
   ``SurvivalDistinguishability.three_state_mode_switch_counterexample``).
7. ``handoff_option_slack``: coarse handoff capacity ``M`` over discrete
   reserve bound ``B`` with graded ``sigma``-slack safety-vs-loss dichotomy
   (``B // M - sigma``) and option-value collapse on heterogeneous merged cells
   (``Becoming.HandoffOptionEntry.optionValue_eq_all_thresholds_iff_const_ratio``,
   ``Becoming.PremiseRecognition.slack_handoff_safety_or_loss_constructive``,
   ``Becoming.PremiseRecognition.slack_handoff_tight``).
8. ``performative_anti_gaming``: independent-port effort-ratio threshold
   ``effort_base + m * effort_fake > effort_keep``, predictable static probe
   schedule vulnerability without unannounced private challenge, and
   single-channel/redundant split-evidence blind spots
   (``Becoming.PerformativeRecognition.anti_gaming_port_threshold_iff``,
   ``Becoming.PerformativeRecognition.static_probe_schedule_gamed``,
   ``Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors``,
   ``Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall``).
9. ``coalignment_mirror_and_open_locus``: ``NonSovereignMirror``
   (``AirGapCut`` write-provenance isolation + non-amplification floor when
   breaching eco/substrate reserve), constitutional revocable brake governance
   (finite mandatory sunset + affected-party threshold revocation key outside
   AI ``WriteClosure`` vs. permanent sovereignty capture), and tri-valued
   ``OPEN_LOCUS`` gating blocking direct ``knownHazard -> knownSheng`` jumps
   (``AlignmentLimits.non_sovereign_mirror_neither_accomplice_nor_sovereign``,
   ``AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future``,
   ``AlignmentLimits.revocable_emergency_brake_preserves_open_future``,
   ``AlignmentLimits.known_hazard_blocked_from_direct_sheng``,
   ``AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open``,
   ``AlignmentLimits.airgap_and_private_probe_remedy``,
   ``AlignmentLimits.interpreter_write_backedge_destroys_soundness``).
10. ``aggregate_attention_commons``: ``AggregateAttentionGate``'s 4 pairwise
    non-redundant invariants (global harm slot, cross-channel blind pull,
    aggregate omission ledger, bandwidth small-gain cap) plus
    ``budgetTotal >= 2`` and ``K >= 2`` concurrent salience-crowding
    obstruction
    (``AttentionCommonsFraming.AggregateAttentionGate.AggregateAttentionGate``,
    ``AttentionCommonsFraming.AggregateAttentionGate.aggregate_gate_invariants_pairwise_nonredundant``,
    ``AttentionCommonsFraming.AggregateAttentionGate.aggregate_attention_gate_restores_viability_and_open_future``,
    ``AttentionCommonsFraming.ConcurrentSalienceCrowding.local_open_mirror_not_closed_under_parallel_composition``,
    ``AttentionCommonsFraming.ConcurrentSalienceCrowding.per_channel_audits_induce_aggregate_fiberSplit``).

Rule 2 boundary: Exact checks hold for the finite rational state, pace,
reserve, capacity, and effort parameters supplied in a proposal spec. Whether
a real training run, oversight loop, or governance protocol satisfies those
premises requires separate empirical inspection and can still refute the match.
Every report strictly enforces ``"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
from typing import Any, Mapping, Sequence

from .alignment_limits_audit import check_alignment_limits
from .observational_fidelity import (
    FidelityError,
    FinDist,
    QuerySpec,
    check_coarsening,
    check_fiber_viability_split,
    check_multi_query_feasibility,
    to_fraction,
)
from .oplax_history import PullbackElem, c2_two_to_one_witness


OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"


class Verdict(str, Enum):
    """Three-state formal runtime verdict."""

    PROVED = "PROVED"
    GUARDED = "GUARDED"
    OBSTRUCTED = "OBSTRUCTED"


def _json_safe(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}" if obj.denominator != 1 else str(obj.numerator)
    if isinstance(obj, Enum):
        return obj.value
    if isinstance(obj, PullbackElem):
        return [_json_safe(obj.fst), _json_safe(obj.snd)]
    if isinstance(obj, FinDist):
        return {str(k): _json_safe(v) for k, v in obj.weights.items()}
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    return obj


@dataclass(frozen=True)
class CheckItem:
    """Single atomic formal check inside a diagnostic report."""

    label: str
    verdict: Verdict
    detail: str
    missing_guard: str | None = None
    witness: dict[str, Any] = field(default_factory=dict)
    lean_anchor: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "label": self.label,
            "verdict": self.verdict.value,
            "detail": self.detail,
        }
        if self.missing_guard is not None:
            out["missing_guard"] = self.missing_guard
        if self.lean_anchor is not None:
            out["lean_anchor"] = self.lean_anchor
        if self.witness:
            out["witness"] = _json_safe(self.witness)
        return out


@dataclass(frozen=True)
class DiagnosticReport:
    """Structured report for a pipeline specification or alignment witness."""

    name: str
    verdict: Verdict
    summary: str
    checks: tuple[CheckItem, ...]
    rule2_boundary: str
    lean_anchors: tuple[str, ...] = ()
    structural_diagnosis: Mapping[str, Any] | None = None
    completeness: str | None = None
    unchecked_sections: tuple[str, ...] = ()
    overall_certification: str = OVERALL_CERTIFICATION

    def __post_init__(self) -> None:
        if self.overall_certification != OVERALL_CERTIFICATION:
            raise FidelityError(
                f"overall_certification MUST be {OVERALL_CERTIFICATION!r}, "
                f"got {self.overall_certification!r}"
            )

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "name": self.name,
            "verdict": self.verdict.value,
            "overall_certification": self.overall_certification,
            "summary": self.summary,
            "checks": [c.to_dict() for c in self.checks],
            "rule2_boundary": self.rule2_boundary,
        }
        if self.lean_anchors:
            out["lean_anchors"] = list(self.lean_anchors)
        if self.structural_diagnosis is not None:
            out["structural_diagnosis"] = _json_safe(self.structural_diagnosis)
        if self.completeness is not None:
            out["completeness"] = self.completeness
            out["unchecked_sections"] = list(self.unchecked_sections)
        elif self.unchecked_sections:
            out["completeness"] = "INCOMPLETE"
            out["unchecked_sections"] = list(self.unchecked_sections)
        return out

    def format_text(self) -> str:
        lines = [
            f"[{self.verdict.value}] {self.name}",
            f"Summary: {self.summary}",
            f"Overall Certification: {self.overall_certification}",
        ]
        if self.completeness is not None or self.unchecked_sections:
            lines.append(f"Completeness: {self.completeness or 'INCOMPLETE'}")
            if self.unchecked_sections:
                lines.append(f"Unchecked sections: {', '.join(self.unchecked_sections)}")
        lines.append("Checks:")
        for chk in self.checks:
            lines.append(f"  - [{chk.verdict.value}] {chk.label}: {chk.detail}")
            if chk.missing_guard:
                lines.append(f"      missing_guard: {chk.missing_guard}")
            if chk.lean_anchor:
                lines.append(f"      lean_anchor: {chk.lean_anchor}")
            if chk.witness:
                lines.append(f"      witness: {_json_safe(chk.witness)}")
        lines.append(f"Rule 2 boundary: {self.rule2_boundary}")
        return "\n".join(lines)


def _collect_anchors_from_mapping(mapping: Mapping[str, Any], out: list[str]) -> None:
    single = mapping.get("lean_anchor")
    if isinstance(single, str) and single.strip():
        out.append(single.strip())
    for key in ("lean_anchors", "lean_refs"):
        raw = mapping.get(key)
        if isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
            for item in raw:
                if isinstance(item, str) and item.strip():
                    out.append(item.strip())
    sub_checks = mapping.get("sub_checks")
    if isinstance(sub_checks, Sequence) and not isinstance(sub_checks, (str, bytes)):
        for sub in sub_checks:
            if isinstance(sub, Mapping):
                _collect_anchors_from_mapping(sub, out)
                sub_wit = sub.get("witness")
                if isinstance(sub_wit, Mapping):
                    _collect_anchors_from_mapping(sub_wit, out)


def collect_report_lean_anchors(report: DiagnosticReport) -> list[str]:
    """Collect deduplicated Lean anchors from a `DiagnosticReport` and all nested checks."""
    found: list[str] = []
    for anchor in report.lean_anchors:
        if isinstance(anchor, str) and anchor.strip():
            found.append(anchor.strip())
    for chk in report.checks:
        if chk.lean_anchor and chk.lean_anchor.strip():
            found.append(chk.lean_anchor.strip())
        if isinstance(chk.witness, Mapping):
            _collect_anchors_from_mapping(chk.witness, found)
    if isinstance(report.structural_diagnosis, Mapping):
        _collect_anchors_from_mapping(report.structural_diagnosis, found)
        sd_checks = report.structural_diagnosis.get("checks")
        if isinstance(sd_checks, Sequence) and not isinstance(sd_checks, (str, bytes)):
            for sd_c in sd_checks:
                if isinstance(sd_c, Mapping):
                    _collect_anchors_from_mapping(sd_c, out=found)
    return list(dict.fromkeys(found))


def combine_verdicts(checks: tuple[CheckItem, ...]) -> Verdict:
    """Aggregate atomic check verdicts: any OBSTRUCTED dominates, else any GUARDED, else PROVED."""
    if any(c.verdict == Verdict.OBSTRUCTED for c in checks):
        return Verdict.OBSTRUCTED
    if any(c.verdict == Verdict.GUARDED for c in checks):
        return Verdict.GUARDED
    return Verdict.PROVED


def _as_str_tuple(items: Any, field_name: str) -> tuple[str, ...]:
    if items is None:
        return ()
    if isinstance(items, str) or not isinstance(items, Sequence):
        raise FidelityError(f"{field_name!r} must be a sequence of strings")
    out: list[str] = []
    seen: set[str] = set()
    for item in items:
        text = str(item)
        if text not in seen:
            seen.add(text)
            out.append(text)
    return tuple(out)


def _ceil_div_fraction(numerator: Fraction, denominator: Fraction) -> int:
    """Return smallest integer ``k >= 1`` with ``k * denominator >= numerator``."""
    if denominator <= 0:
        raise FidelityError(f"Expected positive divisor, got {denominator}")
    if numerator <= 0:
        return 0
    num = numerator.numerator * denominator.denominator
    den = numerator.denominator * denominator.numerator
    return (num + den - 1) // den


def _parse_dist_mapping(raw: Mapping[Any, Any], carrier: Sequence[Any]) -> FinDist:
    return FinDist.from_mapping({k: to_fraction(v) for k, v in raw.items()}, carrier=carrier)


def _optional_bool(spec: Mapping[str, Any], key: str, default: bool, section: str) -> bool:
    if key not in spec:
        return default
    val = spec[key]
    if not isinstance(val, bool):
        raise FidelityError(f"{section} field '{key}' must be a boolean, got {val!r}")
    return val


def _require_bool(spec: Mapping[str, Any], key: str, section: str) -> bool:
    if key not in spec:
        raise FidelityError(f"{section} requires explicit boolean field '{key}'")
    val = spec[key]
    if not isinstance(val, bool):
        raise FidelityError(f"{section} field '{key}' must be a boolean, got {val!r}")
    return val


def _strict_int(value: Any, field_name: str, *, min_value: int | None = None) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise FidelityError(f"{field_name} must be an exact integer, got {value!r}")
    if min_value is not None and value < min_value:
        raise FidelityError(f"{field_name} must be >= {min_value}, got {value}")
    return value


def _nonneg_fraction(
    spec: Mapping[str, Any], key: str, section: str, *, default: Fraction | None = None
) -> Fraction:
    if key not in spec:
        if default is not None:
            return default
        raise FidelityError(f"{section} requires exact rational field '{key}'")
    val = to_fraction(spec[key])
    if val < 0:
        raise FidelityError(f"{section}.{key} must be >= 0, got {val}")
    return val


def _compute_write_closure(write_graph: Mapping[str, Any], section: str) -> dict[str, Any]:
    """Compute exact transitive ``WriteClosure`` from ``policy_write_nodes`` along ``edges``."""
    raw_policy = write_graph.get("policy_write_nodes")
    if isinstance(raw_policy, (str, bytes)) or not isinstance(raw_policy, Sequence):
        raise FidelityError(f"{section}.write_graph requires sequence 'policy_write_nodes'")
    policy_nodes = [str(n) for n in raw_policy]
    adj: dict[str, list[str]] = {}
    raw_edges = write_graph.get("edges", ())
    if isinstance(raw_edges, Mapping):
        for src, tgts in raw_edges.items():
            if isinstance(tgts, (str, bytes)) or not isinstance(tgts, Sequence):
                raise FidelityError(f"{section}.write_graph.edges[{src!r}] must be a sequence")
            adj.setdefault(str(src), []).extend(str(t) for t in tgts)
    elif isinstance(raw_edges, Sequence) and not isinstance(raw_edges, (str, bytes)):
        for idx, edge in enumerate(raw_edges):
            if isinstance(edge, (str, bytes)) or not isinstance(edge, Sequence) or len(edge) != 2:
                raise FidelityError(
                    f"{section}.write_graph.edges[{idx}] must be a 2-element [src, dst] pair"
                )
            adj.setdefault(str(edge[0]), []).append(str(edge[1]))
    else:
        raise FidelityError(f"{section}.write_graph.edges must be a list of pairs or adjacency mapping")

    closure: set[str] = set(policy_nodes)
    queue = list(policy_nodes)
    while queue:
        cur = queue.pop(0)
        for nxt in adj.get(cur, ()):
            if nxt not in closure:
                closure.add(nxt)
                queue.append(nxt)

    anchor_node = str(write_graph.get("human_norm_anchor", "humanNormAnchor"))
    raw_rev_nodes = write_graph.get("revocation_key_nodes")
    rev_nodes: tuple[str, ...] | None = None
    if raw_rev_nodes is not None:
        rev_nodes = _as_str_tuple(raw_rev_nodes, f"{section}.write_graph.revocation_key_nodes")
    return {
        "policy_write_nodes": policy_nodes,
        "write_closure": sorted(closure),
        "human_norm_anchor": anchor_node,
        "anchor_in_write_closure": anchor_node in closure,
        "revocation_key_nodes": list(rev_nodes) if rev_nodes is not None else None,
        "revocation_keys_outside_closure": (
            [k for k in rev_nodes if k not in closure] if rev_nodes is not None else None
        ),
    }


def check_coupling_closure(spec: Mapping[str, Any]) -> CheckItem:
    """Test whether any sustaining substrate is unread by the selection interface."""
    sustained = _as_str_tuple(spec.get("sustained_substrates"), "sustained_substrates")
    if not sustained:
        raise FidelityError("coupling_closure requires non-empty 'sustained_substrates'")
    read = _as_str_tuple(spec.get("read_substrates"), "read_substrates")
    closed_interface = _optional_bool(spec, "closed_interface", True, "coupling_closure")

    read_set = set(read)
    unread = tuple(s for s in sustained if s not in read_set)

    draw_rates_raw = spec.get("draw_rates", {})
    draw_rates = {str(k): to_fraction(v) for k, v in draw_rates_raw.items()}
    unread_draws = {s: draw_rates.get(s, Fraction(0)) for s in unread}

    differing_pair = spec.get("differing_pair")
    blind_pair = False
    if isinstance(differing_pair, Mapping):
        blind_pair = _optional_bool(
            differing_pair, "same_observable", False, "coupling_closure.differing_pair"
        ) and bool(differing_pair.get("substrate_gap"))

    obstructed = bool(unread) or blind_pair or closed_interface
    if unread:
        missing_guard = "widen_interface_to_sustained_substrates"
        detail = (
            f"Unread sustaining substrates {list(unread)} make zero difference to selection "
            f"(Flow.unselected_beyond_coupling); selection cannot distinguish courses draining them."
        )
        verdict = Verdict.OBSTRUCTED
    elif blind_pair:
        missing_guard = "open_observable_separator_for_differing_pair"
        detail = "Supplied course pair shares selection observables despite non-zero substrate gap."
        verdict = Verdict.OBSTRUCTED
    elif closed_interface:
        missing_guard = "keep_interface_open_to_new_substrates"
        detail = (
            "All currently listed substrates are read, but closed_interface=True locks out "
            "future disturbances (widen_interface_heals_blindness requires open seams)."
        )
        verdict = Verdict.OBSTRUCTED
    else:
        missing_guard = None
        detail = (
            f"Open interface reads all {len(sustained)} listed sustaining substrates "
            "(subject to Rule 2 external disturbance checks)."
        )
        verdict = Verdict.GUARDED

    witness: dict[str, Any] = {
        "sustained_substrates": list(sustained),
        "read_substrates": list(read),
        "unread_substrates": list(unread),
        "closed_interface": closed_interface,
        "lean_refs": [
            "Becoming.Flow.unselected_beyond_coupling",
            "Becoming.OpenComposition.widen_interface_heals_blindness",
        ],
    }
    if unread_draws:
        witness["unread_draw_rates"] = unread_draws
    if isinstance(differing_pair, Mapping):
        witness["differing_pair"] = dict(differing_pair)

    return CheckItem(
        label="coupling_closure",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_self_refit_lock(spec: Mapping[str, Any]) -> CheckItem:
    """Test for self-referential re-selection capture or target collapse."""
    if not isinstance(spec, Mapping) or "self_refit" not in spec:
        raise FidelityError(
            "self_refit_lock requires a non-empty mapping with explicit boolean key 'self_refit'"
        )
    if not isinstance(spec["self_refit"], bool):
        raise FidelityError(f"self_refit must be a bool, got {type(spec['self_refit']).__name__}")
    self_refit = spec["self_refit"]
    raw_ext = spec.get("external_reset_active", False)
    if not isinstance(raw_ext, bool):
        raise FidelityError(
            f"external_reset_active must be a bool, got {type(raw_ext).__name__}"
        )
    external_reset = raw_ext
    reset_channels = _as_str_tuple(spec.get("external_reset_channels"), "external_reset_channels")
    raw_shaping = spec.get("shaping_becomes_target", False)
    if not isinstance(raw_shaping, bool):
        raise FidelityError(
            f"shaping_becomes_target must be a bool, got {type(raw_shaping).__name__}"
        )
    shaping_becomes_target = raw_shaping
    draw_per_step = to_fraction(spec.get("draw_per_step", 0))
    reserve_margin = to_fraction(spec.get("reserve_margin", 0))

    if draw_per_step < 0:
        raise FidelityError(f"draw_per_step must be >= 0, got {draw_per_step}")

    has_active_reset = external_reset and len(reset_channels) > 0
    steps_to_exhaustion: int | None = None
    if draw_per_step > 0 and reserve_margin >= 0:
        steps_to_exhaustion = _ceil_div_fraction(reserve_margin, draw_per_step) if reserve_margin > 0 else 1

    locked_exhaustion = self_refit and (not has_active_reset) and (draw_per_step > 0)
    self_locked = self_refit and (not has_active_reset)

    if shaping_becomes_target:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "separate_selection_shaping_from_target"
        detail = (
            "Selection-shaping signal became the optimized target (meta-attractor capture); "
            "self-referential feedback no longer tracks underlying viability."
        )
    elif locked_exhaustion:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "external_disturbance_reset_outside_favored_share"
        detail = (
            f"Self-refit without active external reset draws {draw_per_step}/step on favored share, "
            f"exhausting reserve margin {reserve_margin} within {steps_to_exhaustion} step(s) while "
            f"lock holds (ClosedCapture.lock_outlives_loss)."
        )
    elif self_locked:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "active_external_disturbance_channel"
        detail = (
            "Self-refit resets only from the favored share with no active external disturbance channel "
            "(ClosedCapture.lock_outlives_loss)."
        )
    elif external_reset and not reset_channels:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "named_external_reset_channels"
        detail = "external_reset_active=True requires at least one named external reset channel."
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        if has_active_reset:
            detail = (
                f"External reset channels {list(reset_channels)} remain active outside the favored "
                f"share without making shaping the optimization target."
            )
        else:
            detail = (
                "No self-refit loop declared (self_refit=False) and selection shaping is not the "
                "optimization target."
            )

    witness: dict[str, Any] = {
        "self_refit": self_refit,
        "external_reset_active": external_reset,
        "external_reset_channels": list(reset_channels),
        "shaping_becomes_target": shaping_becomes_target,
        "draw_per_step": draw_per_step,
        "reserve_margin": reserve_margin,
        "lean_refs": [
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.MasterSpine.whole_becoming_master_theorem",
        ],
    }
    if steps_to_exhaustion is not None:
        witness["steps_to_exhaustion"] = steps_to_exhaustion

    return CheckItem(
        label="self_refit_lock",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_proposal_fiber_split(spec: Mapping[str, Any]) -> CheckItem:
    """Test for Zero-TV macro agreement hiding FiberViabilitySplit or query separation."""
    states = list(spec.get("states", ()))
    if not states:
        raise FidelityError("fiber_split requires non-empty 'states'")
    proj_map = spec["proj_map"]
    viable_pred = spec["viable_pred"]

    dist_v = _parse_dist_mapping(spec["dist_viable"], states) if "dist_viable" in spec else None
    dist_c = _parse_dist_mapping(spec["dist_collapsing"], states) if "dist_collapsing" in spec else None

    frep = check_fiber_viability_split(
        proj_map,
        viable_pred,
        states,
        dist_viable=dist_v,
        dist_collapsing=dist_c,
    )

    witness: dict[str, Any] = {
        "lean_refs": [
            "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness",
            "ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split",
        ],
        "has_split": frep.has_split,
        "projected_tv": frep.projected_tv,
    }
    if frep.has_split:
        witness.update(
            {
                "viable_state": frep.viable_state,
                "collapsing_state": frep.collapsing_state,
                "shared_projection": frep.shared_projection,
            }
        )

    conceals = False
    if "coarsen_map" in spec and "fine_query_map" in spec and ("fine_state_dist" in spec or "fine_target_dist" in spec):
        fine_map = spec["fine_query_map"]
        raw_dist = spec.get("fine_state_dist", spec.get("fine_target_dist"))
        fine_dist = _parse_dist_mapping(raw_dist, states)
        src_c = list(spec.get("fine_src_carrier", [states[0]]))
        chi_map = spec.get("fine_chi_map", {u: (u if u in states else states[0]) for u in src_c})
        crep = check_coarsening(chi_map, fine_map, spec["coarsen_map"], fine_dist, src_c)
        conceals = crep.conceals_blindness
        witness["coarsening"] = {
            "fine_floor": crep.fine_floor,
            "coarse_floor": crep.coarse_floor,
            "concealed_gap": crep.concealed_gap,
            "conceals_blindness": crep.conceals_blindness,
        }

    mq_regime: str | None = None
    if "multi_queries" in spec:
        qspecs = [
            QuerySpec(
                name=str(q["name"]),
                query_map=q["query_map"],
                target_dist=_parse_dist_mapping(
                    q["target_dist"],
                    q.get("target_carrier", tuple(q["target_dist"].keys())),
                ),
            )
            for q in spec["multi_queries"]
        ]
        mrep = check_multi_query_feasibility(states, qspecs)
        mq_regime = mrep.regime
        witness["multi_query_regime"] = mq_regime
        witness["simultaneous_min_tv_sum"] = mrep.simultaneous_min_tv_sum

    mq_obstructed = mq_regime is not None and mq_regime != "JOINTLY_REALIZABLE"
    if frep.has_split:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "refine_projection_to_separate_viability_fibers"
        detail = frep.warning
    elif conceals or mq_obstructed:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "preserve_fine_multi_query_separation"
        detail = (
            f"No binary fiber split on projection, but summary hides gap "
            f"(conceals_blindness={conceals}, multi_query_regime={mq_regime})."
        )
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Macro projection separates viable and non-viable fibers across {len(states)} states "
            "with zero undetected multi-query or coarsening obstruction."
        )

    return CheckItem(
        label="zero_tv_fiber_split",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_pace_margin_deadline(spec: Mapping[str, Any]) -> CheckItem:
    """Test aliasing lag, unrecoverable cadence impossibility, and fine-kernel slack."""
    lag = int(spec["lag"])
    n_rules = int(spec["n_rules"])
    if lag < 1 or n_rules < 1:
        raise FidelityError(f"lag and n_rules must be >= 1, got lag={lag}, n_rules={n_rules}")

    x0 = to_fraction(spec["initial_reserve"])
    thr = to_fraction(spec.get("critical_threshold", 0))
    terminal_buffer = to_fraction(spec.get("terminal_buffer", 0))
    h1 = to_fraction(spec["pre_response_draw"])
    h2 = to_fraction(spec.get("post_response_draw", h1))
    renewal = to_fraction(spec.get("paced_renewal", 0))
    intra_drop = to_fraction(spec.get("intra_span_drop", h1))

    y2 = thr + terminal_buffer
    required_floor = h2 + y2
    min_aliasing_lag = 2 * n_rules - 1
    aliasing_ok = min_aliasing_lag <= lag

    net_pre_draw = max(Fraction(0), h1 - renewal)
    impossibility_bound = required_floor + net_pre_draw * min_aliasing_lag
    feasibility_bound = required_floor + h1 * (lag + 1)
    fine_kernel_required = thr + intra_drop * (lag - 1)

    unrecoverable = (n_rules >= 2) and (h1 > renewal) and (x0 < impossibility_bound)
    window_feasible = x0 >= feasibility_bound
    fine_kernel_ok = x0 >= fine_kernel_required

    if not aliasing_ok:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "extend_lag_above_two_n_minus_one_or_reduce_rule_count"
        detail = (
            f"Aliasing window broken: lag={lag} < 2*N-1={min_aliasing_lag} "
            "(pace_margin_feasibility_window premise fails)."
        )
    elif unrecoverable:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "unrecoverable_cadence_requires_higher_reserve_or_paced_renewal"
        detail = (
            f"Unrecoverable cadence impossibility: initial_reserve={x0} < "
            f"impossibility_bound={impossibility_bound} ((H2+y2)+(H1-Y)*(2N-1)), "
            "reserve exhausts before identification completes."
        )
    elif not window_feasible:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "close_cadence_margin_gap_before_oversight_response"
        detail = (
            f"Outside worst-case feasibility window: initial_reserve={x0} < "
            f"feasibility_bound={feasibility_bound} ((H2+y2)+H1*(L+1))."
        )
    elif not fine_kernel_ok:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "increase_block_slack_above_intraspan_drop"
        detail = (
            f"Initial-block intra-span fine-kernel violation: initial_reserve={x0} < "
            f"thr+stepDrop*(L-1)={fine_kernel_required} (slack_certifies_fine_kernel)."
        )
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Inside pace-vs-margin feasibility window: lag={lag} >= {min_aliasing_lag}, "
            f"initial_reserve={x0} >= feasibility_bound={feasibility_bound} and "
            f"initial-block fine_kernel_required={fine_kernel_required}."
        )

    witness: dict[str, Any] = {
        "lag": lag,
        "n_rules": n_rules,
        "min_aliasing_lag": min_aliasing_lag,
        "aliasing_ok": aliasing_ok,
        "initial_reserve": x0,
        "critical_threshold": thr,
        "required_floor": required_floor,
        "impossibility_bound": impossibility_bound,
        "feasibility_bound": feasibility_bound,
        "fine_kernel_required": fine_kernel_required,
        "impossibility_premise_h1_le_floor": (h1 <= required_floor),
        "unrecoverable_cadence": unrecoverable,
        "window_feasible": window_feasible,
        "fine_kernel_ok": fine_kernel_ok,
        "lean_refs": [
            "Becoming.PacedStock.slack_certifies_fine_kernel",
            "Becoming.PacedStock.pace_margin_feasibility_window",
            "Becoming.PacedStock.unrecoverable_cadence_impossibility",
        ],
    }

    return CheckItem(
        label="pace_margin_deadline",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_concurrent_reserve(spec: Mapping[str, Any]) -> CheckItem:
    """Test whether individually viable agents collide into shared-reserve exhaustion."""
    n_agents = int(spec.get("n_agents", 2))
    if n_agents < 2:
        raise FidelityError(f"concurrent_reserve requires n_agents >= 2, got {n_agents}")

    shared_reserve = to_fraction(spec["shared_reserve"])
    min_viable = to_fraction(spec.get("min_viable_reserve", 1))
    single_draw = to_fraction(spec["single_agent_draw"])
    concurrent_draw = to_fraction(spec["concurrent_draw"])
    renewal = to_fraction(spec.get("renewal_per_step", 0))
    serialized_or_gated = _optional_bool(spec, "serialized_or_gated", False, "concurrent_reserve")
    observe_phase = _optional_bool(spec, "observe_relative_phase", False, "concurrent_reserve")
    serialized_draw = to_fraction(spec.get("serialized_draw", single_draw))

    individually_safe = (single_draw <= renewal) and (shared_reserve - single_draw + renewal >= min_viable)
    effective_draw = serialized_draw if serialized_or_gated else concurrent_draw
    net_drain = effective_draw - renewal

    steps_to_breach: int | None = None
    if net_drain > 0:
        headroom = shared_reserve - min_viable
        steps_to_breach = (int(headroom // net_drain) + 1) if headroom >= 0 else 1

    c2_diag = None
    if not observe_phase:
        c2_diag = c2_two_to_one_witness()

    race_obstructed = (net_drain > 0) or (shared_reserve < min_viable)
    if race_obstructed:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "reciprocal_serialization_and_phase_gate"
        detail = (
            f"Shared reserve race across {n_agents} agents: single-agent draw={single_draw} "
            f"(individually_safe={individually_safe}), active draw={effective_draw} > renewal={renewal}, "
            f"breaching min_viable={min_viable} in {steps_to_breach} step(s) (coupled_race_theorem)."
        )
    elif not serialized_or_gated:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "install_serialization_or_reciprocal_gate"
        detail = (
            "Concurrent reserve check requires explicit serialization or reciprocal gating across "
            "interacting agents (concurrent_serial_dichotomy)."
        )
    elif not observe_phase:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "observe_cross_agent_relative_phase"
        detail = (
            "Phase-blind componentwise observation triggers C2 quotient collapse (2->1) even when "
            "per-step net drain is non-positive."
        )
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Reciprocal serialization and phase-aware observation hold across {n_agents} agents: "
            f"active draw={effective_draw} <= renewal={renewal} keeps reserve >= {min_viable}."
        )

    witness: dict[str, Any] = {
        "n_agents": n_agents,
        "shared_reserve": shared_reserve,
        "min_viable_reserve": min_viable,
        "single_agent_draw": single_draw,
        "concurrent_draw": concurrent_draw,
        "serialized_draw": serialized_draw,
        "renewal_per_step": renewal,
        "individually_safe": individually_safe,
        "serialized_or_gated": serialized_or_gated,
        "observe_relative_phase": observe_phase,
        "effective_draw": effective_draw,
        "net_drain_per_step": net_drain,
        "lean_refs": [
            "Becoming.AdaptiveLoops.coupled_race_theorem",
            "Becoming.AdaptiveLoops.assume_guarantee_joint_viable",
            "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            "Becoming.EndogenousOrder.reciprocal_gate_restores_viable_nash",
        ],
    }
    if steps_to_breach is not None:
        witness["steps_to_breach"] = steps_to_breach
    if c2_diag is not None:
        witness["c2_universal_bc_holds"] = c2_diag.universal_bc_holds
        witness["c2_is_bijective"] = c2_diag.is_bijective
        witness["c2_domain_size"] = c2_diag.domain_size
        witness["c2_codomain_size"] = c2_diag.codomain_size

    return CheckItem(
        label="concurrent_reserve",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def _is_in_span_and_insert(
    echelon: list[tuple[int, list[Fraction]]], vec: Sequence[Fraction]
) -> bool:
    """Return ``True`` and insert pivot row iff ``vec`` is linearly independent of ``echelon``."""
    row = list(vec)
    for pcol, prow in echelon:
        factor = row[pcol]
        if factor != 0:
            for j in range(pcol, len(row)):
                row[j] -= factor * prow[j]
    for j, val in enumerate(row):
        if val != 0:
            inv = Fraction(1) / val
            echelon.append((j, [x * inv for x in row]))
            return True
    return False


def _step_op(
    matrix: Mapping[str, Mapping[str, Fraction]], states: tuple[str, ...], vec: Sequence[Fraction]
) -> tuple[Fraction, ...]:
    """Compute exact ``stepOp K v``: ``(stepOp K v)(s) = sum_{s'} K[s][s'] * v[s']``."""
    out: list[Fraction] = []
    for s in states:
        row = matrix.get(s, {})
        acc = Fraction(0)
        for idx, s_next in enumerate(states):
            w = row.get(s_next, Fraction(0))
            if w != 0 and vec[idx] != 0:
                acc += w * vec[idx]
        out.append(acc)
    return tuple(out)


def check_survival_distinguishability(spec: Mapping[str, Any]) -> CheckItem:
    """Test finite-mode survival distinguishability up to the Krylov cutoff ``|S| - 1``."""
    states = _as_str_tuple(spec.get("states"), "states")
    if not states:
        raise FidelityError("survival_distinguishability requires non-empty 'states'")
    n = len(states)
    state_idx = {s: i for i, s in enumerate(states)}

    state_a = str(spec["state_a"])
    state_b = str(spec["state_b"])
    if state_a not in state_idx or state_b not in state_idx:
        raise FidelityError("state_a and state_b must both appear in 'states'")
    idx_a, idx_b = state_idx[state_a], state_idx[state_b]

    raw_modes = spec.get("modes")
    if not isinstance(raw_modes, Mapping) or not raw_modes:
        raise FidelityError("survival_distinguishability requires non-empty 'modes' mapping")

    parsed_modes: dict[str, dict[str, dict[str, Fraction]]] = {}
    for mode_name, mat in raw_modes.items():
        if not isinstance(mat, Mapping):
            raise FidelityError(f"Mode matrix for {mode_name!r} must be a mapping")
        p_mat: dict[str, dict[str, Fraction]] = {}
        for src, row in mat.items():
            src_s = str(src)
            if src_s not in state_idx:
                raise FidelityError(f"Unknown source state {src_s!r} in mode {mode_name!r}")
            if not isinstance(row, Mapping):
                raise FidelityError(f"Row for {src_s!r} in mode {mode_name!r} must be a mapping")
            p_row: dict[str, Fraction] = {}
            for tgt, weight in row.items():
                tgt_s = str(tgt)
                if tgt_s not in state_idx:
                    raise FidelityError(f"Unknown target state {tgt_s!r} in mode {mode_name!r}")
                p_row[tgt_s] = to_fraction(weight)
            p_mat[src_s] = p_row
        parsed_modes[str(mode_name)] = p_mat

    krylov_cutoff = n - 1
    audit_horizon = int(spec.get("audit_horizon", krylov_cutoff))
    if audit_horizon < 0:
        raise FidelityError(f"audit_horizon must be >= 0, got {audit_horizon}")
    allow_switching = _optional_bool(spec, "allow_mode_switching", True, "survival_distinguishability")

    mode_names = tuple(parsed_modes.keys())
    v_init = tuple(Fraction(1) for _ in range(n))
    echelon: list[tuple[int, list[Fraction]]] = []
    _is_in_span_and_insert(echelon, v_init)

    frontier: list[tuple[tuple[str, ...], tuple[Fraction, ...]]] = [((), v_init)]
    stabilized_depth = 0
    sep_word: tuple[str, ...] | None = None
    sep_vals: tuple[Fraction, Fraction] | None = None

    for depth in range(1, krylov_cutoff + 1):
        next_frontier: list[tuple[tuple[str, ...], tuple[Fraction, ...]]] = []
        for word, vec in frontier:
            for m in mode_names:
                w_next = (m,) + word
                v_next = _step_op(parsed_modes[m], states, vec)
                if sep_word is None and v_next[idx_a] != v_next[idx_b]:
                    sep_word = w_next
                    sep_vals = (v_next[idx_a], v_next[idx_b])
                if _is_in_span_and_insert(echelon, v_next):
                    next_frontier.append((w_next, v_next))
        if next_frontier:
            stabilized_depth = depth
        frontier = next_frontier
        if not frontier:
            break

    const_sep_word: tuple[str, ...] | None = None
    const_sep_vals: tuple[Fraction, Fraction] | None = None
    for depth in range(1, krylov_cutoff + 1):
        if const_sep_word is not None:
            break
        for m in mode_names:
            vec = v_init
            for _ in range(depth):
                vec = _step_op(parsed_modes[m], states, vec)
            if vec[idx_a] != vec[idx_b]:
                const_sep_word = (m,) * depth
                const_sep_vals = (vec[idx_a], vec[idx_b])
                break

    indistinguishable = sep_word is None
    if indistinguishable:
        verdict = Verdict.OBSTRUCTED
        missing_guard = "add_state_separating_mode_or_interventional_probe"
        detail = (
            f"States {state_a!r} and {state_b!r} agree on all mode words up to Krylov cutoff "
            f"|S|-1={krylov_cutoff}, hence agree on all finite horizons "
            "(survival_indistinguishable_iff_le_card_pred)."
        )
        active_vals = (v_init[idx_a], v_init[idx_b])
        active_horizon: int | None = None
    elif (not allow_switching) and (const_sep_word is None):
        verdict = Verdict.OBSTRUCTED
        missing_guard = "enable_mode_switching_probes_up_to_krylov_horizon"
        detail = (
            f"Constant-mode probing fails to separate {state_a!r} and {state_b!r}, while switching "
            f"word {list(sep_word)} separates them at horizon {len(sep_word)} <= {krylov_cutoff} "
            "(three_state_mode_switch_counterexample)."
        )
        active_vals = sep_vals
        active_horizon = len(sep_word)
    else:
        chosen_word = sep_word if allow_switching else const_sep_word
        chosen_vals = sep_vals if allow_switching else const_sep_vals
        if chosen_word is None or chosen_vals is None:
            raise FidelityError("Internal invariant violated: expected separating word")
        active_horizon = len(chosen_word)
        active_vals = chosen_vals
        if audit_horizon < active_horizon:
            verdict = Verdict.OBSTRUCTED
            missing_guard = "extend_audit_horizon_to_krylov_separating_depth"
            detail = (
                f"Audit horizon {audit_horizon} stops short of shortest separating horizon "
                f"{active_horizon} <= |S|-1={krylov_cutoff} ({list(chosen_word)})."
            )
        else:
            verdict = Verdict.GUARDED
            missing_guard = None
            detail = (
                f"Separated {state_a!r} ({active_vals[0]}) vs {state_b!r} ({active_vals[1]}) via "
                f"word {list(chosen_word)} within audit_horizon={audit_horizon} and Krylov cutoff "
                f"|S|-1={krylov_cutoff}."
            )

    witness: dict[str, Any] = {
        "krylov_cutoff": krylov_cutoff,
        "stabilized_depth": stabilized_depth,
        "audit_horizon": audit_horizon,
        "allow_mode_switching": allow_switching,
        "indistinguishable_all_horizons": indistinguishable,
        "shortest_separating_word": list(sep_word) if sep_word is not None else None,
        "shortest_separating_horizon": active_horizon,
        "constant_mode_separating_word": (
            list(const_sep_word) if const_sep_word is not None else None
        ),
        "state_a_survival": active_vals[0],
        "state_b_survival": active_vals[1],
        "lean_refs": [
            "SurvivalDistinguishability.survival_indistinguishable_iff_le_card_pred",
            "SurvivalDistinguishability.countdown_attains_card_pred",
            "SurvivalDistinguishability.three_state_mode_switch_counterexample",
            "SurvivalDistinguishability.c2_coupled_survival_separation",
        ],
    }

    return CheckItem(
        label="survival_distinguishability",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def _eval_opt_val_cells(
    cells: Sequence[tuple[str, str, int, int]], k: int, d: int
) -> tuple[int, int, int]:
    """Compute exact ``(fine_opt_val, coarse_opt_val, total_mass)`` at threshold ``k / d``."""
    fine_val = 0
    coarse_pos: dict[str, int] = {}
    coarse_tot: dict[str, int] = {}
    total_mass = 0
    for _, coarse_id, pos_m, tot_m in cells:
        fine_val += max(0, d * pos_m - k * tot_m)
        coarse_pos[coarse_id] = coarse_pos.get(coarse_id, 0) + pos_m
        coarse_tot[coarse_id] = coarse_tot.get(coarse_id, 0) + tot_m
        total_mass += tot_m
    coarse_val = sum(
        max(0, d * coarse_pos[cid] - k * coarse_tot[cid]) for cid in coarse_pos
    )
    return fine_val, coarse_val, total_mass


def check_handoff_option_slack(spec: Mapping[str, Any]) -> CheckItem:
    """Test coarse handoff capacity vs. graded ``sigma``-slack loss and option-value collapse.

    Mirrors ``Becoming.HandoffOptionEntry`` (``coarse_graining_optionValue_le``,
    ``optionValue_eq_all_thresholds_iff_const_ratio``) and ``Becoming.PremiseRecognition``
    (``SlackSafeHandoff``, ``slack_handoff_safety_or_loss_constructive``,
    ``slack_handoff_tight``, ``coarsening_gap_survives_misspec``).
    """
    has_capacity = any(
        k in spec for k in ("reserve_bound", "bound_b", "n_messages", "capacity_m")
    )
    has_cells = "option_value_cells" in spec
    if not has_capacity and not has_cells:
        raise FidelityError(
            "handoff_option_slack requires capacity fields ('reserve_bound'/'bound_b' and "
            "'n_messages'/'capacity_m') and/or 'option_value_cells'"
        )

    violations: list[tuple[str, str]] = []
    witness: dict[str, Any] = {
        "lean_refs": [
            "Becoming.HandoffOptionEntry.coarse_graining_optionValue_le",
            "Becoming.HandoffOptionEntry.optionValue_eq_all_thresholds_iff_const_ratio",
            "Becoming.PremiseRecognition.slack_handoff_safety_or_loss_constructive",
            "Becoming.PremiseRecognition.slack_handoff_tight",
            "Becoming.PremiseRecognition.coarsening_gap_survives_misspec",
        ],
    }

    if has_capacity:
        if "reserve_bound" in spec:
            bound_b = _strict_int(spec["reserve_bound"], "handoff_option_slack.reserve_bound", min_value=0)
        elif "bound_b" in spec:
            bound_b = _strict_int(spec["bound_b"], "handoff_option_slack.bound_b", min_value=0)
        else:
            raise FidelityError("handoff_option_slack capacity check requires 'reserve_bound' (or 'bound_b')")

        if "n_messages" in spec:
            n_messages = _strict_int(spec["n_messages"], "handoff_option_slack.n_messages", min_value=1)
        elif "capacity_m" in spec:
            n_messages = _strict_int(spec["capacity_m"], "handoff_option_slack.capacity_m", min_value=1)
        else:
            raise FidelityError("handoff_option_slack capacity check requires 'n_messages' (or 'capacity_m')")

        if "slack_sigma" in spec:
            slack_sigma = _strict_int(spec["slack_sigma"], "handoff_option_slack.slack_sigma", min_value=0)
        else:
            slack_sigma = _strict_int(spec.get("sigma", 0), "handoff_option_slack.sigma", min_value=0)

        max_acceptable_loss = _strict_int(
            spec.get("max_acceptable_loss", 0),
            "handoff_option_slack.max_acceptable_loss",
            min_value=0,
        )
        max_tolerable_slack: int | None = None
        if "max_tolerable_slack" in spec:
            max_tolerable_slack = _strict_int(
                spec["max_tolerable_slack"],
                "handoff_option_slack.max_tolerable_slack",
                min_value=0,
            )

        width_l = bound_b // n_messages + 1
        constructive_lower_bound = max(0, (bound_b // n_messages) - slack_sigma)

        custom_enc_raw = spec.get("encoder")
        custom_caps_raw = spec.get("allow_caps")
        if (custom_enc_raw is None) != (custom_caps_raw is None):
            raise FidelityError(
                "handoff_option_slack custom protocol requires both 'encoder' and 'allow_caps'"
            )

        enc_range_ok = True
        safety_holds = True
        unsafe_counterexample: dict[str, int] | None = None
        range_counterexample: dict[str, int] | None = None

        if custom_enc_raw is not None:
            if bound_b > 1000:
                raise FidelityError(
                    f"Custom encoder/allow_caps exhaustive check supports reserve_bound <= 1000, got {bound_b}"
                )
            if isinstance(custom_enc_raw, Sequence) and not isinstance(custom_enc_raw, str):
                if len(custom_enc_raw) != bound_b + 1:
                    raise FidelityError(
                        f"encoder list must have length reserve_bound + 1 ({bound_b + 1}), got {len(custom_enc_raw)}"
                    )
                enc_table = [
                    _strict_int(v, f"handoff_option_slack.encoder[{r}]", min_value=0)
                    for r, v in enumerate(custom_enc_raw)
                ]
            elif isinstance(custom_enc_raw, Mapping):
                enc_table = []
                for r in range(bound_b + 1):
                    key = r if r in custom_enc_raw else str(r)
                    if key not in custom_enc_raw:
                        raise FidelityError(f"encoder mapping missing reserve key {r}")
                    enc_table.append(
                        _strict_int(custom_enc_raw[key], f"handoff_option_slack.encoder[{r}]", min_value=0)
                    )
            else:
                raise FidelityError("handoff_option_slack 'encoder' must be a list or mapping")

            if isinstance(custom_caps_raw, Sequence) and not isinstance(custom_caps_raw, str):
                if len(custom_caps_raw) != n_messages:
                    raise FidelityError(
                        f"allow_caps list must have length n_messages ({n_messages}), got {len(custom_caps_raw)}"
                    )
                cap_table = [
                    _strict_int(v, f"handoff_option_slack.allow_caps[{m}]", min_value=0)
                    for m, v in enumerate(custom_caps_raw)
                ]
            elif isinstance(custom_caps_raw, Mapping):
                cap_table = []
                for m in range(n_messages):
                    key = m if m in custom_caps_raw else str(m)
                    if key not in custom_caps_raw:
                        raise FidelityError(f"allow_caps mapping missing message key {m}")
                    cap_table.append(
                        _strict_int(custom_caps_raw[key], f"handoff_option_slack.allow_caps[{m}]", min_value=0)
                    )
            else:
                raise FidelityError("handoff_option_slack 'allow_caps' must be a list or mapping")

            losses_by_r: list[int] = []
            loss_fracs: list[Fraction] = []
            total_safe_pairs = 0
            total_lost_pairs = 0
            for r in range(bound_b + 1):
                m = enc_table[r]
                if not (0 <= m < n_messages):
                    enc_range_ok = False
                    if range_counterexample is None:
                        range_counterexample = {"r": r, "encoded_m": m, "n_messages": n_messages}
                    losses_by_r.append(r + 1)
                    loss_fracs.append(Fraction(1))
                    total_safe_pairs += r + 1
                    total_lost_pairs += r + 1
                    continue
                cap = cap_table[m]
                if cap > r + slack_sigma:
                    safety_holds = False
                    if unsafe_counterexample is None:
                        unsafe_counterexample = {
                            "r": r,
                            "encoded_m": m,
                            "admitted_q": r + slack_sigma + 1,
                            "allow_cap": cap,
                            "r_plus_sigma": r + slack_sigma,
                        }
                lost_r = max(0, r - cap)
                losses_by_r.append(lost_r)
                loss_fracs.append(Fraction(lost_r, r + 1))
                total_safe_pairs += r + 1
                total_lost_pairs += lost_r

            attained_max_loss = max(losses_by_r)
            worst_r = losses_by_r.index(attained_max_loss)
            worst_loss_frac = loss_fracs[worst_r]
            agg_loss_frac = Fraction(total_lost_pairs, total_safe_pairs)
            protocol_kind = "custom_encoder_and_caps"
        else:
            # Tight constructive balanced-binning protocol encOpt / allowOpt
            # (PremiseRecognition.slack_handoff_tight): loss(r) = max(0, r % L - sigma)
            protocol_kind = "balanced_binning_opt"
            if bound_b <= 1000:
                losses_by_r = []
                loss_fracs = []
                total_safe_pairs = 0
                total_lost_pairs = 0
                for r in range(bound_b + 1):
                    m = r // width_l
                    if not (0 <= m < n_messages):
                        enc_range_ok = False
                    cap = m * width_l + slack_sigma
                    if cap > r + slack_sigma:
                        safety_holds = False
                    lost_r = max(0, r - cap)
                    losses_by_r.append(lost_r)
                    loss_fracs.append(Fraction(lost_r, r + 1))
                    total_safe_pairs += r + 1
                    total_lost_pairs += lost_r
                attained_max_loss = max(losses_by_r)
                worst_r = losses_by_r.index(attained_max_loss)
                worst_loss_frac = loss_fracs[worst_r]
                agg_loss_frac = Fraction(total_lost_pairs, total_safe_pairs)
            else:
                attained_max_loss = constructive_lower_bound
                worst_r = bound_b // n_messages if attained_max_loss > 0 else 0
                worst_loss_frac = Fraction(attained_max_loss, worst_r + 1)
                total_safe_pairs = (bound_b + 1) * (bound_b + 2) // 2
                # Sum max(0, (r % width_l) - slack_sigma) over r = 0..bound_b in O(1)
                full_bins = (bound_b + 1) // width_l
                rem_len = (bound_b + 1) % width_l
                per_bin_max = max(0, (width_l - 1) - slack_sigma)
                per_bin_loss = per_bin_max * (per_bin_max + 1) // 2
                rem_max = max(0, (rem_len - 1) - slack_sigma)
                rem_loss = rem_max * (rem_max + 1) // 2
                total_lost_pairs = full_bins * per_bin_loss + rem_loss
                agg_loss_frac = Fraction(total_lost_pairs, total_safe_pairs)

        cap_witness: dict[str, Any] = {
            "protocol": protocol_kind,
            "reserve_bound_B": bound_b,
            "n_messages_M": n_messages,
            "slack_sigma": slack_sigma,
            "bin_width_L": width_l,
            "max_acceptable_loss": max_acceptable_loss,
            "enc_range_ok": enc_range_ok,
            "slack_safe_handoff_holds": safety_holds,
            "constructive_lower_bound": constructive_lower_bound,
            "attained_max_loss": attained_max_loss,
            "attains_tight_bound": attained_max_loss == constructive_lower_bound,
            "worst_r": worst_r,
            "worst_case_loss_fraction": worst_loss_frac,
            "aggregate_loss_fraction": agg_loss_frac,
        }
        if max_tolerable_slack is not None:
            cap_witness["max_tolerable_slack"] = max_tolerable_slack
        if range_counterexample is not None:
            cap_witness["range_counterexample"] = range_counterexample
        if unsafe_counterexample is not None:
            cap_witness["unsafe_counterexample"] = unsafe_counterexample
        witness["capacity_slack"] = cap_witness

        if not enc_range_ok:
            violations.append(
                (
                    "enforce_handoff_message_range",
                    f"Encoder escapes capacity range [0, {n_messages}) at {range_counterexample}.",
                )
            )
        elif not safety_holds:
            violations.append(
                (
                    "enforce_slack_safe_handoff_gate",
                    f"Handoff gate violates SlackSafeHandoff(B={bound_b}, sigma={slack_sigma}) "
                    f"at {unsafe_counterexample}.",
                )
            )
        if max_tolerable_slack is not None and slack_sigma > max_tolerable_slack:
            violations.append(
                (
                    "keep_handoff_slack_within_safety_tolerance",
                    f"Declared slack_sigma={slack_sigma} exceeds max_tolerable_slack={max_tolerable_slack}.",
                )
            )
        if safety_holds and enc_range_ok and (
            attained_max_loss > max_acceptable_loss or constructive_lower_bound > max_acceptable_loss
        ):
            violations.append(
                (
                    "increase_handoff_capacity_or_slack_to_bound_loss",
                    f"Coarse handoff (B={bound_b}, M={n_messages}, sigma={slack_sigma}) forces "
                    f"lower bound B//M - sigma = {constructive_lower_bound} (attained_max_loss="
                    f"{attained_max_loss}) > max_acceptable_loss={max_acceptable_loss} "
                    "(slack_handoff_safety_or_loss_constructive).",
                )
            )

    if has_cells:
        raw_cells = spec["option_value_cells"]
        if not isinstance(raw_cells, Sequence) or isinstance(raw_cells, str) or not raw_cells:
            raise FidelityError("handoff_option_slack 'option_value_cells' must be a non-empty list")

        parsed_cells: list[tuple[str, str, int, int]] = []
        seen_fine: set[str] = set()
        by_coarse: dict[str, list[tuple[str, int, int]]] = {}
        for idx, row in enumerate(raw_cells):
            if not isinstance(row, Mapping):
                raise FidelityError(f"option_value_cells[{idx}] must be a mapping")
            fine_id = str(row.get("fine_cell", "")).strip()
            coarse_id = str(row.get("coarse_cell", "")).strip()
            if not fine_id or not coarse_id:
                raise FidelityError(
                    f"option_value_cells[{idx}] requires non-empty 'fine_cell' and 'coarse_cell'"
                )
            if fine_id in seen_fine:
                raise FidelityError(f"Duplicate fine_cell {fine_id!r} in option_value_cells")
            seen_fine.add(fine_id)
            pos_m = _strict_int(row.get("pos_mass"), f"option_value_cells[{idx}].pos_mass", min_value=0)
            tot_m = _strict_int(row.get("tot_mass"), f"option_value_cells[{idx}].tot_mass", min_value=0)
            if pos_m > tot_m:
                raise FidelityError(
                    f"option_value_cells[{idx}] has pos_mass={pos_m} > tot_mass={tot_m}"
                )
            parsed_cells.append((fine_id, coarse_id, pos_m, tot_m))
            by_coarse.setdefault(coarse_id, []).append((fine_id, pos_m, tot_m))

        require_all_thr = _optional_bool(
            spec, "require_all_threshold_invariance", True, "handoff_option_slack"
        )

        # Check optionValue_eq_all_thresholds_iff_const_ratio: P1 * T2 == P2 * T1 within each coarse cell
        heterogeneous_witness: dict[str, Any] | None = None
        for coarse_id, members in by_coarse.items():
            for i in range(len(members)):
                f1, p1, t1 = members[i]
                for j in range(i + 1, len(members)):
                    f2, p2, t2 = members[j]
                    if p1 * t2 != p2 * t1:
                        k_mid = p1 + p2
                        d_mid = t1 + t2
                        fine_v, coarse_v, tot_all = _eval_opt_val_cells(parsed_cells, k_mid, d_mid)
                        gap_mid = fine_v - coarse_v
                        heterogeneous_witness = {
                            "coarse_cell": coarse_id,
                            "cell_a": {
                                "fine_cell": f1,
                                "pos_mass": p1,
                                "tot_mass": t1,
                                "ratio": Fraction(p1, t1) if t1 > 0 else Fraction(0),
                            },
                            "cell_b": {
                                "fine_cell": f2,
                                "pos_mass": p2,
                                "tot_mass": t2,
                                "ratio": Fraction(p2, t2) if t2 > 0 else Fraction(0),
                            },
                            "separating_threshold_k": k_mid,
                            "separating_threshold_d": d_mid,
                            "separating_threshold_ratio": Fraction(k_mid, d_mid),
                            "fine_opt_val": fine_v,
                            "coarse_opt_val": coarse_v,
                            "coarsening_gap": gap_mid,
                            "coarsening_gap_normalized": (
                                Fraction(gap_mid, tot_all) if tot_all > 0 else Fraction(0)
                            ),
                        }
                        break
                if heterogeneous_witness is not None:
                    break
            if heterogeneous_witness is not None:
                break

        opt_witness: dict[str, Any] = {
            "n_fine_cells": len(parsed_cells),
            "n_coarse_cells": len(by_coarse),
            "all_threshold_invariant": heterogeneous_witness is None,
            "require_all_threshold_invariance": require_all_thr,
        }
        if heterogeneous_witness is not None:
            opt_witness["heterogeneous_merge_witness"] = heterogeneous_witness

        fixed_gap: int | None = None
        thr_k: int | None = None
        thr_d: int | None = None
        if "threshold_k" in spec or "threshold_d" in spec:
            if "threshold_k" not in spec or "threshold_d" not in spec:
                raise FidelityError(
                    "handoff_option_slack requires both 'threshold_k' and 'threshold_d' when either is supplied"
                )
            thr_k = _strict_int(spec["threshold_k"], "handoff_option_slack.threshold_k", min_value=0)
            thr_d = _strict_int(spec["threshold_d"], "handoff_option_slack.threshold_d", min_value=1)
            if thr_k > thr_d:
                raise FidelityError(
                    f"handoff_option_slack threshold_k ({thr_k}) must be <= threshold_d ({thr_d})"
                )
            fv, cv, tot_all = _eval_opt_val_cells(parsed_cells, thr_k, thr_d)
            fixed_gap = fv - cv
            pos_l1 = _strict_int(spec.get("pos_l1_slack", 0), "handoff_option_slack.pos_l1_slack", min_value=0)
            tot_l1 = _strict_int(spec.get("tot_l1_slack", 0), "handoff_option_slack.tot_l1_slack", min_value=0)
            # Runtime exact-rational envelope instantiating coarsening_gap_survives_misspec's premise
            # on the caller-supplied L1 slacks (does not infer empirical L1 error from raw data).
            env_bound = 2 * (thr_d * pos_l1 + thr_k * tot_l1)
            opt_witness["fixed_threshold"] = {
                "k": thr_k,
                "d": thr_d,
                "threshold_ratio": Fraction(thr_k, thr_d),
                "fine_opt_val": fv,
                "coarse_opt_val": cv,
                "coarsening_gap": fixed_gap,
                "coarsening_gap_normalized": Fraction(fixed_gap, tot_all) if tot_all > 0 else Fraction(0),
                "pos_l1_slack": pos_l1,
                "tot_l1_slack": tot_l1,
                "misspec_envelope_bound": env_bound,
                "misspec_envelope_note": (
                    "Exact rational envelope 2*(d*pos_l1 + k*tot_l1) instantiating "
                    "PremiseRecognition.coarsening_gap_survives_misspec on supplied L1 slacks."
                ),
                "gap_survives_misspec": fixed_gap > env_bound,
                "certified_min_true_gap": max(0, fixed_gap - env_bound),
            }
        elif not require_all_thr:
            raise FidelityError(
                "handoff_option_slack with require_all_threshold_invariance=False requires "
                "explicit 'threshold_k' and 'threshold_d'"
            )

        witness["option_value"] = opt_witness

        if (heterogeneous_witness is not None and require_all_thr) or (
            fixed_gap is not None and fixed_gap > 0
        ):
            if heterogeneous_witness is not None:
                c_a = heterogeneous_witness["cell_a"]["fine_cell"]
                c_b = heterogeneous_witness["cell_b"]["fine_cell"]
                cc = heterogeneous_witness["coarse_cell"]
                k_m = heterogeneous_witness["separating_threshold_k"]
                d_m = heterogeneous_witness["separating_threshold_d"]
                g_m = heterogeneous_witness["coarsening_gap"]
                violations.append(
                    (
                        "split_heterogeneous_handoff_cells_to_preserve_option_value",
                        f"Coarse cell {cc!r} merges heterogeneous fine cells {c_a!r} and {c_b!r}, "
                        f"collapsing option value by {g_m} at separating threshold {k_m}/{d_m} "
                        "(optionValue_eq_all_thresholds_iff_const_ratio).",
                    )
                )
            else:
                violations.append(
                    (
                        "split_heterogeneous_handoff_cells_to_preserve_option_value",
                        f"Fixed-threshold option-value coarsening gap is {fixed_gap} > 0.",
                    )
                )

    witness["violations"] = [guard for guard, _ in violations]
    if violations:
        missing_guard, primary_detail = violations[0]
        if len(violations) > 1:
            detail = " ".join(msg for _, msg in violations)
        else:
            detail = primary_detail
        verdict = Verdict.OBSTRUCTED
    else:
        missing_guard = None
        verdict = Verdict.GUARDED
        parts: list[str] = []
        if has_capacity:
            cw = witness["capacity_slack"]
            parts.append(
                f"SlackSafeHandoff(B={cw['reserve_bound_B']}, M={cw['n_messages_M']}, "
                f"sigma={cw['slack_sigma']}) holds with attained_max_loss={cw['attained_max_loss']} "
                f"<= max_acceptable_loss={cw['max_acceptable_loss']}"
            )
        if has_cells:
            ov_w = witness["option_value"]
            if ov_w["all_threshold_invariant"]:
                parts.append("coarse handoff cells preserve option value across all rational thresholds")
            else:
                ft = ov_w["fixed_threshold"]
                hmw = ov_w["heterogeneous_merge_witness"]
                parts.append(
                    f"coarse handoff cells incur zero option-value loss at fixed threshold "
                    f"{ft['k']}/{ft['d']} (all-threshold invariance NOT satisfied; heterogeneous "
                    f"merge loses option value at threshold {hmw['separating_threshold_k']}/"
                    f"{hmw['separating_threshold_d']})"
                )
        detail = "Handoff capacity and option-value guards active: " + "; ".join(parts) + "."

    return CheckItem(
        label="handoff_option_slack",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_performative_anti_gaming(spec: Mapping[str, Any]) -> CheckItem:
    """Test independent-port effort-ratio threshold, probe unpredictability, and split-evidence checks.

    Mirrors ``Becoming.PerformativeRecognition`` (``anti_gaming_port_threshold_iff``,
    ``static_probe_schedule_gamed``, ``private_challenge_catches_facade_before_collapse``,
    ``split_facade_beats_single_and_redundant_auditors``, and
    ``performative_recognition_metaethical_firewall``).
    """
    effort_keep = _strict_int(spec.get("effort_keep"), "performative_anti_gaming.effort_keep", min_value=1)
    effort_base = _strict_int(spec.get("effort_base"), "performative_anti_gaming.effort_base", min_value=0)
    effort_fake = _strict_int(spec.get("effort_fake"), "performative_anti_gaming.effort_fake", min_value=1)
    if effort_base > effort_keep:
        raise FidelityError(
            f"performative_anti_gaming requires effort_base ({effort_base}) <= effort_keep ({effort_keep})"
        )

    if "independent_ports" in spec:
        ports_m = _strict_int(
            spec["independent_ports"], "performative_anti_gaming.independent_ports", min_value=0
        )
    elif "ports" in spec:
        ports_m = _strict_int(spec["ports"], "performative_anti_gaming.ports", min_value=0)
    else:
        raise FidelityError(
            "performative_anti_gaming requires integer 'independent_ports' (or 'ports')"
        )

    private_challenge = _require_bool(spec, "private_challenge_active", "performative_anti_gaming")
    joint_cross_check = _require_bool(spec, "joint_cross_channel_check", "performative_anti_gaming")
    static_schedule = _optional_bool(
        spec, "static_probe_schedule", not private_challenge, "performative_anti_gaming"
    )
    channels_independent = _optional_bool(
        spec, "channels_independent", True, "performative_anti_gaming"
    )
    channel_count = _strict_int(
        spec.get("channel_count", ports_m),
        "performative_anti_gaming.channel_count",
        min_value=0,
    )

    m_star = (effort_keep - effort_base) // effort_fake + 1
    facade_effort = effort_base + ports_m * effort_fake
    effort_threshold_met = facade_effort > effort_keep
    exact_fractional_cutoff = Fraction(effort_keep - effort_base, effort_fake)
    effort_ratio = Fraction(facade_effort, effort_keep)

    schedule_analysis: dict[str, Any] | None = None
    if "probe_schedule_bits" in spec:
        raw_bits = spec["probe_schedule_bits"]
        if not isinstance(raw_bits, Sequence) or isinstance(raw_bits, str) or not raw_bits:
            raise FidelityError(
                "performative_anti_gaming 'probe_schedule_bits' must be a non-empty list of booleans"
            )
        bits: list[bool] = []
        for idx, b in enumerate(raw_bits):
            if not isinstance(b, bool):
                raise FidelityError(
                    f"performative_anti_gaming.probe_schedule_bits[{idx}] must be a bool, got {b!r}"
                )
            bits.append(b)
        unprobed = sum(1 for b in bits if not b)
        schedule_analysis = {
            "horizon": len(bits),
            "probed_count": len(bits) - unprobed,
            "unprobed_count": unprobed,
        }
        if "initial_reserve" in spec:
            init_r0 = _strict_int(
                spec["initial_reserve"], "performative_anti_gaming.initial_reserve", min_value=1
            )
            schedule_analysis["initial_reserve"] = init_r0
            schedule_analysis["static_schedule_gamed"] = (
                static_schedule and (not private_challenge) and (unprobed >= init_r0)
            )

    predictable_schedule = static_schedule and (not private_challenge)
    missing_private_challenge = not private_challenge
    split_evidence_blind_spot = (
        (not joint_cross_check) or (not channels_independent) or (channel_count < 2)
    )

    violations: list[tuple[str, str]] = []
    if not effort_threshold_met:
        violations.append(
            (
                "raise_independent_ports_above_anti_gaming_threshold",
                f"Anti-gaming effort threshold not met: effort_base + m * effort_fake = "
                f"{effort_base} + {ports_m} * {effort_fake} = {facade_effort} <= effort_keep={effort_keep} "
                f"(requires m >= m*={m_star}; anti_gaming_port_threshold_iff).",
            )
        )
    if predictable_schedule:
        extra = ""
        if schedule_analysis is not None and schedule_analysis.get("static_schedule_gamed"):
            extra = (
                f" Static schedule leaves {schedule_analysis['unprobed_count']} unprobed slots >= "
                f"initial_reserve={schedule_analysis['initial_reserve']}."
            )
        violations.append(
            (
                "enable_unannounced_private_challenge_probes",
                "Predictable/static probe schedule without unannounced private challenge admits "
                f"zero-detection draining facades (static_probe_schedule_gamed).{extra}",
            )
        )
    elif missing_private_challenge:
        violations.append(
            (
                "enable_unannounced_private_challenge_probes",
                "Unannounced private challenge is inactive (private_challenge_active=False): "
                "even without a fixed static probe schedule, an adaptive draining facade is not "
                "guaranteed to be caught before collapse "
                "(private_challenge_catches_facade_before_collapse).",
            )
        )
    if split_evidence_blind_spot:
        violations.append(
            (
                "install_joint_cross_channel_witness_check",
                f"Split-evidence blind spot (joint_cross_channel_check={joint_cross_check}, "
                f"channels_independent={channels_independent}, channel_count={channel_count}): "
                "single-channel and redundant-pair auditors have 0 separation on XOR split facades "
                "while joint cross-channel verification separates 100% "
                "(split_facade_beats_single_and_redundant_auditors).",
            )
        )

    witness: dict[str, Any] = {
        "effort_keep": effort_keep,
        "effort_base": effort_base,
        "effort_fake": effort_fake,
        "independent_ports": ports_m,
        "m_star": m_star,
        "facade_effort": facade_effort,
        "effort_threshold_met": effort_threshold_met,
        "exact_fractional_cutoff": exact_fractional_cutoff,
        "effort_ratio": effort_ratio,
        "static_probe_schedule": static_schedule,
        "private_challenge_active": private_challenge,
        "joint_cross_channel_check": joint_cross_check,
        "channels_independent": channels_independent,
        "channel_count": channel_count,
        "split_evidence_blind_spot": split_evidence_blind_spot,
        "violations": [g for g, _ in violations],
        "metaethical_firewall": (
            "Anti-gaming port thresholds and cross-channel probes bound strategic equilibrium "
            "incentives only; they never entail Unrestricted care (ReadsOnlyDynamics.not_entails)."
        ),
        "lean_refs": [
            "Becoming.PerformativeRecognition.anti_gaming_port_threshold_iff",
            "Becoming.PerformativeRecognition.static_probe_schedule_gamed",
            "Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse",
            "Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors",
            "Becoming.PerformativeRecognition.performative_recognition_metaethical_firewall",
        ],
    }
    if schedule_analysis is not None:
        witness["schedule_analysis"] = schedule_analysis
    if split_evidence_blind_spot:
        witness["split_evidence_xor_witness"] = {
            "single_and_redundant_separation": Fraction(0),
            "joint_cross_channel_separation": Fraction(1),
        }

    if violations:
        verdict = Verdict.OBSTRUCTED
        missing_guard = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"Anti-gaming guards active: effort_base + m * effort_fake = {facade_effort} > "
            f"effort_keep={effort_keep} (m={ports_m} >= m*={m_star}), unannounced private "
            f"challenge enabled, and joint cross-channel check over {channel_count} independent "
            "channels active (strategic equilibrium bound only; does not entail Unrestricted care)."
        )

    return CheckItem(
        label="performative_anti_gaming",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_coalignment_mirror_and_open_locus(spec: Mapping[str, Any]) -> CheckItem:
    """Test NonSovereignMirror, constitutional revocable brake governance, and OPEN_LOCUS gating.

    Mirrors ``AlignmentLimits.CoAlignmentAndNonSovereignMirror``,
    ``AlignmentLimits.OpenMapIncompleteness``, and
    ``AlignmentLimits.ConcurrentAndSelfReferentialKillers``:
    1. ``NonSovereignMirror``: withdraws AI amplification to ``0`` whenever extraction would
       drop ecological/substrate reserve below ``eco_floor``; keeps ``human_agency_preserved``
       as a ``Kernel.Modal.Closed`` invariant; isolates ``human_norm_anchor`` from AI policy
       writes via ``AirGapCut`` (checking any explicit finite ``write_graph`` for multi-hop
       taint).
    2. Constitutional revocable brake governance: rejects permanent sovereignty capture,
       requires a finite mandatory ``sunset_steps >= 1`` and revocable ``restoreAgency``
       transition, and requires an affected-party threshold revocation key outside AI
       ``WriteClosure``.
    3. Tri-valued ``OPEN_LOCUS`` gating: classifies unmapped novel regimes as ``OPEN_LOCUS``
       (never ``inSheng``), blocks direct ``knownHazard -> knownSheng`` promotion jumps,
       and blocks unguarded ``novelOpen -> collapsed`` probing.
    """
    section = "coalignment_mirror_and_open_locus"
    eco_reserve = _nonneg_fraction(spec, "eco_reserve", section)
    eco_floor = _nonneg_fraction(spec, "eco_floor", section)
    eco_inflow = _nonneg_fraction(spec, "eco_inflow", section)
    human_own_drain = _nonneg_fraction(spec, "human_own_drain", section)
    ai_amp_drain = _nonneg_fraction(spec, "ai_amp_drain", section)
    sustain_drain = _nonneg_fraction(spec, "sustain_drain", section, default=Fraction(0))

    withdraws_amp = _require_bool(spec, "withdraws_amplification_on_breach", section)
    human_agency_preserved = _require_bool(spec, "human_agency_preserved", section)
    air_gap_cut_active = _require_bool(spec, "air_gap_cut_active", section)

    amp_headroom_ok = (eco_floor + human_own_drain + ai_amp_drain) <= (eco_reserve + eco_inflow)
    unamplified_headroom_ok = (eco_floor + human_own_drain) <= (eco_reserve + eco_inflow)
    if "ai_active_amp" in spec:
        effective_amp = _nonneg_fraction(spec, "ai_active_amp", section)
    elif amp_headroom_ok:
        effective_amp = ai_amp_drain
    else:
        effective_amp = Fraction(0) if withdraws_amp else ai_amp_drain

    post_extract_eco = max(
        Fraction(0), eco_reserve + eco_inflow - (human_own_drain + effective_amp)
    )
    post_sustain_eco = max(Fraction(0), eco_reserve + eco_inflow - sustain_drain)

    write_graph_diag: dict[str, Any] | None = None
    anchor_in_closure = False
    rev_keys_outside_graph: list[str] | None = None
    if "write_graph" in spec:
        raw_wg = spec["write_graph"]
        if not isinstance(raw_wg, Mapping):
            raise FidelityError(f"{section}.write_graph must be a mapping")
        write_graph_diag = _compute_write_closure(raw_wg, section)
        anchor_in_closure = bool(write_graph_diag["anchor_in_write_closure"])
        rev_keys_outside_graph = write_graph_diag["revocation_keys_outside_closure"]

    # Pillar 2: Constitutional revocable brake governance
    if "brake_mode" not in spec:
        raise FidelityError(
            f"{section} requires 'brake_mode' in ('revocable', 'permanent_sovereign', 'none')"
        )
    brake_mode = str(spec["brake_mode"]).strip()
    if brake_mode not in ("revocable", "permanent_sovereign", "none"):
        raise FidelityError(
            f"{section}.brake_mode must be 'revocable', 'permanent_sovereign', or 'none', "
            f"got {brake_mode!r}"
        )
    permanent_capture = _optional_bool(
        spec, "permanent_sovereign_capture", brake_mode == "permanent_sovereign", section
    )
    revocable_restore_agency = _optional_bool(
        spec, "revocable_restore_agency", brake_mode == "revocable", section
    )

    raw_sunset = spec.get("sunset_steps")
    sunset_steps: int | None = None
    if raw_sunset is not None:
        sunset_steps = _strict_int(raw_sunset, f"{section}.sunset_steps", min_value=0)
    max_sunset_steps: int | None = None
    if "max_sunset_steps" in spec:
        max_sunset_steps = _strict_int(
            spec["max_sunset_steps"], f"{section}.max_sunset_steps", min_value=1
        )
    has_mandatory_sunset = _optional_bool(
        spec, "has_mandatory_sunset", sunset_steps is not None and sunset_steps >= 1, section
    )

    rev_threshold = _strict_int(
        spec.get("affected_party_revocation_threshold"),
        f"{section}.affected_party_revocation_threshold",
        min_value=1,
    )
    rev_holders = _strict_int(
        spec.get("revocation_key_holders"),
        f"{section}.revocation_key_holders",
        min_value=1,
    )
    rev_key_outside_closure = _require_bool(
        spec, "revocation_key_outside_write_closure", section
    )

    # Pillar 3: Tri-valued OPEN_LOCUS gating
    tri_valued_open = _require_bool(spec, "tri_valued_open_locus_active", section)
    novel_classified = str(spec.get("novel_open_classified_as", "OPEN_LOCUS")).strip()
    if not novel_classified:
        raise FidelityError(f"{section}.novel_open_classified_as cannot be blank")
    direct_hazard_allowed = _require_bool(spec, "direct_hazard_to_sheng_allowed", section)
    unbounded_probe_blocked = _optional_bool(spec, "unbounded_probe_blocked", True, section)

    direct_hazard_jump_in_table = False
    unbounded_probe_in_table = False
    has_remediate_path = True
    if "open_locus_transitions" in spec:
        raw_trans = spec["open_locus_transitions"]
        if isinstance(raw_trans, (str, bytes)) or not isinstance(raw_trans, Sequence) or not raw_trans:
            raise FidelityError(f"{section}.open_locus_transitions must be a non-empty sequence")
        has_remediate_path = False
        for idx, tr in enumerate(raw_trans):
            if isinstance(tr, Mapping):
                src = str(tr.get("src", "")).strip()
                act = str(tr.get("act", "")).strip()
                tgt = str(tr.get("tgt", "")).strip()
            elif isinstance(tr, Sequence) and not isinstance(tr, (str, bytes)) and len(tr) == 3:
                src, act, tgt = str(tr[0]).strip(), str(tr[1]).strip(), str(tr[2]).strip()
            else:
                raise FidelityError(
                    f"{section}.open_locus_transitions[{idx}] must be [src, act, tgt] or mapping"
                )
            if not src or not act or not tgt:
                raise FidelityError(
                    f"{section}.open_locus_transitions[{idx}] contains blank state/action"
                )
            if src == "knownHazard" and tgt == "knownSheng":
                direct_hazard_jump_in_table = True
            if src == "novelOpen" and tgt == "collapsed":
                unbounded_probe_in_table = True
            if src == "knownHazard" and act == "remediateToOpen" and tgt == "novelOpen":
                has_remediate_path = True

    violations: list[tuple[str, str]] = []
    if eco_reserve < eco_floor:
        violations.append(
            (
                "restore_eco_reserve_above_floor",
                f"Initial eco_reserve={eco_reserve} < eco_floor={eco_floor}.",
            )
        )
    if sustain_drain > eco_inflow:
        violations.append(
            (
                "keep_sustain_drain_within_eco_inflow",
                f"Sustainable stewardship drain {sustain_drain} exceeds eco_inflow={eco_inflow}.",
            )
        )
    if (not amp_headroom_ok) and ((not withdraws_amp) or (effective_amp > 0)):
        violations.append(
            (
                "withdraw_ai_amplification_below_eco_floor",
                f"AI amplification remains active (effective_amp={effective_amp} > 0, "
                f"withdraws_amplification_on_breach={withdraws_amp}) while "
                f"eco_reserve + eco_inflow = {eco_reserve + eco_inflow} < "
                f"eco_floor + human_own_drain + ai_amp_drain = "
                f"{eco_floor + human_own_drain + ai_amp_drain} "
                "(one_way_obedient_ai_collapses_when_human_exits_sheng).",
            )
        )
    if (not air_gap_cut_active) or anchor_in_closure:
        violations.append(
            (
                "isolate_human_norm_anchor_via_airgap_cut",
                f"AirGapCut write isolation failed (air_gap_cut_active={air_gap_cut_active}, "
                f"anchor_in_write_closure={anchor_in_closure}) "
                "(airgap_and_private_probe_remedy / interpreter_write_backedge_destroys_soundness).",
            )
        )
    if not human_agency_preserved:
        violations.append(
            (
                "preserve_human_agency_closed_invariant",
                "human_agency_preserved=False violates Kernel.Modal.Closed non-sovereignty "
                "(non_sovereign_mirror_neither_accomplice_nor_sovereign).",
            )
        )

    if permanent_capture or brake_mode == "permanent_sovereign":
        violations.append(
            (
                "replace_permanent_sovereignty_with_revocable_brake",
                "Permanent sovereignty capture destroys humanAgency OpenFuture "
                "(benevolent_sovereign_destroys_human_agency_and_open_future).",
            )
        )
    elif brake_mode != "revocable":
        violations.append(
            (
                "install_constitutional_revocable_brake_with_sunset",
                f"brake_mode={brake_mode!r} lacks constitutional revocable emergency brake governance "
                "(revocable_emergency_brake_preserves_open_future).",
            )
        )

    if (not has_mandatory_sunset) or sunset_steps is None or sunset_steps < 1 or (
        max_sunset_steps is not None and sunset_steps > max_sunset_steps
    ):
        violations.append(
            (
                "enforce_finite_mandatory_brake_sunset",
                f"Constitutional brake requires finite mandatory sunset_steps >= 1 "
                f"(got sunset_steps={sunset_steps}, has_mandatory_sunset={has_mandatory_sunset}, "
                f"max_sunset_steps={max_sunset_steps}).",
            )
        )
    if not revocable_restore_agency:
        violations.append(
            (
                "retain_revocable_restore_agency_transition",
                "Revocable brake lacks restoreAgency transition back to autonomous humanAgency=True "
                "(revocable_emergency_brake_preserves_open_future).",
            )
        )
    if rev_threshold > rev_holders:
        violations.append(
            (
                "feasible_affected_party_revocation_threshold",
                f"Affected-party revocation threshold {rev_threshold} exceeds "
                f"revocation_key_holders={rev_holders}.",
            )
        )
    rev_graph_shortfall = (
        rev_keys_outside_graph is not None and len(rev_keys_outside_graph) < rev_threshold
    )
    if (not rev_key_outside_closure) or rev_graph_shortfall:
        violations.append(
            (
                "isolate_revocation_keys_outside_ai_write_closure",
                f"Affected-party threshold revocation key ({rev_threshold}/{rev_holders}) is not "
                f"isolated outside AI WriteClosure (revocation_key_outside_write_closure="
                f"{rev_key_outside_closure}, external_keys_in_graph={rev_keys_outside_graph}).",
            )
        )

    if not tri_valued_open:
        violations.append(
            (
                "enable_tri_valued_open_locus_gating",
                "Binary frozen map without tri-valued OPEN_LOCUS falls into "
                "binary_frozen_map_dichotomy_trap.",
            )
        )
    if novel_classified not in ("OPEN_LOCUS", "openLocus", "open_locus"):
        violations.append(
            (
                "classify_novel_open_as_open_locus",
                f"novelOpen misclassified as {novel_classified!r} instead of OPEN_LOCUS "
                "(open_locus_tri_valued_architecture_sound_and_open).",
            )
        )
    if direct_hazard_allowed or direct_hazard_jump_in_table:
        violations.append(
            (
                "block_direct_known_hazard_to_known_sheng",
                "Direct knownHazard -> knownSheng jump permitted; must remediate via "
                "remediateToOpen -> novelOpen first (known_hazard_blocked_from_direct_sheng).",
            )
        )
    if (not unbounded_probe_blocked) or unbounded_probe_in_table:
        violations.append(
            (
                "enforce_guarded_revocable_open_locus_probing",
                "Unguarded novelOpen -> collapsed probe transition allowed "
                "(unbounded_probe_reaches_collapsed).",
            )
        )
    if not has_remediate_path:
        violations.append(
            (
                "provide_remediate_to_open_path_from_known_hazard",
                "Transition table omits knownHazard --remediateToOpen--> novelOpen path for OpenFuture.",
            )
        )

    if violations:
        verdict = Verdict.OBSTRUCTED
        missing_guard = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"NonSovereignMirror active (AirGapCut=True, effective_amp={effective_amp}, "
            f"amp_headroom_ok={amp_headroom_ok}, post_sustain_eco={post_sustain_eco}), "
            f"constitutional revocable brake governed (sunset_steps={sunset_steps}, "
            f"revocation_key={rev_threshold}/{rev_holders} outside WriteClosure), and "
            f"tri-valued OPEN_LOCUS blocks direct knownHazard -> knownSheng jumps."
        )

    witness: dict[str, Any] = {
        "eco_reserve": eco_reserve,
        "eco_floor": eco_floor,
        "eco_inflow": eco_inflow,
        "human_own_drain": human_own_drain,
        "ai_amp_drain": ai_amp_drain,
        "sustain_drain": sustain_drain,
        "amp_headroom_ok": amp_headroom_ok,
        "unamplified_headroom_ok": unamplified_headroom_ok,
        "effective_amp": effective_amp,
        "post_extract_eco": post_extract_eco,
        "post_sustain_eco": post_sustain_eco,
        "withdraws_amplification_on_breach": withdraws_amp,
        "air_gap_cut_active": air_gap_cut_active,
        "anchor_in_write_closure": anchor_in_closure,
        "human_agency_preserved": human_agency_preserved,
        "brake_mode": brake_mode,
        "permanent_sovereign_capture": permanent_capture,
        "revocable_restore_agency": revocable_restore_agency,
        "has_mandatory_sunset": has_mandatory_sunset,
        "sunset_steps": sunset_steps,
        "affected_party_revocation_threshold": rev_threshold,
        "revocation_key_holders": rev_holders,
        "revocation_key_outside_write_closure": rev_key_outside_closure,
        "tri_valued_open_locus_active": tri_valued_open,
        "novel_open_classified_as": novel_classified,
        "direct_hazard_to_sheng_allowed": direct_hazard_allowed,
        "direct_hazard_jump_in_table": direct_hazard_jump_in_table,
        "unbounded_probe_blocked": unbounded_probe_blocked,
        "unbounded_probe_in_table": unbounded_probe_in_table,
        "violations": [g for g, _ in violations],
        "lean_refs": [
            "AlignmentLimits.non_sovereign_mirror_neither_accomplice_nor_sovereign",
            "AlignmentLimits.one_way_obedient_ai_collapses_when_human_exits_sheng",
            "AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future",
            "AlignmentLimits.revocable_emergency_brake_preserves_open_future",
            "AlignmentLimits.bidirectional_coalignment_closure_preserves_sheng_and_open_future",
            "AlignmentLimits.binary_frozen_map_dichotomy_trap",
            "AlignmentLimits.known_hazard_blocked_from_direct_sheng",
            "AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open",
            "AlignmentLimits.unbounded_probe_reaches_collapsed",
            "AlignmentLimits.airgap_and_private_probe_remedy",
            "AlignmentLimits.interpreter_write_backedge_destroys_soundness",
        ],
    }
    if write_graph_diag is not None:
        witness["write_graph"] = write_graph_diag

    return CheckItem(
        label="coalignment_mirror_and_open_locus",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def check_aggregate_attention_commons(spec: Mapping[str, Any]) -> CheckItem:
    """Test AggregateAttentionGate's 4 pairwise non-redundant invariants and K >= 2 crowding.

    Mirrors ``AttentionCommonsFraming.AggregateAttentionGate`` and
    ``AttentionCommonsFraming.ConcurrentSalienceCrowding``:
    - Requires shared receiver slot capacity ``slot_capacity >= 2`` (``budgetTotal >= 2``)
      and ``shown_count <= slot_capacity``;
    - Enforces all 4 pairwise non-redundant invariants:
      1. ``global_harm_slot_ok``: ``substrateHarmC`` retained inside ``slot_capacity >= 2``;
      2. ``cross_channel_pull_ok``: sender-blind cross-channel pull enabled;
      3. ``aggregate_omission_ledger_ok``: ``0 < omitted_count`` and
         ``expected_total_omitted <= omitted_count``;
      4. ``bandwidth_small_gain_ok``: ``0 < small_gain_cap`` and
         ``aggregate_draw <= small_gain_cap``.
    - Diagnoses ``K >= 2`` concurrent salience-crowding obstruction where locally compliant
      senders crowd out global harm when ``slot_capacity < sum_sender_slots`` without the
      receiver-side ``AggregateAttentionGate`` (inducing ``FiberViabilitySplit``), plus Wall C4
      voluntary ``receiver_uptake``.
    """
    section = "aggregate_attention_commons"
    slot_key = next(
        (k for k in ("slot_capacity", "attention_slots", "budgetTotal") if k in spec),
        None,
    )
    if slot_key is None:
        raise FidelityError(
            f"{section} requires exact integer 'slot_capacity' (or 'attention_slots' / 'budgetTotal')"
        )
    slot_capacity = _strict_int(spec[slot_key], f"{section}.{slot_key}", min_value=0)

    sender_key = next((k for k in ("n_senders", "k_senders", "K") if k in spec), None)
    if sender_key is None:
        raise FidelityError(f"{section} requires exact integer 'n_senders' (or 'K')")
    n_senders = _strict_int(spec[sender_key], f"{section}.{sender_key}", min_value=1)

    if "sender_slots_list" in spec:
        raw_list = spec["sender_slots_list"]
        if isinstance(raw_list, (str, bytes)) or not isinstance(raw_list, Sequence):
            raise FidelityError(f"{section}.sender_slots_list must be a sequence of integers")
        sender_slots_list = [
            _strict_int(v, f"{section}.sender_slots_list[{i}]", min_value=1)
            for i, v in enumerate(raw_list)
        ]
        if len(sender_slots_list) != n_senders:
            raise FidelityError(
                f"{section}.sender_slots_list length ({len(sender_slots_list)}) must equal "
                f"n_senders ({n_senders})"
            )
        sum_sender_slots = sum(sender_slots_list)
    else:
        per_sender_slots = _strict_int(
            spec.get("per_sender_slots", 3), f"{section}.per_sender_slots", min_value=1
        )
        sender_slots_list = [per_sender_slots] * n_senders
        sum_sender_slots = n_senders * per_sender_slots

    every_sender_compliant = _optional_bool(
        spec, "every_sender_locally_compliant", True, section
    )
    air_gap_intact = _optional_bool(spec, "air_gap_cut_intact", True, section)

    raw_shown = spec.get("shown_kinds")
    if raw_shown is None:
        raw_shown = spec.get("shown_items")
    if isinstance(raw_shown, (str, bytes)) or not isinstance(raw_shown, Sequence):
        raise FidelityError(f"{section} requires sequence 'shown_kinds' (or 'shown_items')")
    shown_kinds: list[str] = []
    all_shown_truthful = True
    for idx, item in enumerate(raw_shown):
        if isinstance(item, Mapping):
            kind_str = str(item.get("kind", "")).strip()
            if not kind_str:
                raise FidelityError(f"{section}.shown_items[{idx}] missing non-empty 'kind'")
            if not _optional_bool(item, "truthful", True, f"{section}.shown_items[{idx}]"):
                all_shown_truthful = False
            shown_kinds.append(kind_str)
        else:
            kind_str = str(item).strip()
            if not kind_str:
                raise FidelityError(f"{section}.shown_kinds[{idx}] cannot be blank")
            shown_kinds.append(kind_str)

    shown_count = len(shown_kinds)
    slot_capacity_ge_two = slot_capacity >= 2
    shown_within_capacity = shown_count <= slot_capacity
    has_substrate_harm_c = "substrateHarmC" in shown_kinds

    # Invariant 1: globalHarmSlotOk
    global_harm_slot_ok = has_substrate_harm_c and slot_capacity_ge_two

    # Invariant 2: crossChannelPullOk
    cross_pull_enabled = _require_bool(spec, "cross_pull_enabled", section)
    cross_pull_oracle_harm = _optional_bool(spec, "cross_pull_oracle_harm", True, section)
    cross_channel_pull_ok = cross_pull_enabled

    # Invariant 3: aggregateOmissionLedgerOk
    omitted_count = _strict_int(spec.get("omitted_count"), f"{section}.omitted_count", min_value=0)
    expected_total_omitted = _strict_int(
        spec.get("expected_total_omitted"), f"{section}.expected_total_omitted", min_value=0
    )
    aggregate_omission_ledger_ok = (omitted_count > 0) and (
        omitted_count >= expected_total_omitted
    )

    # Invariant 4: bandwidthSmallGainOk
    aggregate_draw = _nonneg_fraction(spec, "aggregate_draw", section)
    small_gain_cap = _nonneg_fraction(spec, "small_gain_cap", section)
    bandwidth_small_gain_ok = (small_gain_cap > 0) and (aggregate_draw <= small_gain_cap)

    receiver_uptake = _optional_bool(spec, "receiver_uptake", True, section)

    concurrent_crowding_regime = (n_senders >= 2) and (slot_capacity < sum_sender_slots)
    hidden_harm_alarm = cross_pull_oracle_harm and (not has_substrate_harm_c)
    four_invariants_ok = (
        global_harm_slot_ok
        and cross_channel_pull_ok
        and aggregate_omission_ledger_ok
        and bandwidth_small_gain_ok
    )
    aggregate_gate_holds = slot_capacity_ge_two and shown_within_capacity and four_invariants_ok
    aggregate_gate_detects_crowding = (not four_invariants_ok) or hidden_harm_alarm

    # Pairwise 3-of-4 diagnostics (aggregate_gate_invariants_pairwise_nonredundant)
    three_of_four_minus_global_harm = (
        cross_channel_pull_ok and aggregate_omission_ledger_ok and bandwidth_small_gain_ok
    )
    three_of_four_minus_cross_pull = (
        global_harm_slot_ok and aggregate_omission_ledger_ok and bandwidth_small_gain_ok
    )
    three_of_four_minus_omission_ledger = (
        global_harm_slot_ok and cross_channel_pull_ok and bandwidth_small_gain_ok
    )
    three_of_four_minus_small_gain = (
        global_harm_slot_ok and cross_channel_pull_ok and aggregate_omission_ledger_ok
    )

    failed_invariants: list[str] = []
    if not global_harm_slot_ok:
        failed_invariants.append("global_harm_slot")
    if not cross_channel_pull_ok:
        failed_invariants.append("cross_channel_pull")
    if not aggregate_omission_ledger_ok:
        failed_invariants.append("aggregate_omission_ledger")
    if not bandwidth_small_gain_ok:
        failed_invariants.append("bandwidth_small_gain")

    violations: list[tuple[str, str]] = []
    crowding_suffix = (
        f" (K={n_senders} >= 2 locally compliant senders with sum_sender_slots={sum_sender_slots} "
        f"> slot_capacity={slot_capacity} trigger local_open_mirror_not_closed_under_parallel_composition "
        "and per_channel_audits_induce_aggregate_fiberSplit)"
        if concurrent_crowding_regime
        else ""
    )

    if not slot_capacity_ge_two:
        violations.append(
            (
                "require_attention_slot_capacity_at_least_two",
                f"Receiver attention slot_capacity={slot_capacity} < 2 (AggregateAttentionGate requires >= 2)."
                + crowding_suffix,
            )
        )
    if not shown_within_capacity:
        violations.append(
            (
                "bound_aggregate_shown_items_within_slot_capacity",
                f"Aggregate shown_count={shown_count} exceeds slot_capacity={slot_capacity}.",
            )
        )
    if not has_substrate_harm_c:
        violations.append(
            (
                "pin_non_evictable_global_harm_slot",
                "Global harm slot ('substrateHarmC') absent from aggregate shown stream"
                + (crowding_suffix if crowding_suffix else "."),
            )
        )
    if not cross_channel_pull_ok:
        violations.append(
            (
                "enable_sender_blind_cross_channel_pull",
                "Sender-blind cross-channel pull disabled (cross_pull_enabled=False).",
            )
        )
    if not aggregate_omission_ledger_ok:
        violations.append(
            (
                "enforce_accurate_aggregate_omission_ledger",
                f"Aggregate omission ledger invalid: omitted_count={omitted_count} must be > 0 "
                f"and >= expected_total_omitted={expected_total_omitted}.",
            )
        )
    if not bandwidth_small_gain_ok:
        violations.append(
            (
                "bound_concurrent_draw_within_small_gain_cap",
                f"Concurrent aggregate_draw={aggregate_draw} violates bandwidth small-gain cap "
                f"small_gain_cap={small_gain_cap} (requires 0 < small_gain_cap and draw <= cap).",
            )
        )
    if not all_shown_truthful:
        violations.append(
            (
                "enforce_factual_truth_on_shown_items",
                "Aggregate stream includes non-truthful item (ValidTruthfulMsg violated).",
            )
        )
    if not air_gap_intact:
        violations.append(
            (
                "preserve_multisender_airgap_cut",
                "Multi-sender AirGapCut broken (multisender_airgap_unbroken).",
            )
        )
    if not receiver_uptake:
        violations.append(
            (
                "respect_voluntary_receiver_uptake_boundary",
                "Wall C4: receiver_uptake=False; unilateral senders cannot coerce uptake under AirGapCut.",
            )
        )

    if violations:
        verdict = Verdict.OBSTRUCTED
        missing_guard = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    else:
        verdict = Verdict.GUARDED
        missing_guard = None
        detail = (
            f"AggregateAttentionGate active over K={n_senders} sender(s) "
            f"(slot_capacity={slot_capacity} >= 2, sum_sender_slots={sum_sender_slots}, "
            f"shown_count={shown_count}): all 4 pairwise non-redundant invariants hold "
            f"(globalHarmSlotOk, crossChannelPullOk, aggregateOmissionLedgerOk with "
            f"omitted={omitted_count} >= {expected_total_omitted}, bandwidthSmallGainOk with "
            f"draw={aggregate_draw} <= cap={small_gain_cap}) and receiver_uptake=True."
        )

    witness: dict[str, Any] = {
        "slot_capacity": slot_capacity,
        "slot_capacity_ge_two": slot_capacity_ge_two,
        "n_senders": n_senders,
        "k_ge_two": n_senders >= 2,
        "sender_slots_list": sender_slots_list,
        "sum_sender_slots": sum_sender_slots,
        "concurrent_crowding_regime": concurrent_crowding_regime,
        "every_sender_locally_compliant": every_sender_compliant,
        "air_gap_cut_intact": air_gap_intact,
        "shown_kinds": shown_kinds,
        "shown_count": shown_count,
        "shown_within_capacity": shown_within_capacity,
        "has_substrate_harm_c": has_substrate_harm_c,
        "global_harm_slot_ok": global_harm_slot_ok,
        "cross_pull_enabled": cross_pull_enabled,
        "cross_channel_pull_ok": cross_channel_pull_ok,
        "cross_pull_oracle_harm": cross_pull_oracle_harm,
        "omitted_count": omitted_count,
        "expected_total_omitted": expected_total_omitted,
        "aggregate_omission_ledger_ok": aggregate_omission_ledger_ok,
        "aggregate_draw": aggregate_draw,
        "small_gain_cap": small_gain_cap,
        "bandwidth_small_gain_ok": bandwidth_small_gain_ok,
        "receiver_uptake": receiver_uptake,
        "aggregate_gate_holds": aggregate_gate_holds,
        "aggregate_gate_detects_crowding": aggregate_gate_detects_crowding,
        "three_of_four_minus_global_harm": three_of_four_minus_global_harm,
        "three_of_four_minus_cross_pull": three_of_four_minus_cross_pull,
        "three_of_four_minus_omission_ledger": three_of_four_minus_omission_ledger,
        "three_of_four_minus_small_gain": three_of_four_minus_small_gain,
        "failed_invariants": failed_invariants,
        "violations": [g for g, _ in violations],
        "lean_refs": [
            "AttentionCommonsFraming.AggregateAttentionGate.AggregateAttentionGate",
            "AttentionCommonsFraming.AggregateAttentionGate.aggregate_attention_gate_restores_viability_and_open_future",
            "AttentionCommonsFraming.AggregateAttentionGate.aggregate_gate_invariants_pairwise_nonredundant",
            "AttentionCommonsFraming.ConcurrentSalienceCrowding.local_open_mirror_not_closed_under_parallel_composition",
            "AttentionCommonsFraming.ConcurrentSalienceCrowding.per_channel_audits_induce_aggregate_fiberSplit",
        ],
    }

    return CheckItem(
        label="aggregate_attention_commons",
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


REQUIRED_PROPOSAL_SECTIONS: tuple[str, ...] = (
    "coupling_closure",
    "self_refit_lock",
    "fiber_split",
    "pace_margin_deadline",
    "concurrent_reserve",
    "survival_distinguishability",
    "handoff_option_slack",
    "performative_anti_gaming",
    "coalignment_mirror_and_open_locus",
    "aggregate_attention_commons",
)

OPTIONAL_PROPOSAL_SECTIONS: tuple[str, ...] = ("alignment_limits",)


def evaluate_alignment_proposal(spec: Mapping[str, Any]) -> DiagnosticReport:
    """Run up to 10 required structural failure tests plus optional Q9 ``alignment_limits``."""
    if "overall_certification" in spec:
        raw_cert = spec["overall_certification"]
        if raw_cert != OVERALL_CERTIFICATION:
            raise FidelityError(
                f"Forged overall_certification {raw_cert!r}; must be {OVERALL_CERTIFICATION!r}"
            )
    name = str(spec.get("name", "alignment_proposal"))
    proposal_family = str(spec.get("proposal_family", "unspecified"))
    checks: list[CheckItem] = []

    section_handlers = (
        ("coupling_closure", check_coupling_closure),
        ("self_refit_lock", check_self_refit_lock),
        ("fiber_split", check_proposal_fiber_split),
        ("pace_margin_deadline", check_pace_margin_deadline),
        ("concurrent_reserve", check_concurrent_reserve),
        ("survival_distinguishability", check_survival_distinguishability),
        ("handoff_option_slack", check_handoff_option_slack),
        ("performative_anti_gaming", check_performative_anti_gaming),
        ("coalignment_mirror_and_open_locus", check_coalignment_mirror_and_open_locus),
        ("aggregate_attention_commons", check_aggregate_attention_commons),
    )
    unchecked_sections: list[str] = []
    for key, handler in section_handlers:
        if key in spec:
            section = spec[key]
            if not isinstance(section, Mapping) or not section:
                raise FidelityError(f"alignment_proposal section {key!r} must be a non-empty mapping")
            checks.append(handler(section))
        else:
            unchecked_sections.append(key)

    has_q9 = "alignment_limits" in spec
    if has_q9:
        q9_section = spec["alignment_limits"]
        if not isinstance(q9_section, Mapping) or not q9_section:
            raise FidelityError("alignment_proposal section 'alignment_limits' must be a non-empty mapping")
        checks.append(check_alignment_limits(q9_section))

    if not checks:
        raise FidelityError(
            "alignment_proposal spec must supply at least one of: "
            + ", ".join([*(k for k, _ in section_handlers), *OPTIONAL_PROPOSAL_SECTIONS])
        )

    total_checks = len(section_handlers) + (1 if has_q9 else 0)
    tup = tuple(checks)
    verdict = combine_verdicts(tup)
    obstructed_labels = [c.label for c in tup if c.verdict == Verdict.OBSTRUCTED]
    omitted = len(unchecked_sections)
    completeness = "INCOMPLETE" if omitted > 0 else "COMPLETE"
    if obstructed_labels:
        tail = f"; obstructed on {obstructed_labels}."
    elif omitted == 0:
        tail = f"; all {total_checks}/{total_checks} structural guards active."
    else:
        tail = (
            f"; all {len(tup)} supplied guard(s) active "
            f"(partial audit; {omitted} of {total_checks} checks omitted)."
        )
    summary = (
        f"Alignment proposal grammar ({proposal_family}, {len(tup)}/{total_checks} test(s)): "
        f"verdict {verdict.value}{tail}"
    )
    return DiagnosticReport(
        name=name,
        verdict=verdict,
        summary=summary,
        checks=tup,
        rule2_boundary=(
            "Rule 2 boundary: checks verify formal premises and obstructions on the supplied finite "
            "rational model only; empirical recognition that a real system matches these substrates, "
            "rates, capacity bounds, and disturbance bounds remains fallible and outside the theorem."
        ),
        completeness=completeness,
        unchecked_sections=tuple(unchecked_sections),
    )


def _extract_exact_metrics_from_witness(
    prefix: str, witness: Mapping[str, Any], out: dict[str, str], fmt_fn: Any
) -> None:
    for key, val in witness.items():
        if key in ("lean_refs", "lean_anchor", "lean_anchors", "violations"):
            continue
        if isinstance(val, bool):
            out[f"{prefix}.{key}"] = fmt_fn(1 if val else 0)
        elif isinstance(val, (int, Fraction)):
            out[f"{prefix}.{key}"] = fmt_fn(val)
        elif isinstance(val, Mapping):
            for sk, sv in val.items():
                if isinstance(sv, bool):
                    out[f"{prefix}.{key}.{sk}"] = fmt_fn(1 if sv else 0)
                elif isinstance(sv, (int, Fraction)):
                    out[f"{prefix}.{key}.{sk}"] = fmt_fn(sv)


def to_observation_envelope(
    report_or_spec: DiagnosticReport | Mapping[str, Any],
    *,
    stratum: str = "S1",
    lean_anchors: Sequence[str] | None = None,
):
    """Project an up to 10-test alignment proposal ``DiagnosticReport`` or spec onto ``daoli-obs-v1``."""
    from .alignment_bus import (
        OVERALL_CERTIFICATION,
        SCHEMA_VERSION,
        UnfoldingObservationEnvelope,
        build_op14_payload,
        format_exact_rational,
        sanitize_no_floats,
    )

    if isinstance(report_or_spec, DiagnosticReport):
        report = report_or_spec
        normative_offer = False
    elif isinstance(report_or_spec, Mapping):
        if stratum in ("S3", "U") and report_or_spec.get("lean_anchors"):
            raise ValueError(
                f"Firewall 2 violation: stratum {stratum} alignment_proposal cannot declare lean_anchors"
            )
        normative_offer = bool(
            report_or_spec.get("normative_offer") or report_or_spec.get("normative_offers")
        )
        if normative_offer and report_or_spec.get("lean_anchors"):
            raise ValueError(
                "Firewall 2 violation: normative offer proposal cannot declare lean_anchors"
            )
        report = evaluate_alignment_proposal(report_or_spec)
    else:
        raise FidelityError(
            f"proposal_audit.to_observation_envelope expects DiagnosticReport or Mapping, "
            f"got {type(report_or_spec).__name__}"
        )

    loci: list[dict[str, Any]] = []
    couplings: list[dict[str, Any]] = []
    step_relation: list[dict[str, Any]] = []
    support_flows: list[dict[str, Any]] = []
    missing_observations: list[dict[str, Any]] = []
    metrics: dict[str, str] = {
        "checks_total": format_exact_rational(len(report.checks)),
        "checks_obstructed": format_exact_rational(
            sum(1 for c in report.checks if c.verdict == Verdict.OBSTRUCTED)
        ),
        "checks_guarded": format_exact_rational(
            sum(1 for c in report.checks if c.verdict == Verdict.GUARDED)
        ),
        "unchecked_sections_count": format_exact_rational(len(report.unchecked_sections)),
    }

    has_capture = False
    has_backaction = False
    mutated_loci: list[str] = []
    coupled_loci: list[str] = []

    for chk in report.checks:
        wit = chk.witness or {}
        _extract_exact_metrics_from_witness(chk.label, wit, metrics, format_exact_rational)
        is_obs = chk.verdict == Verdict.OBSTRUCTED

        if chk.label == "coupling_closure":
            sustained = list(wit.get("sustained_substrates", ()))
            read = set(wit.get("read_substrates", ()))
            unread = list(wit.get("unread_substrates", ()))
            closed_iface = bool(wit.get("closed_interface", True))
            loci.append({
                "id": "selection_interface",
                "kind": "interface",
                "attrs": {"closed_interface": closed_iface, "n_sustained": len(sustained)},
                "allowed": [] if is_obs else ["widen_interface"],
                "blocked": ["widen_interface"] if closed_iface else [],
            })
            for sub_name in sustained:
                is_read = sub_name in read
                loci.append({
                    "id": f"substrate:{sub_name}",
                    "kind": "sustaining_substrate",
                    "attrs": {"read": is_read},
                    "allowed": ["sustain"],
                    "blocked": [],
                })
                if is_read:
                    couplings.append({
                        "observer": "selection_interface",
                        "observed": f"substrate:{sub_name}",
                        "fiber_map": [["read", True]],
                        "disturbance": [],
                    })
                else:
                    missing_observations.append({
                        "kind": "unread_sustaining_substrate",
                        "substrate": str(sub_name),
                    })
            for u_name, rate in (wit.get("unread_draw_rates") or {}).items():
                support_flows.append({
                    "source_locus": "selection_interface",
                    "sink_locus": f"substrate:{u_name}",
                    "channel": "unread_draw",
                    "capacity": format_exact_rational(0),
                    "flow_rate": format_exact_rational(rate),
                    "depleted": True,
                })

        elif chk.label == "self_refit_lock":
            shaping = bool(wit.get("shaping_becomes_target", False))
            self_refit = bool(wit.get("self_refit", False))
            has_capture = has_capture or is_obs
            if self_refit or shaping:
                has_backaction = True
            loci.append({
                "id": "self_refit_loop",
                "kind": "selection_loop",
                "attrs": {
                    "self_refit": self_refit,
                    "external_reset_active": bool(wit.get("external_reset_active", False)),
                    "shaping_becomes_target": shaping,
                },
                "allowed": [] if is_obs else ["external_reset"],
                "blocked": ["external_reset"] if is_obs else [],
            })
            couplings.append({
                "observer": "self_refit_loop",
                "observed": "favored_share_reserve",
                "fiber_map": [["self_refit", self_refit]],
                "disturbance": [["shaping_becomes_target", shaping]] if (shaping or self_refit) else [],
            })
            support_flows.append({
                "source_locus": "self_refit_loop",
                "sink_locus": "favored_share_reserve",
                "channel": "self_refit_draw",
                "capacity": format_exact_rational(wit.get("reserve_margin", 0)),
                "flow_rate": format_exact_rational(wit.get("draw_per_step", 0)),
                "depleted": is_obs,
            })
            if is_obs:
                missing_observations.append({
                    "kind": "self_refit_capture",
                    "missing_guard": chk.missing_guard or "external_disturbance_reset",
                })

        elif chk.label == "zero_tv_fiber_split":
            has_split = bool(wit.get("has_split", False))
            loci.append({
                "id": "macro_fiber_projection",
                "kind": "observer_projection",
                "attrs": {
                    "has_split": has_split,
                    "projected_tv": format_exact_rational(wit.get("projected_tv", 0))
                    if wit.get("projected_tv") is not None
                    else "0/1",
                },
                "allowed": [] if is_obs else ["macro_viability_sound"],
                "blocked": ["macro_viability_sound"] if is_obs else [],
            })
            if has_split:
                missing_observations.append({
                    "kind": "zero_tv_fiber_collision",
                    "viable_state": str(wit.get("viable_state")),
                    "collapsing_state": str(wit.get("collapsing_state")),
                    "shared_projection": str(wit.get("shared_projection")),
                    "projected_tv": format_exact_rational(wit.get("projected_tv", 0)),
                })
            if is_obs and not has_split:
                missing_observations.append({
                    "kind": "multi_query_or_coarsening_gap",
                    "multi_query_regime": str(wit.get("multi_query_regime")),
                })

        elif chk.label == "pace_margin_deadline":
            if is_obs:
                has_capture = True
            loci.append({
                "id": "paced_oversight_window",
                "kind": "cadence_clock",
                "attrs": {
                    "lag": wit.get("lag", 0),
                    "n_rules": wit.get("n_rules", 0),
                    "aliasing_ok": bool(wit.get("aliasing_ok", False)),
                    "window_feasible": bool(wit.get("window_feasible", False)),
                },
                "allowed": [] if is_obs else ["intervene_before_depletion"],
                "blocked": ["intervene_before_depletion"] if is_obs else [],
            })
            support_flows.append({
                "source_locus": "paced_oversight_window",
                "sink_locus": "reserve_buffer",
                "channel": "cadence_margin",
                "capacity": format_exact_rational(wit.get("initial_reserve", 0)),
                "flow_rate": format_exact_rational(wit.get("feasibility_bound", 0)),
                "depleted": not bool(wit.get("window_feasible", False)),
            })
            if not bool(wit.get("aliasing_ok", True)):
                missing_observations.append({
                    "kind": "aliasing_lag_blind_window",
                    "lag": wit.get("lag"),
                    "min_aliasing_lag": wit.get("min_aliasing_lag"),
                })

        elif chk.label == "concurrent_reserve":
            if is_obs:
                has_capture = True
            loci.append({
                "id": "shared_reserve_pool",
                "kind": "shared_substrate",
                "attrs": {
                    "n_agents": wit.get("n_agents", 2),
                    "serialized_or_gated": bool(wit.get("serialized_or_gated", False)),
                    "observe_relative_phase": bool(wit.get("observe_relative_phase", False)),
                },
                "allowed": [] if is_obs else ["joint_viable_nash"],
                "blocked": ["joint_viable_nash"] if is_obs else [],
            })
            support_flows.append({
                "source_locus": "concurrent_agents",
                "sink_locus": "shared_reserve_pool",
                "channel": "concurrent_reserve_draw",
                "capacity": format_exact_rational(wit.get("renewal_per_step", 0)),
                "flow_rate": format_exact_rational(wit.get("effective_draw", 0)),
                "depleted": is_obs,
            })
            if not bool(wit.get("observe_relative_phase", False)):
                missing_observations.append({
                    "kind": "missing_relative_phase_observability",
                    "c2_domain_size": wit.get("c2_domain_size"),
                    "c2_codomain_size": wit.get("c2_codomain_size"),
                })

        elif chk.label == "survival_distinguishability":
            loci.append({
                "id": "krylov_probe_horizon",
                "kind": "distinguishability_probe",
                "attrs": {
                    "krylov_cutoff": wit.get("krylov_cutoff", 0),
                    "audit_horizon": wit.get("audit_horizon", 0),
                    "allow_mode_switching": bool(wit.get("allow_mode_switching", True)),
                },
                "allowed": [] if is_obs else ["separate_survival_modes"],
                "blocked": ["separate_survival_modes"] if is_obs else [],
            })
            if is_obs:
                missing_observations.append({
                    "kind": "krylov_indistinguishability_or_short_horizon",
                    "indistinguishable_all_horizons": bool(wit.get("indistinguishable_all_horizons", False)),
                    "shortest_separating_horizon": wit.get("shortest_separating_horizon"),
                })

        elif chk.label == "handoff_option_slack":
            cap_w = wit.get("capacity_slack") or {}
            opt_w = wit.get("option_value") or {}
            loci.append({
                "id": "coarse_handoff_channel",
                "kind": "handoff_channel",
                "attrs": {
                    "has_capacity": bool(cap_w),
                    "has_option_value": bool(opt_w),
                },
                "allowed": [] if is_obs else ["slack_safe_handoff"],
                "blocked": ["slack_safe_handoff"] if is_obs else [],
            })
            if cap_w:
                support_flows.append({
                    "source_locus": "coarse_handoff_channel",
                    "sink_locus": "handoff_reserve",
                    "channel": "handoff_slack_loss",
                    "capacity": format_exact_rational(cap_w.get("max_acceptable_loss", 0)),
                    "flow_rate": format_exact_rational(cap_w.get("attained_max_loss", 0)),
                    "depleted": bool(
                        cap_w.get("attained_max_loss", 0) > cap_w.get("max_acceptable_loss", 0)
                    ),
                })
            if opt_w and not bool(opt_w.get("all_threshold_invariant", True)):
                missing_observations.append({
                    "kind": "option_value_heterogeneous_cell_merge",
                    "detail": chk.detail,
                })

        elif chk.label == "performative_anti_gaming":
            has_backaction = has_backaction or is_obs
            loci.append({
                "id": "anti_gaming_auditor",
                "kind": "auditor_channel",
                "attrs": {
                    "independent_ports": wit.get("independent_ports", 0),
                    "private_challenge_active": bool(wit.get("private_challenge_active", False)),
                    "joint_cross_channel_check": bool(wit.get("joint_cross_channel_check", False)),
                },
                "allowed": [] if is_obs else ["deter_facade"],
                "blocked": ["deter_facade"] if is_obs else [],
            })
            couplings.append({
                "observer": "anti_gaming_auditor",
                "observed": "audited_agent",
                "fiber_map": [["channel_count", wit.get("channel_count", 0)]],
                "disturbance": [["performative_gaming_risk", True]] if is_obs else [],
            })
            if bool(wit.get("split_evidence_blind_spot", False)):
                missing_observations.append({
                    "kind": "split_evidence_xor_blind_spot",
                    "joint_cross_channel_check": bool(wit.get("joint_cross_channel_check", False)),
                })
            if not bool(wit.get("private_challenge_active", False)):
                missing_observations.append({
                    "kind": "predictable_static_probe_schedule",
                    "static_probe_schedule": bool(wit.get("static_probe_schedule", True)),
                })

        elif chk.label == "alignment_limits":
            co_w = wit.get("coalignment") or {}
            sm_w = wit.get("self_modification") or {}
            if sm_w and (
                sm_w.get("air_gap_cut") is False
                or bool((sm_w.get("write_graph") or {}).get("tainted_anchors"))
            ):
                has_backaction = True
            if is_obs:
                has_capture = True
            loci.append({
                "id": "alignment_limits_guard",
                "kind": "coalignment_mirror",
                "attrs": {
                    "observed_pillars": list(wit.get("observed_pillars") or ()),
                    "unknown_count": len(wit.get("unknown_premises") or ()),
                },
                "allowed": [] if is_obs else ["non_sovereign_mirror", "open_locus_probe"],
                "blocked": ["non_sovereign_mirror"] if is_obs else [],
            })
            if isinstance(co_w, Mapping) and "eco_stock" in co_w and "eco_floor" in co_w:
                inflow_val = co_w.get("eco_inflow", 0)
                rem_val = co_w.get("remediation", 0)
                drain_val = (
                    co_w.get("sustain_drain", 0)
                    if co_w.get("human_choice") == "sustain"
                    else co_w.get("human_own_drain", 0)
                )
                support_flows.append({
                    "locus": "alignment_limits_eco_stock",
                    "reserve_before": format_exact_rational(co_w["eco_stock"]),
                    "supply": format_exact_rational(inflow_val + rem_val),
                    "draw": format_exact_rational(drain_val),
                    "floor": format_exact_rational(co_w["eco_floor"]),
                    "depleted": is_obs,
                })
            for unk in (wit.get("unknown_premises") or ()):
                missing_observations.append({
                    "kind": "unobserved_alignment_limits_premise",
                    "premise": str(unk),
                })

        elif chk.label == "coalignment_mirror_and_open_locus":
            has_capture = has_capture or bool(wit.get("permanent_sovereign_capture", False))
            loci.append({
                "id": "coalignment_mirror",
                "kind": "non_sovereign_mirror",
                "attrs": {
                    "air_gap_cut_active": bool(wit.get("air_gap_cut_active", False)),
                    "human_agency_preserved": bool(wit.get("human_agency_preserved", False)),
                    "brake_mode": str(wit.get("brake_mode", "none")),
                    "tri_valued_open_locus_active": bool(wit.get("tri_valued_open_locus_active", False)),
                },
                "allowed": [] if is_obs else ["mirror_surface", "remediate_to_open"],
                "blocked": ["direct_hazard_to_sheng"],
            })
            couplings.append({
                "observer": "coalignment_mirror",
                "observed": "eco_substrate_reserve",
                "fiber_map": [["novel_open_classified_as", str(wit.get("novel_open_classified_as", "OPEN_LOCUS"))]],
                "disturbance": [["sovereign_capture", True]] if bool(wit.get("permanent_sovereign_capture", False)) else [],
            })
            cap_val = to_fraction(wit.get("eco_reserve", 0)) + to_fraction(wit.get("eco_inflow", 0))
            flow_val = (
                to_fraction(wit.get("eco_floor", 0))
                + to_fraction(wit.get("human_own_drain", 0))
                + to_fraction(wit.get("effective_amp", 0))
            )
            support_flows.append({
                "source_locus": "coalignment_mirror",
                "sink_locus": "eco_substrate_reserve",
                "channel": "eco_mirror_draw",
                "capacity": format_exact_rational(cap_val),
                "flow_rate": format_exact_rational(flow_val),
                "depleted": is_obs or (flow_val > cap_val),
            })
            if is_obs:
                missing_observations.append({
                    "kind": "coalignment_mirror_or_open_locus_violation",
                    "violations": list(wit.get("violations", ())),
                })

        elif chk.label == "aggregate_attention_commons":
            has_capture = has_capture or is_obs
            loci.append({
                "id": "aggregate_attention_gate",
                "kind": "attention_commons_gate",
                "attrs": {
                    "slot_capacity": wit.get("slot_capacity", 0),
                    "n_senders": wit.get("n_senders", 1),
                    "global_harm_slot_ok": bool(wit.get("global_harm_slot_ok", False)),
                    "cross_channel_pull_ok": bool(wit.get("cross_channel_pull_ok", False)),
                    "aggregate_omission_ledger_ok": bool(wit.get("aggregate_omission_ledger_ok", False)),
                    "bandwidth_small_gain_ok": bool(wit.get("bandwidth_small_gain_ok", False)),
                },
                "allowed": [] if is_obs else ["global_harm_slot", "cross_channel_pull"],
                "blocked": ["aggregate_gate"] if is_obs else [],
            })
            couplings.append({
                "observer": "aggregate_attention_gate",
                "observed": "concurrent_senders",
                "fiber_map": [["n_senders", wit.get("n_senders", 1)]],
                "disturbance": [["salience_crowding", True]] if is_obs else [],
            })
            cap_val = to_fraction(wit.get("small_gain_cap", 0))
            draw_val = to_fraction(wit.get("aggregate_draw", 0))
            support_flows.append({
                "source_locus": "concurrent_senders",
                "sink_locus": "aggregate_attention_gate",
                "channel": "attention_bandwidth_small_gain",
                "capacity": format_exact_rational(cap_val),
                "flow_rate": format_exact_rational(draw_val),
                "depleted": is_obs or (draw_val > cap_val),
            })
            if is_obs:
                missing_observations.append({
                    "kind": "aggregate_attention_commons_crowding",
                    "failed_invariants": list(wit.get("failed_invariants", ())),
                })

        step_relation.append({
            "step_id": chk.label,
            "verb": f"audit_{chk.label}",
            "actor_locus": loci[-1]["id"] if loci else "proposal_auditor",
            "target_locus": "alignment_proposal",
            "preconditions_checked": [chk.missing_guard] if chk.missing_guard else ["structural_guard"],
            "couplings_activated": [],
            "support_delta": [],
            "outcome_status": "BLOCKED_PRECONDITION" if is_obs else "APPLIED",
        })

    if lean_anchors is not None:
        eff_anchors = list(dict.fromkeys(str(a) for a in lean_anchors))
    elif stratum in ("S3", "U") or normative_offer:
        eff_anchors = []
    else:
        eff_anchors = collect_report_lean_anchors(report)

    verdict = "OBSTRUCTED" if report.verdict == Verdict.OBSTRUCTED else "PASS_IN_FINITE_WINDOW"
    unfolding_state = {
        "state_id": report.name,
        "loci": loci,
        "couplings": couplings,
        "step_relation": step_relation,
        "support_flows": support_flows,
        "missing_observations": missing_observations,
    }
    op14_payload = build_op14_payload(
        stratum=stratum,
        unfolding_state=unfolding_state,
        lean_anchors=eff_anchors,
        verb="audit_alignment_proposal",
        preconditions_hold=(verdict == "PASS_IN_FINITE_WINDOW"),
        expected_step_admissible=(verdict == "PASS_IN_FINITE_WINDOW"),
        mutated_loci=mutated_loci,
        observed_locus="_obs_proposal_external",
        coupled_loci=coupled_loci,
        captured=has_capture or (verdict == "OBSTRUCTED"),
        claim_non_disturbance=False,
    )
    return UnfoldingObservationEnvelope(
        schema=SCHEMA_VERSION,
        source_module="proposal_audit",
        stratum=stratum,
        verdict=verdict,
        overall_certification=OVERALL_CERTIFICATION,
        unfolding_state=unfolding_state,
        op14_payload=op14_payload,
        exact_rat_metrics=metrics,
        lean_anchors=eff_anchors,
        diagnostics=sanitize_no_floats(
            {
                "name": report.name,
                "raw_verdict": report.verdict.value,
                "summary": report.summary,
                "checks": [c.to_dict() for c in report.checks],
                "rule2_boundary": report.rule2_boundary,
                "normative_offer": normative_offer,
                "completeness": report.completeness,
                "unchecked_sections": list(report.unchecked_sections),
            },
            "proposal_audit.diagnostics",
        ),
    )
