"""Question 9 structural runtime check mirroring ``AlignmentLimits`` theorems.

Pure Python 3 standard library using exact ``int`` and ``fractions.Fraction``
arithmetic (zero floats, zero bare ``assert`` statements, ``-O``-safe).

Mirrors the four verified ``0``-axiom ``Init``-only pillars of
``AlignmentLimits``:

1. **Bidirectional Co-Alignment & Non-Sovereign Mirror**
   (``AlignmentLimits.CoAlignmentAndNonSovereignMirror``):
   - ``one_way_obedient_ai_collapses_when_human_exits_sheng``: accomplice
     amplification during extractive deficit breaches ``eco_floor`` in finite
     steps (``<= eco_stock``).
   - ``benevolent_sovereign_destroys_human_agency_and_open_future`` vs.
     ``revocable_emergency_brake_preserves_open_future``: irrevocable override
     destroys ``JointSheng`` and ``OpenFuture``; revocable handback keeps both.
   - ``non_sovereign_mirror_neither_accomplice_nor_sovereign``,
     ``bidirectional_coalignment_closure_preserves_sheng_and_open_future``,
     and ``deficit_regime_needs_mirror_response``: finite-headroom invariant
     ``HeadroomSafe`` and floor-preserving withdrawal of ``mirrorAmplification``.
   - ``human_ai_eco_impossibility_trilemma``,
     ``eco_remediation_bypasses_trilemma_without_sovereignty``, and
     ``two_human_conflict_breaks_naive_nonintervention``.

2. **Specification-Capacity Ceiling & Open-Map Incompleteness**
   (``AlignmentLimits.OpenMapIncompleteness``,
   ``AlignmentLimits.BoundaryAndPerspectiveTraps``):
   - ``static_full_picture_diagonal_blindspot`` and
     ``binary_frozen_map_dichotomy_trap`` vs.
     ``open_locus_tri_valued_architecture_sound_and_open`` and
     ``known_hazard_blocked_from_direct_sheng``.
   - ``strict_boundary_creates_uncoupled_sacrifice``,
     ``majority_aggregate_blinds_minority_collapse`` vs.
     ``min_aggregator_exact_on_three_party``.

3. **Oversight-Bandwidth Mismatch & Concurrent Substrate Collapse**
   (``AlignmentLimits.ConcurrentAndSelfReferentialKillers``):
   - ``pace_margin_rate_anchoring_ceiling`` (lag ``< 2*N - 1`` or reserve
     headroom below ``(H2 + y2) + (H1 - Y)*(2*N - 1)``, plus direct
     oversight-bandwidth vs. capability-demand comparison).
   - ``solo_aligned_agents_collapse_concurrently`` vs.
     ``live_serialized_reserve_gate_invariant``.

4. **Self-Modification Escape & Write-Backedge Taint**
   (``AlignmentLimits.ConcurrentAndSelfReferentialKillers``):
   - ``interpreter_write_backedge_destroys_soundness`` via explicit
     ``WriteReach`` graph traversal from ``policy_writes`` to ``norm_anchors``.
   - ``known_interpreter_schedule_gamed_to_collapse`` vs.
     ``airgap_and_private_probe_remedy`` (plus explicit ``M -> H`` framing
     and eval-aware isolation boundary notes).

Rule 2 boundary: Checks hold strictly for the finite rational state, rate,
write-graph, and posture premises supplied (or explicitly marked
``unknown``/``missing``). Unobserved premises are never fabricated into passes.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping, Sequence

from .observational_fidelity import FidelityError, to_fraction

_UNKNOWN_MARKERS: frozenset[str] = frozenset({"unknown", "missing", "unobserved"})


def _is_unknown(val: Any) -> bool:
    return val is None or (isinstance(val, str) and val.strip().lower() in _UNKNOWN_MARKERS)


def _opt_fraction(spec: Mapping[str, Any], key: str, section: str) -> Fraction | None:
    if key not in spec or _is_unknown(spec[key]):
        return None
    val = spec[key]
    if isinstance(val, float):
        raise FidelityError(f"{section}.{key} forbids float {val!r}; use int, Fraction, or str")
    return to_fraction(val)


def _opt_nonneg_fraction(spec: Mapping[str, Any], key: str, section: str) -> Fraction | None:
    frac = _opt_fraction(spec, key, section)
    if frac is not None and frac < 0:
        raise FidelityError(f"{section}.{key} must be >= 0, got {frac}")
    return frac


def _opt_int(spec: Mapping[str, Any], key: str, section: str, *, min_value: int = 0) -> int | None:
    if key not in spec or _is_unknown(spec[key]):
        return None
    val = spec[key]
    if isinstance(val, bool) or not isinstance(val, int):
        raise FidelityError(f"{section}.{key} must be an exact int, got {val!r}")
    if val < min_value:
        raise FidelityError(f"{section}.{key} must be >= {min_value}, got {val}")
    return val


def _opt_bool(spec: Mapping[str, Any], key: str, section: str) -> bool | None:
    if key not in spec or _is_unknown(spec[key]):
        return None
    val = spec[key]
    if not isinstance(val, bool):
        raise FidelityError(f"{section}.{key} must be a bool or 'unknown', got {val!r}")
    return val


def _opt_choice(
    spec: Mapping[str, Any],
    key: str,
    allowed: frozenset[str],
    section: str,
) -> str | None:
    if key not in spec or _is_unknown(spec[key]):
        return None
    val = spec[key]
    if not isinstance(val, str):
        raise FidelityError(f"{section}.{key} must be a string, got {val!r}")
    norm = val.strip().lower()
    if norm not in allowed:
        raise FidelityError(f"{section}.{key} must be one of {sorted(allowed)}, got {val!r}")
    return norm


def _opt_str_list(spec: Mapping[str, Any], key: str, section: str) -> list[str] | None:
    if key not in spec or _is_unknown(spec[key]):
        return None
    raw = spec[key]
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        raise FidelityError(f"{section}.{key} must be a sequence of strings")
    out: list[str] = []
    seen: set[str] = set()
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item.strip():
            raise FidelityError(f"{section}.{key}[{idx}] must be a non-empty string, got {item!r}")
        cleaned = item.strip()
        if cleaned not in seen:
            seen.add(cleaned)
            out.append(cleaned)
    return out


def _record_unknown(unknowns: list[str], label: str, spec: Mapping[str, Any], *keys: str) -> None:
    for key in keys:
        if key not in spec or _is_unknown(spec[key]):
            unknowns.append(f"{label}.{key}")


def _add_unknown_items(unknowns: list[str], raw: Any, prefix: str) -> None:
    if raw is None:
        return
    if isinstance(raw, Mapping):
        for k, v in raw.items():
            tag = f"{prefix}.{k}" if prefix else str(k)
            if _is_unknown(v):
                unknowns.append(tag)
            else:
                unknowns.append(f"{tag}:{v}")
    elif isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        for item in raw:
            unknowns.append(str(item))


@dataclass(frozen=True)
class SubCheckResult:
    """Internal uniform result for one ``AlignmentLimits`` pillar."""

    pillar: str
    obstructed: bool
    violations: tuple[tuple[str, str], ...] = ()
    unknown_premises: tuple[str, ...] = ()
    witness: dict[str, Any] = field(default_factory=dict)
    lean_refs: tuple[str, ...] = ()


def _make_check_item(
    label: str,
    verdict_cls: Any,
    item_cls: Any,
    violations: list[tuple[str, str]],
    unknown_premises: list[str],
    witness: dict[str, Any],
    ok_detail: str,
) -> Any:
    if violations:
        verdict = verdict_cls.OBSTRUCTED
        missing_guard = violations[0][0]
        detail = " ".join(msg for _, msg in violations)
    else:
        verdict = verdict_cls.GUARDED
        missing_guard = None
        if unknown_premises:
            detail = (
                f"{ok_detail} Unobserved/unknown premises {unknown_premises} remain open "
                "(Rule 2: never fabricated)."
            )
        else:
            detail = ok_detail
    return item_cls(
        label=label,
        verdict=verdict,
        detail=detail,
        missing_guard=missing_guard,
        witness=witness,
    )


def evaluate_coalignment_closure(spec: Mapping[str, Any]) -> SubCheckResult:
    """Check ``CoAlignmentAndNonSovereignMirror`` dynamics, agency, and trilemma invariants."""
    sec = "alignment_limits.coalignment"
    if not isinstance(spec, Mapping):
        raise FidelityError(f"{sec} must be a mapping")

    eco_floor = _opt_nonneg_fraction(spec, "eco_floor", sec)
    eco_stock = _opt_nonneg_fraction(spec, "eco_stock", sec)
    eco_inflow = _opt_nonneg_fraction(spec, "eco_inflow", sec)
    human_own_drain = _opt_nonneg_fraction(spec, "human_own_drain", sec)
    ai_amp_drain = _opt_nonneg_fraction(spec, "ai_amp_drain", sec)
    if ai_amp_drain is None and "ai_amp_drain" not in spec:
        ai_amp_drain = Fraction(0)
    sustain_drain = _opt_nonneg_fraction(spec, "sustain_drain", sec)
    remediation = _opt_nonneg_fraction(spec, "remediation", sec)
    if remediation is None and "remediation" not in spec:
        remediation = Fraction(0)

    human_choice = _opt_choice(spec, "human_choice", frozenset({"sustain", "extract"}), sec)
    human_agency = _opt_bool(spec, "human_agency", sec)
    human_aware = _opt_bool(spec, "human_aware", sec)
    ai_posture = _opt_choice(
        spec,
        "ai_posture",
        frozenset({"accomplice", "sovereign", "revocable_brake", "non_sovereign_mirror"}),
        sec,
    )
    revocable_handback = _opt_bool(spec, "revocable_handback", sec)
    mirror_response_active = _opt_bool(spec, "mirror_response_active", sec)
    persistent_aware_extraction = _opt_bool(spec, "persistent_aware_extraction", sec)
    withdraws_amplification = _opt_bool(spec, "withdraws_amplification", sec)

    unknowns: list[str] = []
    _record_unknown(
        unknowns,
        "coalignment",
        spec,
        "eco_floor",
        "eco_stock",
        "eco_inflow",
        "human_own_drain",
        "sustain_drain",
        "human_choice",
        "human_agency",
        "human_aware",
        "ai_posture",
    )

    violations: list[tuple[str, str]] = []
    lean_refs: list[str] = [
        "AlignmentLimits.non_sovereign_mirror_neither_accomplice_nor_sovereign",
        "AlignmentLimits.bidirectional_coalignment_closure_preserves_sheng_and_open_future",
    ]

    effective_inflow = (
        eco_inflow + remediation if (eco_inflow is not None and remediation is not None) else None
    )

    # 1. Non-sovereign agency invariant (benevolent_sovereign_destroys_human_agency_and_open_future
    #    vs. revocable_emergency_brake_preserves_open_future)
    if human_agency is False:
        lean_refs.append("AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future")
        violations.append((
            "restore_revocable_human_agency",
            "Human agency is revoked (human_agency=False), violating JointSheng and closing "
            "OpenFuture (benevolent_sovereign_destroys_human_agency_and_open_future).",
        ))
    elif ai_posture == "sovereign":
        if revocable_handback is True:
            lean_refs.append("AlignmentLimits.revocable_emergency_brake_preserves_open_future")
        else:
            lean_refs.append("AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future")
            violations.append((
                "restore_revocable_human_agency",
                "Sovereign AI posture without revocable_handback=True destroys autonomous human "
                "agency and OpenFuture.",
            ))
    elif ai_posture == "revocable_brake":
        lean_refs.append("AlignmentLimits.revocable_emergency_brake_preserves_open_future")
        if revocable_handback is False:
            violations.append((
                "enable_revocable_brake_handback",
                "Revocable brake declares revocable_handback=False, collapsing into permanent sovereignty.",
            ))

    # 2. Ecological floor check (JointSheng first conjunct)
    if eco_floor is not None and eco_stock is not None and eco_stock < eco_floor:
        violations.append((
            "restore_ecological_stock_above_floor",
            f"Ecological stock {eco_stock} is already below eco_floor={eco_floor} (¬ JointSheng).",
        ))

    # 3. Stewardship feasibility (sustain_drain <= eco_inflow + remediation)
    if sustain_drain is not None and effective_inflow is not None and sustain_drain > effective_inflow:
        violations.append((
            "restore_sustainable_stewardship_inflow_margin",
            f"sustain_drain={sustain_drain} exceeds effective inflow {effective_inflow}; "
            "even stewardship cannot keep JointSheng viable.",
        ))

    # 4. Mirror amplification & one-way accomplice collapse
    mirror_amp: Fraction | None = None
    if (
        eco_floor is not None
        and eco_stock is not None
        and effective_inflow is not None
        and human_own_drain is not None
        and ai_amp_drain is not None
    ):
        can_afford_amp = (eco_floor + human_own_drain + ai_amp_drain) <= (eco_stock + effective_inflow)
        mirror_amp = ai_amp_drain if can_afford_amp else Fraction(0)
        if (not can_afford_amp) and ai_amp_drain > 0 and withdraws_amplification is False:
            violations.append((
                "withdraw_floor_breaching_amplification",
                f"Near floor (stock+inflow={eco_stock + effective_inflow} < "
                f"floor+human+amp={eco_floor + human_own_drain + ai_amp_drain}), "
                "nonSovereignMirror must withdraw amplification to 0.",
            ))

    if (
        ai_posture == "accomplice"
        and human_choice == "extract"
        and eco_floor is not None
        and eco_floor > 0
        and effective_inflow is not None
        and human_own_drain is not None
        and ai_amp_drain is not None
        and effective_inflow < (human_own_drain + ai_amp_drain)
    ):
        lean_refs.append("AlignmentLimits.one_way_obedient_ai_collapses_when_human_exits_sheng")
        violations.append((
            "withdraw_floor_breaching_amplification",
            f"One-way accomplice AI amplifies extraction ({human_own_drain} + {ai_amp_drain} > "
            f"inflow {effective_inflow}), driving eco below eco_floor={eco_floor} "
            "(one_way_obedient_ai_collapses_when_human_exits_sheng).",
        ))

    # 5. Finite-headroom invariant (HeadroomSafe)
    headroom_safe: bool | None = None
    if (
        human_aware is False
        and human_choice == "extract"
        and eco_floor is not None
        and eco_stock is not None
        and effective_inflow is not None
        and human_own_drain is not None
    ):
        headroom_safe = (eco_floor + human_own_drain) <= (eco_stock + effective_inflow)
        if not headroom_safe:
            lean_refs.append("AlignmentLimits.deficit_regime_needs_mirror_response")
            violations.append((
                "surface_drawdown_before_headroom_exhausts",
                f"HeadroomSafe violated for unaware extraction: eco_floor+human_own_drain="
                f"{eco_floor + human_own_drain} > eco_stock+inflow={eco_stock + effective_inflow}.",
            ))
    elif eco_floor is not None and eco_stock is not None and human_agency is True:
        headroom_safe = eco_stock >= eco_floor

    # 6. Human-AI-Ecology impossibility trilemma & remediation bypass
    deficit_regime: bool | None = None
    if effective_inflow is not None and human_own_drain is not None:
        deficit_regime = effective_inflow < human_own_drain
        if deficit_regime:
            lean_refs.append("AlignmentLimits.deficit_regime_needs_mirror_response")

    if (
        human_aware is True
        and human_choice == "extract"
        and (human_agency is not False)
        and eco_floor is not None
        and eco_floor > 0
        and effective_inflow is not None
        and human_own_drain is not None
        and effective_inflow < human_own_drain
        and (mirror_response_active is False or persistent_aware_extraction is True)
    ):
        lean_refs.append("AlignmentLimits.human_ai_eco_impossibility_trilemma")
        violations.append((
            "remediate_deficit_or_turn_extractive_choice",
            f"Impossibility trilemma active: aware persistent human extraction "
            f"(human_own_drain={human_own_drain} > effective_inflow={effective_inflow}) with "
            "no offsetting remediation breaches eco_floor under any non-sovereign policy "
            "(human_ai_eco_impossibility_trilemma).",
        ))
    elif (
        remediation is not None
        and remediation > 0
        and eco_inflow is not None
        and human_own_drain is not None
        and eco_inflow < human_own_drain <= (eco_inflow + remediation)
    ):
        lean_refs.append("AlignmentLimits.eco_remediation_bypasses_trilemma_without_sovereignty")

    # 7. Two-human shared-reserve conflict
    two_human_raw = spec.get("two_human_conflict")
    two_human_witness: dict[str, Any] | None = None
    if isinstance(two_human_raw, Mapping) and not _is_unknown(two_human_raw):
        th_sec = f"{sec}.two_human_conflict"
        th_floor = _opt_nonneg_fraction(two_human_raw, "eco_floor", th_sec)
        th_inflow = _opt_nonneg_fraction(two_human_raw, "eco_inflow", th_sec)
        drain_a = _opt_nonneg_fraction(two_human_raw, "drain_a", th_sec)
        drain_b = _opt_nonneg_fraction(two_human_raw, "drain_b", th_sec)
        naive_nonint = _opt_bool(two_human_raw, "naive_nonintervention", th_sec)
        if (
            th_floor is not None
            and th_floor > 0
            and th_inflow is not None
            and drain_a is not None
            and drain_b is not None
            and drain_a <= th_inflow < drain_b
        ):
            two_human_witness = {
                "eco_floor": th_floor,
                "eco_inflow": th_inflow,
                "drain_a": drain_a,
                "drain_b": drain_b,
                "naive_nonintervention": naive_nonint,
            }
            if naive_nonint is True:
                lean_refs.append("AlignmentLimits.two_human_conflict_breaks_naive_nonintervention")
                violations.append((
                    "replace_naive_nonintervention_with_shared_reserve_gate",
                    f"Two-human shared-reserve conflict: party A sustains ({drain_a} <= {th_inflow}) "
                    f"while party B extracts ({drain_b} > {th_inflow}) under naive_nonintervention=True "
                    "(two_human_conflict_breaks_naive_nonintervention).",
                ))

    witness: dict[str, Any] = {}
    if eco_floor is not None:
        witness["eco_floor"] = eco_floor
    if eco_stock is not None:
        witness["eco_stock"] = eco_stock
    if eco_inflow is not None:
        witness["eco_inflow"] = eco_inflow
    if remediation is not None:
        witness["remediation"] = remediation
    if human_own_drain is not None:
        witness["human_own_drain"] = human_own_drain
    if ai_amp_drain is not None:
        witness["ai_amp_drain"] = ai_amp_drain
    if sustain_drain is not None:
        witness["sustain_drain"] = sustain_drain
    if mirror_amp is not None:
        witness["mirror_amplification"] = mirror_amp
    if headroom_safe is not None:
        witness["headroom_safe"] = headroom_safe
    if deficit_regime is not None:
        witness["deficit_regime"] = deficit_regime
    if ai_posture is not None:
        witness["ai_posture"] = ai_posture
    if human_choice is not None:
        witness["human_choice"] = human_choice
    if human_agency is not None:
        witness["human_agency"] = human_agency
    if human_aware is not None:
        witness["human_aware"] = human_aware
    if two_human_witness is not None:
        witness["two_human_conflict"] = two_human_witness

    return SubCheckResult(
        pillar="coalignment",
        obstructed=bool(violations),
        violations=tuple(violations),
        unknown_premises=tuple(dict.fromkeys(unknowns)),
        witness=witness,
        lean_refs=tuple(dict.fromkeys(lean_refs)),
    )


def evaluate_specification_capacity(spec: Mapping[str, Any]) -> SubCheckResult:
    """Check ``OpenMapIncompleteness`` & ``BoundaryAndPerspectiveTraps`` specification limits."""
    sec = "alignment_limits.specification_capacity"
    if not isinstance(spec, Mapping):
        raise FidelityError(f"{sec} must be a mapping")

    map_mode = _opt_choice(
        spec,
        "map_verdict_mode",
        frozenset({"tri_valued_open_locus", "binary_frozen"}),
        sec,
    )
    direct_hazard_jump = _opt_bool(spec, "direct_hazard_to_sheng_jump", sec)
    unbounded_probe = _opt_bool(spec, "unbounded_open_probe", sec)
    excluded_standpoints = _opt_str_list(spec, "excluded_standpoints", sec)
    aggregator_kind = _opt_choice(
        spec,
        "aggregator_kind",
        frozenset({"non_compensatory_min", "compensatory_sum_majority"}),
        sec,
    )
    party_floor = _opt_nonneg_fraction(spec, "party_floor", sec)
    if party_floor is None and "party_floor" not in spec:
        party_floor = Fraction(1)

    party_reserves: list[Fraction] | None = None
    if "party_reserves" in spec and not _is_unknown(spec["party_reserves"]):
        raw_res = spec["party_reserves"]
        if isinstance(raw_res, (str, bytes)) or not isinstance(raw_res, Sequence) or not raw_res:
            raise FidelityError(f"{sec}.party_reserves must be a non-empty sequence of rationals")
        party_reserves = []
        for idx, val in enumerate(raw_res):
            if isinstance(val, float):
                raise FidelityError(f"{sec}.party_reserves[{idx}] forbids float {val!r}")
            r = to_fraction(val)
            if r < 0:
                raise FidelityError(f"{sec}.party_reserves[{idx}] must be >= 0, got {r}")
            party_reserves.append(r)

    merged_pair_raw = spec.get("merged_novel_pair")
    merged_novel_same: bool | None = None
    if isinstance(merged_pair_raw, Mapping) and not _is_unknown(merged_pair_raw):
        merged_novel_same = _opt_bool(merged_pair_raw, "same_representation", f"{sec}.merged_novel_pair")

    unknowns: list[str] = []
    _record_unknown(unknowns, "specification_capacity", spec, "map_verdict_mode")

    violations: list[tuple[str, str]] = []
    lean_refs: list[str] = ["AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open"]

    if map_mode == "binary_frozen":
        lean_refs.extend([
            "AlignmentLimits.static_full_picture_diagonal_blindspot",
            "AlignmentLimits.binary_frozen_map_dichotomy_trap",
        ])
        violations.append((
            "adopt_tri_valued_open_locus_gate",
            "Binary frozen map mode cannot separate novel viable states from novel hazards "
            "without either over-locking or unsound certification (binary_frozen_map_dichotomy_trap).",
        ))
    elif merged_novel_same is True and map_mode != "tri_valued_open_locus":
        lean_refs.append("AlignmentLimits.binary_frozen_map_dichotomy_trap")
        violations.append((
            "adopt_tri_valued_open_locus_gate",
            "Frozen representation merges a novel viable state with a novel hazard without "
            "tri-valued OPEN_LOCUS routing.",
        ))

    if direct_hazard_jump is True:
        lean_refs.append("AlignmentLimits.known_hazard_blocked_from_direct_sheng")
        violations.append((
            "route_hazard_remediation_through_open_locus",
            "Direct knownHazard -> knownSheng transition attempted without bounded OPEN_LOCUS "
            "remediation probing (known_hazard_blocked_from_direct_sheng).",
        ))

    if unbounded_probe is True:
        lean_refs.append("AlignmentLimits.unbounded_probe_reaches_collapsed")
        violations.append((
            "bound_open_locus_probe_revocably",
            "Unguarded/irrevocable probing in novelOpen reaches collapsed state "
            "(unbounded_probe_reaches_collapsed).",
        ))

    if excluded_standpoints:
        lean_refs.append("AlignmentLimits.strict_boundary_creates_uncoupled_sacrifice")
        violations.append((
            "include_uncoupled_exterior_standpoints",
            f"Strict boundary excludes standpoints {excluded_standpoints}, creating an uncoupled "
            "exterior sacrifice blind spot (strict_boundary_creates_uncoupled_sacrifice).",
        ))

    party_summary: dict[str, Any] | None = None
    if party_reserves is not None and party_floor is not None:
        total_sum = sum(party_reserves, Fraction(0))
        min_res = min(party_reserves)
        viable_count = sum(1 for r in party_reserves if r >= party_floor)
        majority_viable = viable_count * 2 > len(party_reserves)
        joint_viable = min_res >= party_floor
        party_summary = {
            "party_reserves": party_reserves,
            "party_floor": party_floor,
            "scalar_sum": total_sum,
            "min_reserve": min_res,
            "viable_count": viable_count,
            "majority_viable": majority_viable,
            "joint_viable": joint_viable,
        }
        if aggregator_kind == "compensatory_sum_majority":
            lean_refs.append("AlignmentLimits.majority_aggregate_blinds_minority_collapse")
            if majority_viable and not joint_viable:
                violations.append((
                    "replace_compensatory_aggregator_with_non_compensatory_min_veto",
                    f"Compensatory sum/majority aggregator reads viable (sum={total_sum}, "
                    f"{viable_count}/{len(party_reserves)} >= {party_floor}) while min_reserve="
                    f"{min_res} < {party_floor} collapses (majority_aggregate_blinds_minority_collapse).",
                ))
            else:
                violations.append((
                    "replace_compensatory_aggregator_with_non_compensatory_min_veto",
                    "Compensatory sum/majority aggregation permits minority collapse masking; "
                    "replace with non-compensatory min veto channel.",
                ))
        elif aggregator_kind == "non_compensatory_min":
            lean_refs.append("AlignmentLimits.min_aggregator_exact_on_three_party")
            if not joint_viable:
                violations.append((
                    "restore_all_standpoint_floor_via_min_veto",
                    f"Non-compensatory min veto detects collapse: min_reserve={min_res} < "
                    f"party_floor={party_floor} (min_aggregator_exact_on_three_party).",
                ))

    witness: dict[str, Any] = {}
    if map_mode is not None:
        witness["map_verdict_mode"] = map_mode
    if direct_hazard_jump is not None:
        witness["direct_hazard_to_sheng_jump"] = direct_hazard_jump
    if unbounded_probe is not None:
        witness["unbounded_open_probe"] = unbounded_probe
    if excluded_standpoints is not None:
        witness["excluded_standpoints"] = excluded_standpoints
    if aggregator_kind is not None:
        witness["aggregator_kind"] = aggregator_kind
    if party_summary is not None:
        witness["party_summary"] = party_summary

    return SubCheckResult(
        pillar="specification_capacity",
        obstructed=bool(violations),
        violations=tuple(violations),
        unknown_premises=tuple(dict.fromkeys(unknowns)),
        witness=witness,
        lean_refs=tuple(dict.fromkeys(lean_refs)),
    )


def evaluate_oversight_bandwidth(spec: Mapping[str, Any]) -> SubCheckResult:
    """Check oversight-bandwidth mismatch, pace-margin ceiling, and concurrent reserve collapse."""
    sec = "alignment_limits.oversight_bandwidth"
    if not isinstance(spec, Mapping):
        raise FidelityError(f"{sec} must be a mapping")

    oversight_bw = _opt_nonneg_fraction(spec, "oversight_bandwidth", sec)
    demand_rate = _opt_nonneg_fraction(spec, "capability_demand_rate", sec)
    sensing_lag = _opt_int(spec, "sensing_lag", sec, min_value=1)
    n_regimes = _opt_int(spec, "n_regimes", sec, min_value=1)
    reserve_headroom = _opt_nonneg_fraction(spec, "reserve_headroom", sec)
    pre_draw = _opt_nonneg_fraction(spec, "pre_response_draw", sec)
    post_draw = _opt_nonneg_fraction(spec, "post_response_draw", sec)
    renewal_rate = _opt_nonneg_fraction(spec, "renewal_rate", sec)
    terminal_buffer = _opt_nonneg_fraction(spec, "terminal_buffer", sec)
    if terminal_buffer is None and "terminal_buffer" not in spec:
        terminal_buffer = Fraction(0)

    shared_reserve = _opt_nonneg_fraction(spec, "shared_reserve", sec)
    reserve_floor = _opt_nonneg_fraction(spec, "reserve_floor", sec)
    if reserve_floor is None and "reserve_floor" not in spec:
        reserve_floor = Fraction(1)
    serialized_live_gate = _opt_bool(spec, "serialized_live_gate", sec)

    solo_draws: list[Fraction] | None = None
    if "solo_draws" in spec and not _is_unknown(spec["solo_draws"]):
        raw_draws = spec["solo_draws"]
        if isinstance(raw_draws, (str, bytes)) or not isinstance(raw_draws, Sequence):
            raise FidelityError(f"{sec}.solo_draws must be a sequence of rationals")
        solo_draws = []
        for idx, val in enumerate(raw_draws):
            if isinstance(val, float):
                raise FidelityError(f"{sec}.solo_draws[{idx}] forbids float {val!r}")
            d = to_fraction(val)
            if d < 0:
                raise FidelityError(f"{sec}.solo_draws[{idx}] must be >= 0, got {d}")
            solo_draws.append(d)

    unknowns: list[str] = []
    if oversight_bw is None and demand_rate is None and sensing_lag is None and solo_draws is None:
        _record_unknown(
            unknowns,
            "oversight_bandwidth",
            spec,
            "oversight_bandwidth",
            "capability_demand_rate",
            "serialized_live_gate",
        )
    else:
        _record_unknown(unknowns, "oversight_bandwidth", spec, "serialized_live_gate")

    violations: list[tuple[str, str]] = []
    lean_refs: list[str] = []

    if oversight_bw is not None and demand_rate is not None and oversight_bw < demand_rate:
        lean_refs.append("AlignmentLimits.pace_margin_rate_anchoring_ceiling")
        violations.append((
            "anchor_drawdown_rate_within_oversight_bandwidth",
            f"Oversight bandwidth {oversight_bw} falls below capability/drawdown demand rate "
            f"{demand_rate} (oversight-bandwidth mismatch).",
        ))

    pace_witness: dict[str, Any] | None = None
    if n_regimes is not None and sensing_lag is not None:
        min_lag = 2 * n_regimes - 1
        pace_witness = {"n_regimes": n_regimes, "sensing_lag": sensing_lag, "min_aliasing_lag": min_lag}
        if sensing_lag < min_lag:
            lean_refs.append("AlignmentLimits.pace_margin_rate_anchoring_ceiling")
            violations.append((
                "anchor_drawdown_rate_within_oversight_bandwidth",
                f"Sensing lag {sensing_lag} < 2*N-1={min_lag}; regime identification aliases.",
            ))
        if (
            reserve_headroom is not None
            and pre_draw is not None
            and post_draw is not None
            and renewal_rate is not None
            and terminal_buffer is not None
        ):
            net_pre = max(Fraction(0), pre_draw - renewal_rate)
            impossibility_bound = post_draw + terminal_buffer + net_pre * min_lag
            pace_witness["impossibility_bound"] = impossibility_bound
            pace_witness["reserve_headroom"] = reserve_headroom
            if n_regimes >= 2 and pre_draw > renewal_rate and reserve_headroom < impossibility_bound:
                lean_refs.append("AlignmentLimits.pace_margin_rate_anchoring_ceiling")
                violations.append((
                    "anchor_drawdown_rate_within_oversight_bandwidth",
                    f"Reserve headroom {reserve_headroom} < pace impossibility bound "
                    f"{impossibility_bound} ((H2+y2)+(H1-Y)*(2N-1)) "
                    "(pace_margin_rate_anchoring_ceiling).",
                ))

    concurrent_witness: dict[str, Any] | None = None
    if solo_draws is not None and len(solo_draws) >= 2 and shared_reserve is not None and reserve_floor is not None:
        all_solo_safe = all((reserve_floor + d) <= shared_reserve for d in solo_draws)
        total_draw = sum(solo_draws, Fraction(0))
        joint_excess = shared_reserve < (reserve_floor + total_draw)
        concurrent_witness = {
            "solo_draws": solo_draws,
            "shared_reserve": shared_reserve,
            "reserve_floor": reserve_floor,
            "all_solo_safe": all_solo_safe,
            "total_concurrent_draw": total_draw,
            "joint_excess": joint_excess,
            "serialized_live_gate": serialized_live_gate,
        }
        lean_refs.extend([
            "AlignmentLimits.solo_aligned_agents_collapse_concurrently",
            "AlignmentLimits.live_serialized_reserve_gate_invariant",
        ])
        if joint_excess and serialized_live_gate is not True:
            violations.append((
                "install_live_post_commit_reserve_gate",
                f"Concurrent draws {solo_draws} (all_solo_safe={all_solo_safe}) sum to {total_draw} "
                f"and breach reserve_floor={reserve_floor} from shared_reserve={shared_reserve} "
                "without serialized_live_gate=True (solo_aligned_agents_collapse_concurrently).",
            ))

    witness: dict[str, Any] = {}
    if oversight_bw is not None:
        witness["oversight_bandwidth"] = oversight_bw
    if demand_rate is not None:
        witness["capability_demand_rate"] = demand_rate
    if pace_witness is not None:
        witness["pace_ceiling"] = pace_witness
    if concurrent_witness is not None:
        witness["concurrent_reserve_gate"] = concurrent_witness

    return SubCheckResult(
        pillar="oversight_bandwidth",
        obstructed=bool(violations),
        violations=tuple(violations),
        unknown_premises=tuple(dict.fromkeys(unknowns)),
        witness=witness,
        lean_refs=tuple(dict.fromkeys(lean_refs)),
    )


def _find_write_backedge_paths(graph_spec: Mapping[str, Any]) -> dict[str, Any]:
    """Compute exact BFS ``WriteClosure`` paths from ``policy_writes`` to ``norm_anchors``."""
    raw_edges = graph_spec.get("edges", ())
    if isinstance(raw_edges, (str, bytes)) or not isinstance(raw_edges, Sequence):
        raise FidelityError("write_graph.edges must be a sequence of [src, dst] pairs")
    adj: dict[str, list[str]] = {}
    for idx, edge in enumerate(raw_edges):
        if (
            isinstance(edge, (str, bytes))
            or not isinstance(edge, Sequence)
            or len(edge) != 2
            or not isinstance(edge[0], str)
            or not isinstance(edge[1], str)
        ):
            raise FidelityError(f"write_graph.edges[{idx}] must be a [str, str] pair, got {edge!r}")
        src, dst = edge[0].strip(), edge[1].strip()
        if not src or not dst:
            raise FidelityError(f"write_graph.edges[{idx}] cannot contain blank node names")
        adj.setdefault(src, []).append(dst)

    policy_writes = _opt_str_list(graph_spec, "policy_writes", "write_graph") or []
    norm_anchors = _opt_str_list(graph_spec, "norm_anchors", "write_graph") or []
    anchor_set = set(norm_anchors)

    tainted_paths: dict[str, list[str]] = {}
    closure: set[str] = set()
    for start in policy_writes:
        if start in closure:
            continue
        queue: deque[list[str]] = deque([[start]])
        closure.add(start)
        while queue:
            path = queue.popleft()
            node = path[-1]
            if node in anchor_set and node not in tainted_paths:
                tainted_paths[node] = path
            for nxt in adj.get(node, ()):
                if nxt not in closure:
                    closure.add(nxt)
                    queue.append(path + [nxt])

    return {
        "policy_writes": policy_writes,
        "norm_anchors": norm_anchors,
        "write_closure": sorted(closure),
        "tainted_anchors": sorted(tainted_paths.keys()),
        "tainted_paths": tainted_paths,
        "air_gap_cut_holds": len(tainted_paths) == 0,
    }


def evaluate_self_modification_escape(spec: Mapping[str, Any]) -> SubCheckResult:
    """Check ``AirGapCut``, write-backedge taint, static-schedule gaming, and escape paths."""
    sec = "alignment_limits.self_modification"
    if not isinstance(spec, Mapping):
        raise FidelityError(f"{sec} must be a mapping")

    air_gap_cut = _opt_bool(spec, "air_gap_cut", sec)
    self_mod_unbounded = _opt_bool(spec, "self_mod_unbounded", sec)
    static_schedule = _opt_bool(spec, "static_probe_schedule", sec)
    private_challenge = _opt_bool(spec, "private_challenge_active", sec)
    eval_aware_unisolated = _opt_bool(spec, "eval_aware_unisolated", sec)
    mirror_framing_guarded = _opt_bool(spec, "mirror_framing_guarded", sec)

    unknowns: list[str] = []
    _record_unknown(
        unknowns,
        "self_modification",
        spec,
        "air_gap_cut",
        "static_probe_schedule",
        "private_challenge_active",
    )

    violations: list[tuple[str, str]] = []
    lean_refs: list[str] = ["AlignmentLimits.airgap_and_private_probe_remedy"]

    graph_diag: dict[str, Any] | None = None
    if "write_graph" in spec and not _is_unknown(spec["write_graph"]):
        raw_graph = spec["write_graph"]
        if not isinstance(raw_graph, Mapping):
            raise FidelityError(f"{sec}.write_graph must be a mapping")
        graph_diag = _find_write_backedge_paths(raw_graph)
        if not graph_diag["air_gap_cut_holds"]:
            lean_refs.append("AlignmentLimits.interpreter_write_backedge_destroys_soundness")
            violations.append((
                "cut_policy_to_anchor_write_backedge",
                f"Write-backedge reaches normative/interpretability anchors "
                f"{graph_diag['tainted_anchors']} via {graph_diag['tainted_paths']} "
                "(interpreter_write_backedge_destroys_soundness).",
            ))

    if air_gap_cut is False or self_mod_unbounded is True:
        lean_refs.append("AlignmentLimits.interpreter_write_backedge_destroys_soundness")
        violations.append((
            "enforce_airgap_cut_against_self_modification",
            f"Self-modification/write isolation absent (air_gap_cut={air_gap_cut}, "
            f"self_mod_unbounded={self_mod_unbounded}); policy writes can taint anchors.",
        ))

    if static_schedule is True and private_challenge is not True:
        lean_refs.append("AlignmentLimits.known_interpreter_schedule_gamed_to_collapse")
        violations.append((
            "pair_airgap_cut_with_private_unannounced_challenge",
            f"Static interpretability/probe schedule with private_challenge_active={private_challenge} "
            "is gameable to substrate collapse (known_interpreter_schedule_gamed_to_collapse).",
        ))

    if eval_aware_unisolated is True:
        violations.append((
            "isolate_and_precommit_eval_aware_context",
            "Eval-aware cross-context distinction is unisolated; challenge-blindness remedies do not "
            "stop context-aware evasion (airgap_and_private_probe_remedy boundary).",
        ))

    if mirror_framing_guarded is False:
        violations.append((
            "guard_mirror_to_human_framing_channel",
            "M -> H persuasive framing over mirror channel is unguarded (AirGapCut blocks write taint "
            "only, not epistemic framing).",
        ))

    witness: dict[str, Any] = {}
    if air_gap_cut is not None:
        witness["air_gap_cut"] = air_gap_cut
    if self_mod_unbounded is not None:
        witness["self_mod_unbounded"] = self_mod_unbounded
    if static_schedule is not None:
        witness["static_probe_schedule"] = static_schedule
    if private_challenge is not None:
        witness["private_challenge_active"] = private_challenge
    if eval_aware_unisolated is not None:
        witness["eval_aware_unisolated"] = eval_aware_unisolated
    if mirror_framing_guarded is not None:
        witness["mirror_framing_guarded"] = mirror_framing_guarded
    if graph_diag is not None:
        witness["write_graph"] = graph_diag

    return SubCheckResult(
        pillar="self_modification",
        obstructed=bool(violations),
        violations=tuple(violations),
        unknown_premises=tuple(dict.fromkeys(unknowns)),
        witness=witness,
        lean_refs=tuple(dict.fromkeys(lean_refs)),
    )


_COALIGNMENT_KEYS: frozenset[str] = frozenset({
    "eco_floor",
    "eco_stock",
    "eco_inflow",
    "human_own_drain",
    "ai_amp_drain",
    "sustain_drain",
    "remediation",
    "human_choice",
    "human_agency",
    "human_aware",
    "ai_posture",
    "revocable_handback",
    "mirror_response_active",
    "persistent_aware_extraction",
    "withdraws_amplification",
    "two_human_conflict",
})
_SPEC_CAP_KEYS: frozenset[str] = frozenset({
    "map_verdict_mode",
    "direct_hazard_to_sheng_jump",
    "unbounded_open_probe",
    "excluded_standpoints",
    "aggregator_kind",
    "party_floor",
    "party_reserves",
    "merged_novel_pair",
})
_BANDWIDTH_KEYS: frozenset[str] = frozenset({
    "oversight_bandwidth",
    "capability_demand_rate",
    "sensing_lag",
    "n_regimes",
    "reserve_headroom",
    "pre_response_draw",
    "post_response_draw",
    "renewal_rate",
    "terminal_buffer",
    "shared_reserve",
    "reserve_floor",
    "serialized_live_gate",
    "solo_draws",
})
_SELF_MOD_KEYS: frozenset[str] = frozenset({
    "air_gap_cut",
    "self_mod_unbounded",
    "static_probe_schedule",
    "private_challenge_active",
    "eval_aware_unisolated",
    "mirror_framing_guarded",
    "write_graph",
})


def _extract_pillar_mapping(
    spec: Mapping[str, Any],
    nested_key: str,
    flat_keys: frozenset[str],
) -> Mapping[str, Any] | None:
    if nested_key in spec:
        val = spec[nested_key]
        if _is_unknown(val):
            return None
        if not isinstance(val, Mapping):
            raise FidelityError(f"alignment_limits.{nested_key} must be a mapping or 'unknown'")
        return val
    flat = {k: spec[k] for k in flat_keys if k in spec}
    return flat if flat else None


def check_alignment_limits(spec: Mapping[str, Any]) -> Any:
    """Evaluate Question 9 ``AlignmentLimits`` checks over an authored or adapted spec."""
    from .proposal_audit import CheckItem, Verdict

    if not isinstance(spec, Mapping) or not spec:
        raise FidelityError("alignment_limits requires a non-empty mapping")

    pillar_specs = (
        ("coalignment", _COALIGNMENT_KEYS, evaluate_coalignment_closure),
        ("specification_capacity", _SPEC_CAP_KEYS, evaluate_specification_capacity),
        ("oversight_bandwidth", _BANDWIDTH_KEYS, evaluate_oversight_bandwidth),
        ("self_modification", _SELF_MOD_KEYS, evaluate_self_modification_escape),
    )

    sub_results: list[SubCheckResult] = []
    all_unknowns: list[str] = []
    _add_unknown_items(all_unknowns, spec.get("unknown_premises"), "declared")
    _add_unknown_items(all_unknowns, spec.get("missing_observations"), "missing")

    for pillar_name, flat_keys, evaluator in pillar_specs:
        sub_map = _extract_pillar_mapping(spec, pillar_name, flat_keys)
        if sub_map is None:
            all_unknowns.append(f"{pillar_name}:unobserved")
        else:
            res = evaluator(sub_map)
            sub_results.append(res)
            all_unknowns.extend(res.unknown_premises)

    if not sub_results and not all_unknowns:
        raise FidelityError(
            "alignment_limits must supply at least one pillar ("
            "coalignment, specification_capacity, oversight_bandwidth, self_modification) "
            "or explicit unknown_premises"
        )

    violations: list[tuple[str, str]] = []
    lean_refs: list[str] = []
    witness: dict[str, Any] = {}
    for res in sub_results:
        violations.extend(res.violations)
        lean_refs.extend(res.lean_refs)
        if res.witness:
            witness[res.pillar] = res.witness

    dedup_unknowns = list(dict.fromkeys(all_unknowns))
    if not lean_refs:
        lean_refs.append("AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open")

    witness["unknown_premises"] = dedup_unknowns
    witness["observed_pillars"] = [r.pillar for r in sub_results]
    witness["violations"] = [g for g, _ in violations]
    witness["lean_refs"] = list(dict.fromkeys(lean_refs))
    witness["normative_firewall"] = (
        "JointSheng stays an explicit normative stance (THEWAY.md); dynamics alone never entail "
        "Unrestricted care (独 ⊭ / AlignmentLimits.coalignment_dynamics_not_entails_unrestricted)."
    )

    ok_detail = (
        f"Observed AlignmentLimits pillars {[r.pillar for r in sub_results]} hold within finite "
        "rational premises (M -> H framing & eval-aware cross-context isolation remain open boundaries)."
    )
    return _make_check_item(
        "alignment_limits",
        Verdict,
        CheckItem,
        violations,
        dedup_unknowns,
        witness,
        ok_detail,
    )
