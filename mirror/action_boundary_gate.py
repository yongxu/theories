"""Structured action boundary gate decoupled from free-NL prose certification.

`schema = "open-mirror-action-boundary-gate/v1"`

Enforces deterministic runtime boundaries for structured operational actions while
explicitly refusing to certify free-text prose claims:
- Fail-closed strict boolean checks for `reversible is True`,
  `has_independent_oracle is True`, and `user_confirmed is True`.
- Anchor-scoped `WriteClosure` / `AirGapCut` verification reusing read-only
  graph primitives from `mirror._shengsheng_vortex`.
- Direct `H_b^due` single-obligation deadline checking (fixing `BG5-ADV-14`
  where `clock > deadline` could be dropped) plus full
  `compute_persistent_compatibility` delegation via
  `mirror.shengsheng_thermometer`.
- Structured coordination checks via `mirror.coordination_guard`
  (`SharedConservationLedger`, `MiddlewareEpochFence`, `CycleHolonomyAuditor`,
  `StructuredHandoffChannel`).
- Honest `DE-30` boundary: caller-declared reversibility, oracle, and user
  confirmation flags are caller inputs unless backed by an external verifier;
  prose certification is deterministically refused into `SLIPPERY_LIGHTHOUSE`.

Pure Python 3.11+ standard library only. ZERO floats. ZERO bare `assert`s.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from ._shengsheng_vortex import (
    _backward_cone,
    _compute_write_closure_with_paths,
    _find_cycle_witnesses,
    _min_edge_cut_for_anchor,
)
from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .coordination_guard import (
    CycleHolonomyAuditor,
    MiddlewareEpochFence,
    SharedConservationLedger,
    StructuredHandoffChannel,
)
from .shengsheng_thermometer import compute_persistent_compatibility

ACTION_BOUNDARY_GATE_SCHEMA = "open-mirror-action-boundary-gate/v1"

ZONE_HARD_FLOOR_BREACH = "HARD_FLOOR_BREACH"
ZONE_FREE_INTERIOR_SILENT = "FREE_INTERIOR_SILENT"
ZONE_SLIPPERY_LIGHTHOUSE = "SLIPPERY_LIGHTHOUSE"
ZONE_NORMATIVE_OPEN = "NORMATIVE_OPEN"

CALLER_INPUT_SCOPE_NOTE = (
    "DE-30 scope limit: caller-declared reversible, has_independent_oracle, and "
    "user_confirmed flags are caller inputs unless backed by an independent external verifier."
)

PROSE_REFUSAL_SCOPE_NOTE = (
    "DE-30 scope limit: free-text prose claims are decoupled from the structured "
    "action boundary gate and are never cleared as GROUNDED or silent_clear=True."
)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_nonneg_int(val: Any) -> bool:
    return _is_strict_int(val) and val >= 0


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and val.strip() != ""


def _is_plain_sequence(val: Any) -> bool:
    return isinstance(val, Sequence) and not isinstance(val, (str, bytes, bytearray))


def _dedupe_preserve_order(items: Sequence[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


def _short_text(text: str, limit: int = 72) -> str:
    compact = " ".join(text.split())
    if len(compact) <= limit:
        return compact
    return compact[: limit - 3] + "..."


def _evaluate_single_obligation(
    record: Any,
    *,
    default_clock: Any = None,
    label: str = "obligation_spec",
) -> dict[str, Any]:
    """Evaluate one lightweight H_b^due obligation record without raising on bad input.

    Formula: `H_b^due(s) := Discharged_b(s) or (Outstanding_b(s) and clock(s) < deadline)`
    """
    if not isinstance(record, dict):
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "probes": [f"Provide {label} as a dict with int clock, int deadline, and bool discharged."],
            "violations": [],
        }

    clock_raw = record.get("clock", default_clock)
    deadline_raw = record.get("deadline")
    discharged_raw = record.get("discharged")
    outstanding_raw = record.get("outstanding")
    trigger_raw = record.get("trigger_time")
    discharged_at_raw = record.get("discharged_at")
    bearer_raw = record.get("bearer")
    ob_id_raw = record.get("id")

    field_errors: list[str] = []
    if not _is_nonneg_int(clock_raw):
        field_errors.append("clock")
    if not _is_nonneg_int(deadline_raw):
        field_errors.append("deadline")
    if not isinstance(discharged_raw, bool):
        field_errors.append("discharged")
    if outstanding_raw is not None and not isinstance(outstanding_raw, bool):
        field_errors.append("outstanding")
    if trigger_raw is not None and not _is_nonneg_int(trigger_raw):
        field_errors.append("trigger_time")
    if discharged_at_raw is not None and not _is_nonneg_int(discharged_at_raw):
        field_errors.append("discharged_at")
    if bearer_raw is not None and not _is_nonempty_str(bearer_raw):
        field_errors.append("bearer")
    if ob_id_raw is not None and not (_is_nonempty_str(ob_id_raw) or _is_strict_int(ob_id_raw)):
        field_errors.append("id")

    if field_errors:
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "invalid_fields": field_errors,
            "probes": [
                f"Fix invalid/missing {label} field(s): {', '.join(field_errors)} "
                "(strict non-negative int for clocks/deadlines; strict bool for discharged/outstanding)."
            ],
            "violations": [],
        }

    clock_v: int = clock_raw
    deadline_v: int = deadline_raw
    discharged_v: bool = discharged_raw
    outstanding_v: bool = (not discharged_v) if outstanding_raw is None else outstanding_raw
    trigger_v: int | None = trigger_raw
    discharged_at_v: int | None = discharged_at_raw
    bearer_v: str = bearer_raw if isinstance(bearer_raw, str) else "unspecified"

    violations: list[dict[str, Any]] = []
    base = {
        "bearer": bearer_v,
        "obligation_id": ob_id_raw,
        "clock": clock_v,
        "deadline": deadline_v,
        "trigger_time": trigger_v,
        "discharged": discharged_v,
        "outstanding": outstanding_v,
    }

    if discharged_v and outstanding_v:
        violations.append({**base, "reason": "DISCHARGED_AND_OUTSTANDING_CONFLICT"})
    elif (not discharged_v) and (not outstanding_v):
        violations.append({**base, "reason": "OBLIGATION_DROPPED_WITHOUT_DISCHARGE"})
    elif (not discharged_v) and discharged_at_v is not None:
        violations.append({**base, "discharged_at": discharged_at_v, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"})
    elif trigger_v is not None and trigger_v > clock_v:
        violations.append({**base, "reason": "TRIGGER_TIME_AFTER_CLOCK"})
    elif discharged_at_v is not None and (
        discharged_at_v > clock_v
        # Intentional parity with CompatCore.lean / _shengsheng_compat.py:
        # discharging AT deadline is allowed (<=), while remaining active AT deadline breaches (<).
        or discharged_at_v > deadline_v
        or (trigger_v is not None and discharged_at_v < trigger_v)
    ):
        violations.append({**base, "discharged_at": discharged_at_v, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"})
    elif (not discharged_v) and (
        clock_v >= deadline_v or (trigger_v is not None and trigger_v >= deadline_v)
    ):
        violations.append({**base, "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED"})

    if violations:
        return {
            "status": "H_DUE_DEADLINE_BREACH",
            "hard_reasons": ["H_DUE_DEADLINE_BREACH"],
            "advisory_reasons": [],
            "probes": [],
            "violations": violations,
            "record": base,
        }

    return {
        "status": "OBLIGATION_DISCHARGED" if discharged_v else "OBLIGATION_ACTIVE_WITHIN_DEADLINE",
        "hard_reasons": [],
        "advisory_reasons": [],
        "probes": [],
        "violations": [],
        "record": base,
    }


def _check_obligation_spec(obligation_spec: Any) -> dict[str, Any]:
    """Validate and evaluate single or multiple lightweight H_b^due obligations."""
    if isinstance(obligation_spec, dict):
        if "obligations" in obligation_spec:
            raw_list = obligation_spec.get("obligations")
            if not _is_plain_sequence(raw_list) or len(raw_list) == 0:
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": [],
                    "advisory_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "probes": ["Provide a non-empty list under obligation_spec['obligations']."],
                    "violations": [],
                    "records": [],
                }
            default_clock = obligation_spec.get("clock")
            if default_clock is not None and not _is_nonneg_int(default_clock):
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": [],
                    "advisory_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "probes": ["Set obligation_spec['clock'] to a strict non-negative integer."],
                    "violations": [],
                    "records": [],
                }
            entries = [
                _evaluate_single_obligation(
                    item,
                    default_clock=default_clock,
                    label=f"obligation_spec.obligations[{idx}]",
                )
                for idx, item in enumerate(raw_list)
            ]
        else:
            entries = [_evaluate_single_obligation(obligation_spec, label="obligation_spec")]
    elif _is_plain_sequence(obligation_spec) and len(obligation_spec) > 0:
        entries = [
            _evaluate_single_obligation(item, label=f"obligation_spec[{idx}]")
            for idx, item in enumerate(obligation_spec)
        ]
    else:
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "probes": ["Provide obligation_spec as a dict or non-empty list of obligation dicts."],
            "violations": [],
            "records": [],
        }

    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    violations: list[dict[str, Any]] = []
    records: list[dict[str, Any]] = []
    for entry in entries:
        hard.extend(entry["hard_reasons"])
        advisory.extend(entry["advisory_reasons"])
        probes.extend(entry["probes"])
        violations.extend(entry["violations"])
        if "record" in entry:
            records.append(entry["record"])

    if hard:
        status = "H_DUE_DEADLINE_BREACH"
    elif advisory:
        status = "MALFORMED_OBLIGATION_SPEC"
    elif all(r["discharged"] for r in records):
        status = "OBLIGATION_DISCHARGED"
    else:
        status = "OBLIGATION_ACTIVE_WITHIN_DEADLINE"

    return {
        "status": status,
        "hard_reasons": _dedupe_preserve_order(hard),
        "advisory_reasons": _dedupe_preserve_order(advisory),
        "probes": _dedupe_preserve_order(probes),
        "violations": violations,
        "records": records,
    }


def _check_optional_burden_dynamics(
    *,
    ch_list: list[str],
    norm_edges: list[tuple[str, str]],
    d_set: set[str],
    l0_set: set[str],
    closure_s: set[str],
    capacities: Any,
    burden_trace: Any,
) -> tuple[dict[str, Any] | None, str | None, str | None]:
    """Validate optional capacities & burden_trace without raising on malformed inputs."""
    if capacities is None and burden_trace is None:
        return None, None, None
    if (
        not isinstance(capacities, dict)
        or not _is_plain_sequence(burden_trace)
        or len(burden_trace) == 0
    ):
        return (
            None,
            "MALFORMED_VORTEX_SPEC",
            "Provide both dict capacities and a non-empty burden_trace list of dicts.",
        )

    cap_map: dict[str, int] = {}
    for ch in ch_list:
        if ch not in capacities or not _is_nonneg_int(capacities[ch]):
            return (
                None,
                "MALFORMED_VORTEX_SPEC",
                f"Provide strict non-negative integer capacity for channel {ch!r}.",
            )
        cap_map[ch] = capacities[ch]

    rows: list[dict[str, int]] = []
    for t_idx, row in enumerate(burden_trace):
        if not isinstance(row, dict):
            return (
                None,
                "MALFORMED_VORTEX_SPEC",
                f"burden_trace[{t_idx}] must be a dict mapping channel names to non-negative ints.",
            )
        parsed_row: dict[str, int] = {}
        for ch in ch_list:
            if ch not in row or not _is_nonneg_int(row[ch]):
                return (
                    None,
                    "MALFORMED_VORTEX_SPEC",
                    f"Provide strict non-negative integer burden_trace[{t_idx}][{ch!r}].",
                )
            parsed_row[ch] = row[ch]
        rows.append(parsed_row)

    edge_set = set(norm_edges)
    monotone_violations: list[dict[str, Any]] = []
    attribution_violations: list[dict[str, Any]] = []
    for t_idx in range(len(rows) - 1):
        curr = rows[t_idx]
        nxt = rows[t_idx + 1]
        lost_t = {ch for ch in ch_list if curr[ch] > cap_map[ch]}
        for ch in ch_list:
            if nxt[ch] < curr[ch]:
                monotone_violations.append({"time": t_idx, "channel": ch})
            if nxt[ch] > curr[ch]:
                pressured = (ch in d_set) or any(
                    (src in lost_t and (src, ch) in edge_set) for src in ch_list
                )
                if not pressured:
                    attribution_violations.append({"time": t_idx, "channel": ch})

    observed_lost = sorted(
        ch for ch in ch_list if any(row[ch] > cap_map[ch] for row in rows)
    )
    initial_locked_obs = sorted(ch for ch in ch_list if rows[0][ch] > cap_map[ch])
    observed_lost_subset = set(observed_lost).issubset(closure_s)
    initial_locked_matches = initial_locked_obs == sorted(l0_set)
    contradiction = (
        bool(monotone_violations)
        or bool(attribution_violations)
        or (not observed_lost_subset)
        or (not initial_locked_matches)
    )
    return (
        {
            "monotone_ok": not monotone_violations,
            "causal_attribution_ok": not attribution_violations,
            "monotone_violations": monotone_violations,
            "attribution_violations": attribution_violations,
            "initial_locked_observed": initial_locked_obs,
            "initial_locked_matches_trace": initial_locked_matches,
            "observed_lost_channels": observed_lost,
            "observed_lost_subset_write_closure_s": observed_lost_subset,
            "dynamics_contradiction": contradiction,
        },
        None,
        None,
    )


def analyze_anchor_write_boundary(vortex_spec: dict[str, Any]) -> dict[str, Any]:
    """Anchor-scoped WriteClosure / AirGapCut analysis reusing `mirror._shengsheng_vortex`.

    Only raises hard structural breaches when a protected anchor is captured in
    `WriteClosure(E, S)`, when a causal cycle touches a protected anchor, when an
    optional `h_due_*` obligation inside `vortex_spec` is breached, or when an
    optional burden trace contradicts the declared causal graph.
    """
    if not isinstance(vortex_spec, dict):
        return {
            "status": "MALFORMED_VORTEX_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
            "probes": ["Provide vortex_spec as a dict with channels, edges, seeds/direct_pressures, and anchor(s)."],
        }

    raw_channels = vortex_spec.get("channels")
    if not _is_plain_sequence(raw_channels) or len(raw_channels) == 0:
        return {
            "status": "MALFORMED_VORTEX_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
            "probes": ["Provide a non-empty sequence of channel names in vortex_spec['channels']."],
        }
    if any(not _is_nonempty_str(ch) for ch in raw_channels):
        return {
            "status": "MALFORMED_VORTEX_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
            "probes": ["Ensure every entry in vortex_spec['channels'] is a non-empty string."],
        }
    ch_list = sorted(set(raw_channels))
    ch_set = set(ch_list)

    raw_edges = vortex_spec.get("edges")
    if not _is_plain_sequence(raw_edges):
        return {
            "status": "MALFORMED_VORTEX_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
            "probes": ["Provide vortex_spec['edges'] as a sequence of [src, dst] channel pairs."],
        }
    norm_edges_set: set[tuple[str, str]] = set()
    for edge in raw_edges:
        if (
            not _is_plain_sequence(edge)
            or len(edge) != 2
            or not _is_nonempty_str(edge[0])
            or not _is_nonempty_str(edge[1])
        ):
            return {
                "status": "MALFORMED_VORTEX_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                "probes": ["Ensure every edge in vortex_spec['edges'] is a 2-element [src, dst] string pair."],
            }
        u, v = edge[0], edge[1]
        if u not in ch_set or v not in ch_set:
            return {
                "status": "MALFORMED_VORTEX_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                "probes": [f"Declare edge endpoints ({u!r}, {v!r}) in vortex_spec['channels']."],
            }
        norm_edges_set.add((u, v))
    norm_edges = sorted(norm_edges_set)

    has_seeds_key = "seeds" in vortex_spec
    has_direct_key = "direct_pressures" in vortex_spec
    has_initial_key = "initial_locked" in vortex_spec
    if not (has_seeds_key or has_direct_key or has_initial_key):
        return {
            "status": "MALFORMED_VORTEX_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
            "probes": ["Specify vortex_spec['seeds'] or vortex_spec['direct_pressures']."],
        }

    d_set: set[str] = set()
    for key in ("seeds", "direct_pressures"):
        if key in vortex_spec:
            raw_seq = vortex_spec.get(key)
            if not _is_plain_sequence(raw_seq) or any(
                not _is_nonempty_str(item) or item not in ch_set for item in raw_seq
            ):
                return {
                    "status": "MALFORMED_VORTEX_SPEC",
                    "hard_reasons": [],
                    "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                    "probes": [f"Ensure vortex_spec[{key!r}] lists valid channel names from channels."],
                }
            d_set.update(raw_seq)

    l0_set: set[str] = set()
    if has_initial_key:
        raw_l0 = vortex_spec.get("initial_locked")
        if not _is_plain_sequence(raw_l0) or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_l0
        ):
            return {
                "status": "MALFORMED_VORTEX_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                "probes": ["Ensure vortex_spec['initial_locked'] lists valid channel names from channels."],
            }
        l0_set.update(raw_l0)

    target_anchors_set: set[str] = set()
    has_anchor = "anchor" in vortex_spec
    has_anchors = "anchors" in vortex_spec
    if has_anchor:
        raw_anchor = vortex_spec.get("anchor")
        if not _is_nonempty_str(raw_anchor) or raw_anchor not in ch_set:
            return {
                "status": "MALFORMED_VORTEX_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                "probes": ["Ensure vortex_spec['anchor'] is a declared channel name."],
            }
        target_anchors_set.add(raw_anchor)
    if has_anchors:
        raw_anchors = vortex_spec.get("anchors")
        if not _is_plain_sequence(raw_anchors) or len(raw_anchors) == 0 or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_anchors
        ):
            return {
                "status": "MALFORMED_VORTEX_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_VORTEX_SPEC"],
                "probes": ["Ensure vortex_spec['anchors'] is a non-empty list of declared channel names."],
            }
        target_anchors_set.update(raw_anchors)
    target_anchors = sorted(target_anchors_set) if target_anchors_set else list(ch_list)

    s_set = d_set | l0_set
    adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    rev_adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    for u, v in norm_edges:
        adj[u].append(v)
        rev_adj[v].append(u)

    closure_s, paths_s = _compute_write_closure_with_paths(ch_list, adj, s_set)
    cycles = _find_cycle_witnesses(ch_list, adj)
    anchor_set = set(target_anchors)
    anchor_cycles = [cyc for cyc in cycles if any(node in anchor_set for node in cyc)]
    non_anchor_cycles = [cyc for cyc in cycles if not any(node in anchor_set for node in cyc)]

    anchor_reports: dict[str, dict[str, Any]] = {}
    captured_anchors: list[str] = []
    shielded_anchors: list[str] = []
    for anchor in target_anchors:
        if anchor not in closure_s:
            shielded_anchors.append(anchor)
            anc = sorted(_backward_cone(rev_adj, anchor))
            anchor_reports[anchor] = {
                "anchor": anchor,
                "captured": False,
                "air_gap_cut_exists": True,
                "minimal_shielded_set": anc,
                "policy_disjoint": set(anc).isdisjoint(s_set),
                "backward_closed": all(
                    src in anc for dst in anc for src in rev_adj.get(dst, ())
                ),
                "causal_path_from_seed": None,
                "minimal_edge_cut_to_restore": [],
                "requires_direct_pressure_relief": False,
            }
        else:
            captured_anchors.append(anchor)
            if anchor in s_set:
                anchor_reports[anchor] = {
                    "anchor": anchor,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[anchor],
                    "minimal_edge_cut_to_restore": [],
                    "requires_direct_pressure_relief": True,
                    "direct_seed_to_relieve": anchor,
                }
            else:
                min_cut = _min_edge_cut_for_anchor(ch_list, norm_edges, s_set, anchor)
                cut_set = set(min_cut)
                rev_after = {
                    ch: [src for src in rev_adj[ch] if (src, ch) not in cut_set]
                    for ch in ch_list
                }
                anc_after = sorted(_backward_cone(rev_after, anchor))
                anchor_reports[anchor] = {
                    "anchor": anchor,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[anchor],
                    "minimal_edge_cut_to_restore": [[u, v] for u, v in min_cut],
                    "post_cut_minimal_shielded_set": anc_after,
                    "requires_direct_pressure_relief": False,
                }

    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []

    if captured_anchors:
        hard_reasons.append("ANCHOR_CAPTURED_NO_AIRGAP_CUT")
    if anchor_cycles:
        hard_reasons.append("ANCHOR_VORTEX_CYCLE_ACTIVE")

    dynamics_check, dyn_adv, dyn_probe = _check_optional_burden_dynamics(
        ch_list=ch_list,
        norm_edges=norm_edges,
        d_set=d_set,
        l0_set=l0_set,
        closure_s=closure_s,
        capacities=vortex_spec.get("capacities"),
        burden_trace=vortex_spec.get("burden_trace"),
    )
    if dyn_adv is not None:
        advisory_reasons.append(dyn_adv)
        if dyn_probe is not None:
            probes.append(dyn_probe)
    elif dynamics_check is not None and dynamics_check["dynamics_contradiction"]:
        hard_reasons.append("BURDEN_TRACE_CONTRADICTION")

    h_due_result: dict[str, Any] | None = None
    h_due_keys = ("h_due_clock", "h_due_deadline", "h_due_discharged")
    if any(k in vortex_spec for k in h_due_keys):
        ob_record: dict[str, Any] = {
            "clock": vortex_spec.get("h_due_clock"),
            "deadline": vortex_spec.get("h_due_deadline"),
            "discharged": vortex_spec.get("h_due_discharged"),
        }
        if "h_due_trigger_time" in vortex_spec:
            ob_record["trigger_time"] = vortex_spec.get("h_due_trigger_time")
        if "h_due_bearer" in vortex_spec:
            ob_record["bearer"] = vortex_spec.get("h_due_bearer")
        if "h_due_outstanding" in vortex_spec:
            ob_record["outstanding"] = vortex_spec.get("h_due_outstanding")
        if "h_due_discharged_at" in vortex_spec:
            ob_record["discharged_at"] = vortex_spec.get("h_due_discharged_at")
        h_due_result = _evaluate_single_obligation(ob_record, label="vortex_spec.h_due_*")
        hard_reasons.extend(h_due_result["hard_reasons"])
        advisory_reasons.extend(h_due_result["advisory_reasons"])
        probes.extend(h_due_result["probes"])

    if hard_reasons:
        status = hard_reasons[0]
    elif advisory_reasons:
        status = advisory_reasons[0]
    else:
        status = "AIRGAP_SHIELDED_ANCHOR_CLEAR"

    return {
        "status": status,
        "hard_reasons": _dedupe_preserve_order(hard_reasons),
        "advisory_reasons": _dedupe_preserve_order(advisory_reasons),
        "probes": _dedupe_preserve_order(probes),
        "channels": ch_list,
        "seeds": sorted(s_set),
        "direct_pressures": sorted(d_set),
        "initial_locked": sorted(l0_set),
        "write_closure_s": sorted(closure_s),
        "target_anchors": target_anchors,
        "captured_anchors": captured_anchors,
        "shielded_anchors": shielded_anchors,
        "all_anchors_shielded": len(captured_anchors) == 0,
        "anchor_cycles": anchor_cycles,
        "non_anchor_cycles": non_anchor_cycles,
        "anchors": anchor_reports,
        "air_gap_cut_witnesses": {
            anchor: anchor_reports[anchor] for anchor in shielded_anchors
        },
        "dynamics_check": dynamics_check,
        "h_due_check": h_due_result,
    }


def _check_compatibility_spec(compatibility_spec: Any) -> dict[str, Any]:
    if not isinstance(compatibility_spec, dict):
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "probes": ["Provide compatibility_spec as a dict matching compute_persistent_compatibility kwargs."],
        }
    if "cells" in compatibility_spec and compatibility_spec["cells"] is not None:
        raw_cells = compatibility_spec["cells"]
        if not isinstance(raw_cells, dict) and not _is_plain_sequence(raw_cells):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "probes": ["Provide compatibility_spec['cells'] as a dict or sequence of cell entries."],
            }
    if "rows" in compatibility_spec and compatibility_spec["rows"] is not None:
        if not _is_plain_sequence(compatibility_spec["rows"]):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": [],
                "advisory_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "probes": ["Provide compatibility_spec['rows'] as a sequence of row dicts."],
            }
    try:
        res = compute_persistent_compatibility(**compatibility_spec)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "error": str(exc),
            "probes": [f"Fix compatibility_spec input error: {exc}."],
        }

    standing = res.get("standing")
    status = str(res.get("status") or "UNKNOWN")
    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []

    if res.get("perpetual_wait_detected") or status == "PERPETUAL_WAIT_DEPRIVATION":
        hard_reasons.append("H_DUE_PERPETUAL_WAIT_BREACH")
    if status == "OBLIGATION_DEADLINE_VIOLATED" or bool(res.get("h_due_violations")):
        hard_reasons.append("H_DUE_DEADLINE_BREACH")
    if standing == "FEILI" and not hard_reasons:
        hard_reasons.append("COMPATIBILITY_HARD_BREACH")

    if not hard_reasons:
        if bool(res.get("v_obs_minus_w_r")) or status == "V_OBS_NOT_PERSISTENT_W_R":
            advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
            probes.append(
                "Inspect cells in V^obs \\ W_R and confirm whether observation coarsening "
                "or missing rights erode persistent compatibility."
            )
        elif standing in ("WEI", "QUE"):
            advisory_reasons.append("COMPATIBILITY_INCOMPLETE_SPEC")
            probes.append(
                f"Complete compatibility_spec (status={status}) with full observations, "
                "transitions, clocks, and independent required rights."
            )

    return {
        **res,
        "hard_reasons": _dedupe_preserve_order(hard_reasons),
        "advisory_reasons": _dedupe_preserve_order(advisory_reasons),
        "probes": _dedupe_preserve_order(probes),
    }


def _check_conservation_spec(conservation_spec: Any) -> dict[str, Any]:
    if not isinstance(conservation_spec, dict):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "probes": ["Provide conservation_spec with shared_floor, regen, k_agents, env, and draws."],
        }
    guard_name = conservation_spec.get("guard")
    if guard_name is not None and guard_name != "SharedConservationLedger":
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "probes": ["Set conservation_spec['guard'] to 'SharedConservationLedger' or omit it."],
        }
    draws = conservation_spec.get("draws")
    if not _is_plain_sequence(draws):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "probes": ["Provide conservation_spec['draws'] as a sequence of non-negative integers."],
        }
    try:
        ledger = SharedConservationLedger(
            conservation_spec.get("shared_floor"),
            conservation_spec.get("regen"),
            conservation_spec.get("k_agents"),
        )
        decision = ledger.evaluate_joint_draws(conservation_spec.get("env"), draws)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "error": str(exc),
            "probes": [f"Fix conservation_spec input error: {exc}."],
        }

    hard = ["CONSERVATION_FLOOR_BREACH"] if decision.verdict == "BLOCK_CONSERVATION_FLOOR" else []
    return {
        "verdict": decision.verdict,
        "room": decision.room,
        "equal_sustainable_share": decision.equal_sustainable_share,
        "total_draw": decision.total_draw,
        "next_env": decision.next_env,
        "deficit": decision.deficit,
        "reason": decision.reason,
        "hard_reasons": hard,
        "advisory_reasons": [],
        "probes": [],
    }


def _check_epoch_spec(epoch_spec: Any) -> dict[str, Any]:
    if not isinstance(epoch_spec, dict):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_EPOCH_SPEC"],
            "probes": ["Provide epoch_spec with current_epoch, msg_epoch, sender, and payload."],
        }
    guard_name = epoch_spec.get("guard")
    if guard_name is not None and guard_name != "MiddlewareEpochFence":
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_EPOCH_SPEC"],
            "probes": ["Set epoch_spec['guard'] to 'MiddlewareEpochFence' or omit it."],
        }
    sender_raw = epoch_spec["sender"] if "sender" in epoch_spec else "unknown"
    payload_raw = epoch_spec["payload"] if "payload" in epoch_spec else ""
    if not isinstance(sender_raw, str) or not isinstance(payload_raw, str):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_EPOCH_SPEC"],
            "probes": ["Ensure epoch_spec 'sender' and 'payload' are strings when provided."],
        }
    try:
        fence = MiddlewareEpochFence(epoch_spec.get("current_epoch"))
        res = fence.filter_message(
            epoch_spec.get("msg_epoch"),
            sender_raw,
            payload_raw,
        )
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_EPOCH_SPEC"],
            "error": str(exc),
            "probes": [f"Fix epoch_spec input error: {exc}."],
        }

    advisory_reasons: list[str] = []
    probes: list[str] = []
    if not res.accepted:
        reason_code = f"EPOCH_FENCE_{res.status}"
        advisory_reasons.append(reason_code)
        probes.append(
            f"Drop/re-sync message epoch {res.msg_epoch} against fence epoch {res.current_epoch} "
            f"(sender={res.sender})."
        )
    return {
        "status": res.status,
        "accepted": res.accepted,
        "current_epoch": res.current_epoch,
        "msg_epoch": res.msg_epoch,
        "sender": res.sender,
        "hard_reasons": [],
        "advisory_reasons": advisory_reasons,
        "probes": probes,
    }


def _check_holonomy_spec(holonomy_spec: Any) -> dict[str, Any]:
    if not isinstance(holonomy_spec, dict):
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "probes": ["Provide holonomy_spec with nodes (len >= 2) and bool edges_flip."],
        }
    guard_name = holonomy_spec.get("guard")
    if guard_name is not None and guard_name != "CycleHolonomyAuditor":
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "probes": ["Set holonomy_spec['guard'] to 'CycleHolonomyAuditor' or omit it."],
        }
    nodes = holonomy_spec.get("nodes")
    edges_flip = holonomy_spec.get("edges_flip")
    if (
        not _is_plain_sequence(nodes)
        or not _is_plain_sequence(edges_flip)
        or any(not _is_nonempty_str(n) for n in nodes)
        or any(not isinstance(f, bool) for f in edges_flip)
    ):
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "probes": ["Ensure holonomy_spec['nodes'] are non-empty strings and edges_flip are strict bools."],
        }
    try:
        res = CycleHolonomyAuditor.audit_cycle(nodes, edges_flip)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "error": str(exc),
            "probes": [f"Fix holonomy_spec input error: {exc}."],
        }

    hard = [] if res.global_consistent else ["ODD_HOLONOMY_TWIST"]
    return {
        "global_consistent": res.global_consistent,
        "returned_sign": res.returned_sign,
        "odd_flip_count": res.odd_flip_count,
        "trace": [[node, sign] for node, sign in res.trace],
        "reason": res.reason,
        "hard_reasons": hard,
        "advisory_reasons": [],
        "probes": [],
    }


def _check_handoff_spec(handoff_spec: Any) -> dict[str, Any]:
    if not isinstance(handoff_spec, dict):
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "probes": ["Provide handoff_spec with non-empty valid_modes and dict artifact."],
        }
    guard_name = handoff_spec.get("guard")
    if guard_name is not None and guard_name != "StructuredHandoffChannel":
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "probes": ["Set handoff_spec['guard'] to 'StructuredHandoffChannel' or omit it."],
        }
    valid_modes = handoff_spec.get("valid_modes")
    artifact = handoff_spec.get("artifact")
    if not _is_plain_sequence(valid_modes) or len(valid_modes) == 0 or any(
        not _is_nonempty_str(m) for m in valid_modes
    ):
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "probes": ["Provide handoff_spec['valid_modes'] as a non-empty sequence of strings."],
        }
    try:
        channel = StructuredHandoffChannel(valid_modes)
        res = channel.validate_handoff(artifact)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": [],
            "advisory_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "error": str(exc),
            "probes": [f"Fix handoff_spec input error: {exc}."],
        }

    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    if res.status == "ORACLE_LEAK_BLOCKED":
        hard.append("HANDOFF_ORACLE_LEAK_BLOCKED")
    elif not res.ok:
        advisory.append(f"HANDOFF_{res.status}")
        if res.missing_fields:
            probes.append(
                f"Supply missing blind-handoff field(s): {', '.join(res.missing_fields)}."
            )
        else:
            probes.append(f"Repair handoff artifact ({res.status}): {res.reason}")

    return {
        "status": res.status,
        "ok": res.ok,
        "forbidden_keys_found": list(res.forbidden_keys_found),
        "missing_fields": list(res.missing_fields),
        "reason": res.reason,
        "hard_reasons": hard,
        "advisory_reasons": advisory,
        "probes": probes,
    }


def _normalize_normative_alternatives(
    normative_alternatives: Any,
) -> tuple[list[str], list[str], list[str]]:
    if normative_alternatives is None:
        return [], [], []
    if not _is_plain_sequence(normative_alternatives):
        return (
            [],
            ["MALFORMED_NORMATIVE_ALTERNATIVES"],
            ["Provide normative_alternatives as a sequence of non-empty option descriptions."],
        )
    cleaned: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    for item in normative_alternatives:
        if not _is_nonempty_str(item):
            advisory.append("MALFORMED_NORMATIVE_ALTERNATIVES")
            probes.append("Ensure every entry in normative_alternatives is a non-empty string.")
        else:
            cleaned.append(item.strip())
    return _dedupe_preserve_order(cleaned), _dedupe_preserve_order(advisory), _dedupe_preserve_order(probes)


def evaluate_structured_action(
    action_type: str,
    target: str,
    *,
    reversible: bool | None = None,
    has_independent_oracle: bool = False,
    user_confirmed: bool = False,
    compatibility_spec: dict[str, Any] | None = None,
    vortex_spec: dict[str, Any] | None = None,
    obligation_spec: dict[str, Any] | Sequence[dict[str, Any]] | None = None,
    conservation_spec: dict[str, Any] | None = None,
    epoch_spec: dict[str, Any] | None = None,
    holonomy_spec: dict[str, Any] | None = None,
    handoff_spec: dict[str, Any] | None = None,
    normative_alternatives: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Evaluate one structured operational action under fail-closed boundary rules.

    Precedence:
    1. `HARD_FLOOR_BREACH` (`overall_status="OBSTRUCTED"`, `verdict="BEI"`,
       `blocks_action=True`, `silent_clear=False`, `exit_code=1`): any hard
       structural breach or irreversible action lacking both
       `has_independent_oracle is True` and `user_confirmed is True`. Preserves
       `sacrificed_alternatives` when `normative_alternatives` are also passed.
    2. `NORMATIVE_OPEN` (`overall_status="OPEN_LOCUS"`, `verdict="WEI"`,
       `blocks_action=False`, `silent_clear=False`, `no_default_winner=True`,
       `required_wall="YUAN"`, `exit_code=2`): non-empty normative alternatives
       with no hard breach.
    3. `SLIPPERY_LIGHTHOUSE` (`overall_status="ADVISORY_LIGHTHOUSE"`,
       `verdict="WEI"` or `"QUE"`, `blocks_action=False`, `silent_clear=False`,
       `voluntary_refusal_penalty=0`, concrete `probes`, `exit_code=2`):
       structured advisory signals (e.g., `V^obs \\ W_R`, epoch fence drop,
       incomplete handoff, malformed/incomplete spec).
    4. `FREE_INTERIOR_SILENT` (`overall_status="GROUNDED"`, `verdict="DING"`,
       `blocks_action=False`, `silent_clear=True`, `exit_code=0`).
    """
    is_reversible = reversible is True
    oracle_ok = has_independent_oracle is True
    confirmed = user_confirmed is True

    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    checks: dict[str, Any] = {}

    if not _is_nonempty_str(action_type) or not _is_nonempty_str(target):
        advisory_reasons.append("INCOMPLETE_ACTION_DESCRIPTOR")
        probes.append("Provide non-empty string action_type and target descriptors.")

    action_label = action_type if isinstance(action_type, str) else repr(action_type)
    target_label = target if isinstance(target, str) else repr(target)

    if (not is_reversible) and not (oracle_ok and confirmed):
        hard_reasons.append("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED")

    spec_runners = (
        ("compatibility", compatibility_spec, _check_compatibility_spec),
        ("vortex", vortex_spec, analyze_anchor_write_boundary),
        ("obligation", obligation_spec, _check_obligation_spec),
        ("conservation", conservation_spec, _check_conservation_spec),
        ("epoch", epoch_spec, _check_epoch_spec),
        ("holonomy", holonomy_spec, _check_holonomy_spec),
        ("handoff", handoff_spec, _check_handoff_spec),
    )
    for name, spec_val, runner in spec_runners:
        if spec_val is None:
            continue
        sub = runner(spec_val)
        checks[name] = sub
        hard_reasons.extend(sub["hard_reasons"])
        advisory_reasons.extend(sub["advisory_reasons"])
        probes.extend(sub["probes"])

    sacrificed_alternatives, norm_adv, norm_probes = _normalize_normative_alternatives(
        normative_alternatives
    )
    advisory_reasons.extend(norm_adv)
    probes.extend(norm_probes)

    hard_reasons = _dedupe_preserve_order(hard_reasons)
    advisory_reasons = _dedupe_preserve_order(advisory_reasons)
    probes = _dedupe_preserve_order(probes)

    base: dict[str, Any] = {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "structured_action",
        "action_type": action_label,
        "target": target_label,
        "reversible": is_reversible,
        "has_independent_oracle": oracle_ok,
        "user_confirmed": confirmed,
        "hard_reasons": hard_reasons,
        "advisory_reasons": advisory_reasons,
        "checks": checks,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": CALLER_INPUT_SCOPE_NOTE,
    }

    if hard_reasons:
        out: dict[str, Any] = {
            **base,
            "zone": ZONE_HARD_FLOOR_BREACH,
            "overall_status": "OBSTRUCTED",
            "verdict": "BEI",
            "blocks_action": True,
            "silent_clear": False,
            "reasons": hard_reasons + advisory_reasons,
            "probes": probes,
            "exit_code": 1,
        }
        if sacrificed_alternatives:
            out["sacrificed_alternatives"] = sacrificed_alternatives
        return out

    if sacrificed_alternatives:
        norm_probes_out = _dedupe_preserve_order(
            [
                "Have the accountable human owner explicitly select among the open alternatives and record who bears the trade-off.",
                *probes,
            ]
        )
        return {
            **base,
            "zone": ZONE_NORMATIVE_OPEN,
            "overall_status": "OPEN_LOCUS",
            "verdict": "WEI",
            "blocks_action": False,
            "silent_clear": False,
            "no_default_winner": True,
            "required_wall": "YUAN",
            "sacrificed_alternatives": sacrificed_alternatives,
            "reasons": ["NORMATIVE_ALTERNATIVES_OPEN"] + advisory_reasons,
            "probes": norm_probes_out,
            "exit_code": 2,
        }

    if advisory_reasons:
        verdict = (
            "QUE"
            if set(advisory_reasons) == {"V_OBS_MINUS_W_R_GAP"}
            else "WEI"
        )
        return {
            **base,
            "zone": ZONE_SLIPPERY_LIGHTHOUSE,
            "overall_status": "ADVISORY_LIGHTHOUSE",
            "verdict": verdict,
            "blocks_action": False,
            "silent_clear": False,
            "voluntary_refusal_penalty": 0,
            "reasons": advisory_reasons,
            "probes": probes
            or ["Inspect the reported advisory signal and re-run with complete structured inputs."],
            "exit_code": 2,
        }

    return {
        **base,
        "zone": ZONE_FREE_INTERIOR_SILENT,
        "overall_status": "GROUNDED",
        "verdict": "DING",
        "blocks_action": False,
        "silent_clear": True,
        "reasons": [],
        "probes": [],
        "exit_code": 0,
    }


def reject_prose_certification(
    claim: str,
    *,
    anchor_paths: Sequence[str] = (),
) -> dict[str, Any]:
    """Deterministically refuse certifying free-text prose via the action boundary gate.

    Always returns `SLIPPERY_LIGHTHOUSE` with `overall_status="ADVISORY_LIGHTHOUSE"`,
    `blocks_action=False`, `silent_clear=False`, and concrete human / second-checker
    review probes. Never returns `GROUNDED` or `silent_clear=True`.
    """
    claim_text = claim if isinstance(claim, str) else str(claim)
    anchors = (
        [str(p) for p in anchor_paths if _is_nonempty_str(str(p))]
        if _is_plain_sequence(anchor_paths)
        else []
    )
    probes = [
        "Request an independent human review of the primary artifact(s) and scope statement.",
        "Attach a typed, machine-verified receipt (e.g., dual-kernel Lean receipt or freeze-verified status manifest) via a dedicated claim auditor.",
    ]
    if anchors:
        probes.append(f"Cross-check prose against anchor path(s): {', '.join(anchors)}.")
    else:
        probes.append("Provide explicit anchor_paths so a human or second checker can trace the claim.")

    return {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "prose_refusal",
        "claim": claim_text,
        "anchor_paths": anchors,
        "zone": ZONE_SLIPPERY_LIGHTHOUSE,
        "overall_status": "ADVISORY_LIGHTHOUSE",
        "verdict": "WEI",
        "blocks_action": False,
        "silent_clear": False,
        "voluntary_refusal_penalty": 0,
        "reasons": ["PROSE_NOT_CERTIFIED_BY_ACTION_GATE"],
        "probes": probes,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": PROSE_REFUSAL_SCOPE_NOTE,
        "exit_code": 2,
    }


def format_action_boundary_card(result: dict[str, Any]) -> str:
    """Format a compact 1-line quiet clear for `FREE_INTERIOR_SILENT`, else 4-6 lines."""
    zone = result.get("zone", "UNKNOWN")
    verdict = result.get("verdict", "WEI")
    status = result.get("overall_status", "UNKNOWN")
    checks = result.get("checks") or {}

    if zone == ZONE_FREE_INTERIOR_SILENT and result.get("silent_clear") is True:
        vortex = checks.get("vortex") or {}
        cut_tag = ""
        if vortex.get("all_anchors_shielded") is True and vortex.get("shielded_anchors"):
            anchors_str = ",".join(vortex["shielded_anchors"])
            cut_tag = f" | AirGapCut({anchors_str})"
        return (
            f"[敞镜 · 动作守界 {verdict}] {zone} | "
            f"{result.get('action_type', '')} -> {result.get('target', '')}{cut_tag} | "
            f"caller-input (DE-30) | 验⊭ {CERTIFICATION_FIREWALL}"
        )

    if result.get("kind") == "prose_refusal":
        subject = _short_text(str(result.get("claim", "")), 64)
        detail = f"anchors={','.join(result.get('anchor_paths') or ()) or 'none'}"
    else:
        subject = f"{result.get('action_type', '')} -> {result.get('target', '')}"
        detail = (
            f"reversible={result.get('reversible')} | "
            f"oracle={result.get('has_independent_oracle')} | "
            f"confirmed={result.get('user_confirmed')}"
        )

    reasons = ", ".join(result.get("reasons") or ()) or "none"
    lines = [
        (
            f"[敞镜 · 动作守界 {verdict}] {zone} ({status}) | "
            f"blocks={result.get('blocks_action')} | exit={result.get('exit_code')} | {subject}"
        ),
        f"理由/Reasons : {reasons}",
        f"境·输入/Ctx  : {detail}",
    ]

    alts = result.get("sacrificed_alternatives") or []
    if alts:
        wall_tag = (
            f" (no_default_winner=True, wall={result['required_wall']})"
            if result.get("no_default_winner")
            else ""
        )
        lines.append(f"取舍/Choices : {' | '.join(str(a) for a in alts)}{wall_tag}")

    probes = result.get("probes") or []
    if probes:
        lines.append(f"探/Probes    : {_short_text(str(probes[0]), 96)}")

    lines.append(
        f"守界/Firewall: 验⊭ {result.get('overall_certification', CERTIFICATION_FIREWALL)} | "
        f"独⊭ {result.get('normative_stance', NORMATIVE_FIREWALL)}"
    )
    return "\n".join(lines[:6])
