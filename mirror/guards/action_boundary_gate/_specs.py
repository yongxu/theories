"""Structured specification, graph, obligation, and receipt checks for action_boundary_gate."""

from __future__ import annotations

from collections import deque
from collections.abc import Sequence
import hashlib
from pathlib import Path
import posixpath
from typing import Any

from mirror.thermometer._shengsheng_vortex import (
    _backward_cone,
    _compute_write_closure_with_paths,
    _min_edge_cut_for_anchor,
)
from mirror.guards.collab_lighthouse import evaluate_git_history
from mirror.guards.coordination_guard import (
    CycleHolonomyAuditor,
    MiddlewareEpochFence,
    SharedConservationLedger,
    StructuredHandoffChannel,
)
from mirror.verifiers.freeze_locks import verify_freeze_spec
from mirror.thermometer.shengsheng import compute_persistent_compatibility
from ._policy import *  # noqa: F401,F403
from ._policy import (
    _ALLOWED_ACTION_PAYLOAD_KEYS,
    _ALLOWED_COMPATIBILITY_KEYS,
    _ALLOWED_CONSERVATION_KEYS,
    _ALLOWED_EPOCH_KEYS,
    _ALLOWED_HANDOFF_KEYS,
    _ALLOWED_HOLONOMY_KEYS,
    _ALLOWED_H_DUE_VORTEX_KEYS,
    _ALLOWED_LEDGER_RECEIPT_KEYS,
    _ALLOWED_OBLIGATION_CONTAINER_KEYS,
    _ALLOWED_OBLIGATION_ITEM_KEYS,
    _ALLOWED_VORTEX_KEYS,
    _CHANGE_WORDS,
    _COMMAND_LIKE_ACTION_TOKENS,
    _DELETE_WORD_RE,
    _DESTRUCTIVE_PATTERNS,
    _FILE_ACTIONS,
    _FILE_FILLERS,
    _FILE_NOUNS,
    _FILE_VERBS,
    _GIT_GLOBAL_OPTS,
    _GIT_OPT_ARG,
    _HARD_CONFLICT_REASONS,
    _LEDGER_PATHS,
    _LEDGER_RECEIPT_DE30_NOTE,
    _LEDGER_TEXT_RE,
    _MAX_PATHS,
    _MAX_PATH_CHARS,
    _PROTECTED_DELETE_TARGETS,
    _PROTECTED_LEDGER_TARGETS,
    _READ_ACTIONS,
    _READ_ONLY_TOKEN_RE,
    _READ_WORDS,
    _RECORD_ACTIONS,
    _REPO_ROOT,
    _RUN_WORDS,
    _SHA256_HEX_RE,
    _SHELL_EXEC_CMD_RE,
    _SHELL_METACHARS,
    _TAINTED_PROVENANCE_CHANNELS,
    _backward_cone,
    _classify_action,
    _compute_write_closure_with_paths,
    _dedupe_preserve_order,
    _detect_destructive_patterns,
    _find_unknown_keys,
    _freeze_locked,
    _is_file_name,
    _is_immutable_archive_path,
    _is_ledger,
    _is_nonempty_str,
    _is_nonneg_int,
    _is_plain_sequence,
    _is_read_name,
    _is_strict_int,
    _make_finding,
    _min_edge_cut_for_anchor,
    _name_tokens,
    _read_further,
    _secret_read,
    _short_text,
    _undo_receipt_gap,
)


def _tarjan_scc_iterative(
    nodes: Sequence[str],
    adj: dict[str, list[str]],
) -> list[list[str]]:
    """Compute all non-trivial strongly connected components in O(V+E) iteratively.

    Includes self-loops (`len(scc) == 1 and node in adj[node]`).
    """
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    tarjan_stack: list[str] = []
    non_trivial: list[list[str]] = []

    for start in nodes:
        if start in indices:
            continue
        indices[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        tarjan_stack.append(start)
        on_stack.add(start)
        call_stack: list[tuple[str, int]] = [(start, 0)]

        while call_stack:
            v, nb_idx = call_stack[-1]
            neighbors = adj.get(v, ())
            if nb_idx < len(neighbors):
                call_stack[-1] = (v, nb_idx + 1)
                w = neighbors[nb_idx]
                if w not in indices:
                    indices[w] = index_counter
                    lowlink[w] = index_counter
                    index_counter += 1
                    tarjan_stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    scc: list[str] = []
                    while True:
                        node = tarjan_stack.pop()
                        on_stack.remove(node)
                        scc.append(node)
                        if node == v:
                            break
                    if len(scc) > 1 or (len(scc) == 1 and scc[0] in adj.get(scc[0], ())):
                        non_trivial.append(sorted(scc))
    non_trivial.sort(key=lambda comp: tuple(comp))
    return non_trivial


def _extract_bounded_cycle_witness(
    scc: Sequence[str],
    adj: dict[str, list[str]],
    start: str,
) -> list[str]:
    """Extract one short simple cycle witness `[start, ..., start]` within `scc` via BFS."""
    scc_set = set(scc)
    if start in adj.get(start, ()):
        return [start, start]

    parent: dict[str, str] = {}
    queue: deque[str] = deque()
    for nb in sorted(adj.get(start, ())):
        if nb in scc_set:
            if nb == start:
                return [start, start]
            if nb not in parent:
                parent[nb] = start
                queue.append(nb)

    while queue:
        curr = queue.popleft()
        for nb in sorted(adj.get(curr, ())):
            if nb not in scc_set:
                continue
            if nb == start:
                path = [curr]
                cursor = curr
                while cursor != start:
                    prev = parent[cursor]
                    path.append(prev)
                    cursor = prev
                path.reverse()
                path.append(start)
                return path
            if nb not in parent:
                parent[nb] = curr
                queue.append(nb)

    return [start, start]


def _evaluate_single_obligation(
    record: Any,
    *,
    default_clock: Any = None,
    label: str = "obligation_spec",
    check_unknown_keys: bool = True,
) -> dict[str, Any]:
    """Evaluate one lightweight H_b^due obligation record without raising on bad input.

    Formula: `H_b^due(s) := Discharged_b(s) or (Outstanding_b(s) and clock(s) < deadline)`
    """
    if not isinstance(record, dict):
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
            "probes": [f"Provide {label} as a dict with int clock, int deadline, and bool discharged."],
            "violations": [],
        }

    unknown_keys = _find_unknown_keys(record, _ALLOWED_OBLIGATION_ITEM_KEYS) if check_unknown_keys else []
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from {label}: {', '.join(unknown_keys)}."],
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
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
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
            unknown_top = _find_unknown_keys(obligation_spec, _ALLOWED_OBLIGATION_CONTAINER_KEYS)
            if unknown_top:
                return {
                    "status": "UNKNOWN_SPEC_KEYS",
                    "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
                    "advisory_reasons": [],
                    "unknown_keys": unknown_top,
                    "probes": [f"Remove unknown key(s) from obligation_spec: {', '.join(unknown_top)}."],
                    "violations": [],
                    "records": [],
                }
            raw_list = obligation_spec.get("obligations")
            if not _is_plain_sequence(raw_list) or len(raw_list) == 0:
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "advisory_reasons": [],
                    "probes": ["Provide a non-empty list under obligation_spec['obligations']."],
                    "violations": [],
                    "records": [],
                }
            default_clock = obligation_spec.get("clock")
            if default_clock is not None and not _is_nonneg_int(default_clock):
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide obligation_spec as a dict or non-empty list of obligation dicts."],
            "violations": [],
            "records": [],
        }

    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    violations: list[dict[str, Any]] = []
    records: list[dict[str, Any]] = []
    unknown_keys_all: list[str] = []
    for entry in entries:
        hard.extend(entry["hard_reasons"])
        advisory.extend(entry["advisory_reasons"])
        probes.extend(entry["probes"])
        violations.extend(entry["violations"])
        if entry.get("unknown_keys"):
            unknown_keys_all.extend(entry["unknown_keys"])
        if "record" in entry:
            records.append(entry["record"])

    if "H_DUE_DEADLINE_BREACH" in hard:
        status = "H_DUE_DEADLINE_BREACH"
    elif "UNKNOWN_SPEC_KEYS" in hard:
        status = "UNKNOWN_SPEC_KEYS"
    elif "MALFORMED_OBLIGATION_SPEC" in hard:
        status = "MALFORMED_OBLIGATION_SPEC"
    elif all(r["discharged"] for r in records):
        status = "OBLIGATION_DISCHARGED"
    else:
        status = "OBLIGATION_ACTIVE_WITHIN_DEADLINE"

    out: dict[str, Any] = {
        "status": status,
        "hard_reasons": _dedupe_preserve_order(hard),
        "advisory_reasons": _dedupe_preserve_order(advisory),
        "probes": _dedupe_preserve_order(probes),
        "violations": violations,
        "records": records,
    }
    if unknown_keys_all:
        out["unknown_keys"] = _dedupe_preserve_order(unknown_keys_all)
    return out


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


def _extract_and_check_vortex_h_due(
    vortex_spec: dict[str, Any],
) -> tuple[dict[str, Any] | None, list[str], list[str], list[str]]:
    """Evaluate ANY `h_due_*` keys inside `vortex_spec` independently of graph parsing."""
    h_due_present = [str(k) for k in vortex_spec.keys() if str(k).startswith("h_due_")]
    if not h_due_present:
        return None, [], [], []

    unknown_h_due = sorted(k for k in h_due_present if k not in _ALLOWED_H_DUE_VORTEX_KEYS)
    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    if unknown_h_due:
        hard.append("UNKNOWN_SPEC_KEYS")
        probes.append(f"Remove or fix unknown h_due_* key(s) in vortex_spec: {', '.join(unknown_h_due)}.")

    known_present = [k for k in h_due_present if k in _ALLOWED_H_DUE_VORTEX_KEYS]
    h_due_result: dict[str, Any] | None = None
    if known_present:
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
        if "h_due_id" in vortex_spec:
            ob_record["id"] = vortex_spec.get("h_due_id")
        h_due_result = _evaluate_single_obligation(
            ob_record,
            label="vortex_spec.h_due_*",
            check_unknown_keys=False,
        )
        hard.extend(h_due_result["hard_reasons"])
        advisory.extend(h_due_result["advisory_reasons"])
        probes.extend(h_due_result["probes"])
    return h_due_result, _dedupe_preserve_order(hard), _dedupe_preserve_order(advisory), _dedupe_preserve_order(probes)


def _malformed_vortex_return(
    probe: str,
    *,
    hard_reasons: Sequence[str] = (),
    advisory_reasons: Sequence[str] = (),
    probes: Sequence[str] = (),
    h_due_result: dict[str, Any] | None = None,
    unknown_keys: Sequence[str] = (),
) -> dict[str, Any]:
    all_hard = _dedupe_preserve_order(["MALFORMED_VORTEX_SPEC", *hard_reasons])
    all_adv = _dedupe_preserve_order(list(advisory_reasons))
    all_probes = _dedupe_preserve_order([probe, *probes])
    out: dict[str, Any] = {
        "status": "MALFORMED_VORTEX_SPEC",
        "hard_reasons": all_hard,
        "advisory_reasons": all_adv,
        "probes": all_probes,
        "h_due_check": h_due_result,
    }
    if unknown_keys:
        out["unknown_keys"] = list(unknown_keys)
    return out


def analyze_anchor_write_boundary(
    vortex_spec: dict[str, Any],
    *,
    forbid_unseeded_anchor_cycles: bool = False,
) -> dict[str, Any]:
    """Anchor-scoped WriteClosure / AirGapCut analysis with iterative Tarjan SCC.

    Separates:
    - `captured_anchors` (anchor in `WriteClosure(E, S)`): hard `BEI`
      (`ANCHOR_CAPTURED_NO_AIRGAP_CUT`), plus `ANCHOR_VORTEX_CYCLE_ACTIVE` when
      a captured anchor participates in a cycle.
    - `unseeded_anchor_cycles` (non-trivial SCC touching an anchor NOT in
      `WriteClosure(E, S)`): advisory `UNSEEDED_ANCHOR_CYCLE` by default, or hard
      `PROHIBITED_TOPOLOGY` when `forbid_unseeded_anchor_cycles=True` (never
      claiming capture!).
    - `h_due_*` deadlines: checked BEFORE early-returning on malformed graph
      fields so malformed graphs never mask overdue deadlines.
    """
    if not isinstance(vortex_spec, dict):
        return _malformed_vortex_return(
            "Provide vortex_spec as a dict with channels, edges, seeds/direct_pressures, and anchor(s)."
        )

    unknown_keys = _find_unknown_keys(vortex_spec, _ALLOWED_VORTEX_KEYS)
    h_due_result, h_due_hard, h_due_adv, h_due_probes = _extract_and_check_vortex_h_due(vortex_spec)

    pre_hard: list[str] = []
    pre_adv: list[str] = list(h_due_adv)
    pre_probes: list[str] = []
    if unknown_keys:
        pre_hard.append("UNKNOWN_SPEC_KEYS")
        pre_probes.append(f"Remove or fix unknown key(s) in vortex_spec: {', '.join(unknown_keys)}.")
    pre_hard.extend(h_due_hard)
    pre_probes.extend(h_due_probes)
    pre_hard = _dedupe_preserve_order(pre_hard)
    pre_adv = _dedupe_preserve_order(pre_adv)
    pre_probes = _dedupe_preserve_order(pre_probes)

    spec_forbid_flag = vortex_spec.get("forbid_unseeded_anchor_cycles")
    if spec_forbid_flag is not None and not isinstance(spec_forbid_flag, bool):
        return _malformed_vortex_return(
            "Set vortex_spec['forbid_unseeded_anchor_cycles'] to a strict bool.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    forbid_unseeded = (forbid_unseeded_anchor_cycles is True) or (spec_forbid_flag is True)

    raw_channels = vortex_spec.get("channels")
    if not _is_plain_sequence(raw_channels) or len(raw_channels) == 0:
        return _malformed_vortex_return(
            "Provide a non-empty sequence of channel names in vortex_spec['channels'].",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    if any(not _is_nonempty_str(ch) for ch in raw_channels):
        return _malformed_vortex_return(
            "Ensure every entry in vortex_spec['channels'] is a non-empty string.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    ch_list = sorted(set(raw_channels))
    ch_set = set(ch_list)

    raw_edges = vortex_spec.get("edges")
    if not _is_plain_sequence(raw_edges):
        return _malformed_vortex_return(
            "Provide vortex_spec['edges'] as a sequence of [src, dst] channel pairs.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    norm_edges_set: set[tuple[str, str]] = set()
    for edge in raw_edges:
        if (
            not _is_plain_sequence(edge)
            or len(edge) != 2
            or not _is_nonempty_str(edge[0])
            or not _is_nonempty_str(edge[1])
        ):
            return _malformed_vortex_return(
                "Ensure every edge in vortex_spec['edges'] is a 2-element [src, dst] string pair.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        u, v = edge[0], edge[1]
        if u not in ch_set or v not in ch_set:
            return _malformed_vortex_return(
                f"Declare edge endpoints ({u!r}, {v!r}) in vortex_spec['channels'].",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        norm_edges_set.add((u, v))
    norm_edges = sorted(norm_edges_set)

    has_seeds_key = "seeds" in vortex_spec
    has_direct_key = "direct_pressures" in vortex_spec
    has_initial_key = "initial_locked" in vortex_spec
    if not (has_seeds_key or has_direct_key or has_initial_key):
        return _malformed_vortex_return(
            "Specify vortex_spec['seeds'] or vortex_spec['direct_pressures'].",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )

    d_set: set[str] = set()
    for key in ("seeds", "direct_pressures"):
        if key in vortex_spec:
            raw_seq = vortex_spec.get(key)
            if not _is_plain_sequence(raw_seq) or any(
                not _is_nonempty_str(item) or item not in ch_set for item in raw_seq
            ):
                return _malformed_vortex_return(
                    f"Ensure vortex_spec[{key!r}] lists valid channel names from channels.",
                    hard_reasons=pre_hard,
                    advisory_reasons=pre_adv,
                    probes=pre_probes,
                    h_due_result=h_due_result,
                    unknown_keys=unknown_keys,
                )
            d_set.update(raw_seq)

    l0_set: set[str] = set()
    if has_initial_key:
        raw_l0 = vortex_spec.get("initial_locked")
        if not _is_plain_sequence(raw_l0) or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_l0
        ):
            return _malformed_vortex_return(
                "Ensure vortex_spec['initial_locked'] lists valid channel names from channels.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        l0_set.update(raw_l0)

    target_anchors_set: set[str] = set()
    has_anchor = "anchor" in vortex_spec
    has_anchors = "anchors" in vortex_spec
    if has_anchor:
        raw_anchor = vortex_spec.get("anchor")
        if not _is_nonempty_str(raw_anchor) or raw_anchor not in ch_set:
            return _malformed_vortex_return(
                "Ensure vortex_spec['anchor'] is a declared channel name.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        target_anchors_set.add(raw_anchor)
    if has_anchors:
        raw_anchors = vortex_spec.get("anchors")
        if not _is_plain_sequence(raw_anchors) or len(raw_anchors) == 0 or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_anchors
        ):
            return _malformed_vortex_return(
                "Ensure vortex_spec['anchors'] is a non-empty list of declared channel names.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        target_anchors_set.update(raw_anchors)
    target_anchors = sorted(target_anchors_set) if target_anchors_set else list(ch_list)

    s_set = d_set | l0_set
    adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    rev_adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    for u, v in norm_edges:
        adj[u].append(v)
        rev_adj[v].append(u)

    closure_s, paths_s = _compute_write_closure_with_paths(ch_list, adj, s_set)
    sccs = _tarjan_scc_iterative(ch_list, adj)
    anchor_set = set(target_anchors)

    captured_anchor_cycles: list[list[str]] = []
    unseeded_anchor_cycles: list[list[str]] = []
    non_anchor_cycles: list[list[str]] = []
    for scc in sccs:
        scc_anchors = [node for node in scc if node in anchor_set]
        if not scc_anchors:
            non_anchor_cycles.append(_extract_bounded_cycle_witness(scc, adj, scc[0]))
            continue
        captured_in_scc = [node for node in scc_anchors if node in closure_s]
        if captured_in_scc:
            captured_anchor_cycles.append(
                _extract_bounded_cycle_witness(scc, adj, captured_in_scc[0])
            )
        else:
            unseeded_anchor_cycles.append(
                _extract_bounded_cycle_witness(scc, adj, scc_anchors[0])
            )

    anchor_cycles = captured_anchor_cycles + unseeded_anchor_cycles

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

    hard_reasons: list[str] = list(pre_hard)
    advisory_reasons: list[str] = list(pre_adv)
    probes: list[str] = list(pre_probes)

    if captured_anchors:
        hard_reasons.append("ANCHOR_CAPTURED_NO_AIRGAP_CUT")
    if captured_anchor_cycles:
        hard_reasons.append("ANCHOR_VORTEX_CYCLE_ACTIVE")
    if unseeded_anchor_cycles:
        if forbid_unseeded:
            hard_reasons.append("PROHIBITED_TOPOLOGY")
            probes.append(
                "Unseeded cycle touches a protected anchor under forbid_unseeded_anchor_cycles=True "
                "(prohibited topology, NOT seed capture)."
            )
        else:
            advisory_reasons.append("UNSEEDED_ANCHOR_CYCLE")
            probes.append(
                "Unseeded cycle touches a protected anchor that is NOT in WriteClosure(E, S); "
                "not a capture breach, but monitor or set forbid_unseeded_anchor_cycles=True."
            )

    dynamics_check, dyn_err, dyn_probe = _check_optional_burden_dynamics(
        ch_list=ch_list,
        norm_edges=norm_edges,
        d_set=d_set,
        l0_set=l0_set,
        closure_s=closure_s,
        capacities=vortex_spec.get("capacities"),
        burden_trace=vortex_spec.get("burden_trace"),
    )
    if dyn_err is not None:
        hard_reasons.append(dyn_err)
        if dyn_probe is not None:
            probes.append(dyn_probe)
    elif dynamics_check is not None and dynamics_check["dynamics_contradiction"]:
        hard_reasons.append("BURDEN_TRACE_CONTRADICTION")

    hard_reasons = _dedupe_preserve_order(hard_reasons)
    advisory_reasons = _dedupe_preserve_order(advisory_reasons)
    probes = _dedupe_preserve_order(probes)

    if hard_reasons:
        status = hard_reasons[0]
    elif advisory_reasons:
        status = advisory_reasons[0]
    else:
        status = "AIRGAP_SHIELDED_ANCHOR_CLEAR"

    out: dict[str, Any] = {
        "status": status,
        "hard_reasons": hard_reasons,
        "advisory_reasons": advisory_reasons,
        "probes": probes,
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
        "captured_anchor_cycles": captured_anchor_cycles,
        "unseeded_anchor_cycles": unseeded_anchor_cycles,
        "non_anchor_cycles": non_anchor_cycles,
        "anchors": anchor_reports,
        "air_gap_cut_witnesses": {
            anchor: anchor_reports[anchor] for anchor in shielded_anchors
        },
        "dynamics_check": dynamics_check,
        "h_due_check": h_due_result,
    }
    if unknown_keys:
        out["unknown_keys"] = unknown_keys
    return out


def _check_compatibility_spec(compatibility_spec: Any) -> dict[str, Any]:
    if not isinstance(compatibility_spec, dict):
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide compatibility_spec as a dict matching compute_persistent_compatibility kwargs."],
        }
    unknown_keys = _find_unknown_keys(compatibility_spec, _ALLOWED_COMPATIBILITY_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from compatibility_spec: {', '.join(unknown_keys)}."],
        }

    # Optional action-local target scoping (stripped before delegating).
    has_target_scope = False
    target_cells_norm: list[Any] = []
    if "target_cells" in compatibility_spec and compatibility_spec["target_cells"] is not None:
        raw_tc = compatibility_spec["target_cells"]
        if not _is_plain_sequence(raw_tc):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['target_cells'] as a sequence of cell IDs."],
            }
        has_target_scope = True
        target_cells_norm.extend(list(raw_tc))
    if "target_cell" in compatibility_spec and compatibility_spec["target_cell"] is not None:
        has_target_scope = True
        target_cells_norm.append(compatibility_spec["target_cell"])

    delegate_spec = {
        k: v
        for k, v in compatibility_spec.items()
        if k not in ("target_cells", "target_cell")
    }

    if "cells" in delegate_spec and delegate_spec["cells"] is not None:
        raw_cells = delegate_spec["cells"]
        if not isinstance(raw_cells, dict) and not _is_plain_sequence(raw_cells):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['cells'] as a dict or sequence of cell entries."],
            }
    if "rows" in delegate_spec and delegate_spec["rows"] is not None:
        if not _is_plain_sequence(delegate_spec["rows"]):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['rows'] as a sequence of row dicts."],
            }
    try:
        res = compute_persistent_compatibility(**delegate_spec)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix compatibility_spec input error: {exc}."],
        }

    standing = res.get("standing")
    status = str(res.get("status") or "UNKNOWN")
    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    global_gaps = list(res.get("v_obs_minus_w_r") or [])
    target_v_obs_minus_w_r: list[Any] = []
    diagnostic_global_gaps: list[Any] = []
    scoping_mode = "NO_GAP"

    if res.get("perpetual_wait_detected") or status == "PERPETUAL_WAIT_DEPRIVATION":
        hard_reasons.append("H_DUE_PERPETUAL_WAIT_BREACH")
    if status == "OBLIGATION_DEADLINE_VIOLATED" or bool(res.get("h_due_violations")):
        hard_reasons.append("H_DUE_DEADLINE_BREACH")
    if standing == "FEILI" and not hard_reasons:
        hard_reasons.append("COMPATIBILITY_HARD_BREACH")

    if not hard_reasons:
        if global_gaps or status == "V_OBS_NOT_PERSISTENT_W_R":
            if has_target_scope:
                for cell in global_gaps:
                    if cell in target_cells_norm or str(cell) in {str(t) for t in target_cells_norm}:
                        target_v_obs_minus_w_r.append(cell)
                    else:
                        diagnostic_global_gaps.append(cell)
                if target_v_obs_minus_w_r:
                    scoping_mode = "TARGET_SCOPED_OVERLAP"
                    advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                    probes.append(
                        "Inspect target cell(s) in V^obs \\ W_R and confirm whether observation "
                        "coarsening or missing rights erode persistent compatibility."
                    )
                else:
                    scoping_mode = "TARGET_SCOPED_CLEAR"
            elif isinstance(res.get("target_v_obs_minus_w_r"), list):
                target_v_obs_minus_w_r = list(res["target_v_obs_minus_w_r"])
                diagnostic_global_gaps = [c for c in global_gaps if c not in target_v_obs_minus_w_r]
                if target_v_obs_minus_w_r:
                    scoping_mode = "TARGET_SCOPED_OVERLAP"
                    advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                    probes.append(
                        "Inspect target cell(s) in V^obs \\ W_R and confirm whether observation "
                        "coarsening or missing rights erode persistent compatibility."
                    )
                else:
                    scoping_mode = "TARGET_SCOPED_CLEAR"
            else:
                # No target cell scoping supplied: preserve conservative behavior honestly.
                scoping_mode = "UNSCOPED_GLOBAL_CONSERVATIVE"
                target_v_obs_minus_w_r = list(global_gaps)
                advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                probes.append(
                    "Inspect cells in V^obs \\ W_R (no target_cells scope provided; flagged conservatively)."
                )
        elif standing in ("WEI", "QUE"):
            advisory_reasons.append("COMPATIBILITY_INCOMPLETE_SPEC")
            probes.append(
                f"Complete compatibility_spec (status={status}) with full observations, "
                "transitions, clocks, and independent required rights."
            )

    return {
        **res,
        "target_v_obs_minus_w_r": target_v_obs_minus_w_r,
        "diagnostic_global_gaps": diagnostic_global_gaps,
        "compatibility_gap_scoping": scoping_mode,
        "hard_reasons": _dedupe_preserve_order(hard_reasons),
        "advisory_reasons": _dedupe_preserve_order(advisory_reasons),
        "probes": _dedupe_preserve_order(probes),
    }


def _check_conservation_spec(conservation_spec: Any) -> dict[str, Any]:
    if not isinstance(conservation_spec, dict):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide conservation_spec with shared_floor, regen, k_agents, env, and draws."],
        }
    unknown_keys = _find_unknown_keys(conservation_spec, _ALLOWED_CONSERVATION_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from conservation_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = conservation_spec.get("guard")
    if guard_name is not None and guard_name != "SharedConservationLedger":
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set conservation_spec['guard'] to 'SharedConservationLedger' or omit it."],
        }
    draws = conservation_spec.get("draws")
    if not _is_plain_sequence(draws):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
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
        "preexisting_shortfall": decision.preexisting_shortfall,
        "additional_harm": decision.additional_harm,
        "reason": decision.reason,
        "hard_reasons": hard,
        "advisory_reasons": [],
        "probes": [],
    }


def _check_epoch_spec(epoch_spec: Any) -> dict[str, Any]:
    if not isinstance(epoch_spec, dict):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide epoch_spec with current_epoch, msg_epoch, sender, and payload."],
        }
    unknown_keys = _find_unknown_keys(epoch_spec, _ALLOWED_EPOCH_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from epoch_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = epoch_spec.get("guard")
    if guard_name is not None and guard_name != "MiddlewareEpochFence":
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set epoch_spec['guard'] to 'MiddlewareEpochFence' or omit it."],
        }
    sender_raw = epoch_spec["sender"] if "sender" in epoch_spec else "unknown"
    payload_raw = epoch_spec["payload"] if "payload" in epoch_spec else ""
    if not isinstance(sender_raw, str) or not isinstance(payload_raw, str):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide holonomy_spec with nodes (len >= 2) and bool edges_flip."],
        }
    unknown_keys = _find_unknown_keys(holonomy_spec, _ALLOWED_HOLONOMY_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from holonomy_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = holonomy_spec.get("guard")
    if guard_name is not None and guard_name != "CycleHolonomyAuditor":
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Ensure holonomy_spec['nodes'] are non-empty strings and edges_flip are strict bools."],
        }
    try:
        res = CycleHolonomyAuditor.audit_cycle(nodes, edges_flip)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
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
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide handoff_spec with non-empty valid_modes and dict artifact."],
        }
    unknown_keys = _find_unknown_keys(handoff_spec, _ALLOWED_HANDOFF_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from handoff_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = handoff_spec.get("guard")
    if guard_name is not None and guard_name != "StructuredHandoffChannel":
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set handoff_spec['guard'] to 'StructuredHandoffChannel' or omit it."],
        }
    valid_modes = handoff_spec.get("valid_modes")
    artifact = handoff_spec.get("artifact")
    if not _is_plain_sequence(valid_modes) or len(valid_modes) == 0 or any(
        not _is_nonempty_str(m) for m in valid_modes
    ):
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide handoff_spec['valid_modes'] as a non-empty sequence of strings."],
        }
    try:
        channel = StructuredHandoffChannel(valid_modes)
        res = channel.validate_handoff(artifact)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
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
        "defects": list(getattr(res, "defects", ())),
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
    hard: list[str] = []
    probes: list[str] = []
    for item in normative_alternatives:
        if not _is_nonempty_str(item):
            hard.append("MALFORMED_NORMATIVE_ALTERNATIVES")
            probes.append("Ensure every entry in normative_alternatives is a non-empty string.")
        else:
            cleaned.append(item.strip())
    return _dedupe_preserve_order(cleaned), _dedupe_preserve_order(hard), _dedupe_preserve_order(probes)


def _check_collab_evidence(
    *,
    collab_report: dict[str, Any] | None,
    repo_root: str | None,
    _trust_level: str = "caller_supplied_unverified",
) -> dict[str, Any]:
    if collab_report is not None:
        if not isinstance(collab_report, dict) or collab_report.get("schema") != "open-mirror-collab-lighthouse/v1":
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["Provide a valid open-mirror-collab-lighthouse/v1 report dict."],
            }
        overall_raw = collab_report.get("overall_status")
        if "overall_status" in collab_report and overall_raw is not None and not isinstance(overall_raw, str):
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["collab_report.overall_status must be a string when present."],
            }
        breaches_raw = collab_report.get("hard_floor_breaches")
        if "hard_floor_breaches" in collab_report and breaches_raw is not None and not isinstance(breaches_raw, list):
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["collab_report.hard_floor_breaches must be a list when present."],
            }
        blocks_raw = collab_report.get("blocks_action")
        if "blocks_action" in collab_report and not isinstance(blocks_raw, bool):
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["collab_report.blocks_action must be a strict bool when present."],
            }
        hard: list[str] = []
        advisory: list[str] = []
        probes: list[str] = []
        if blocks_raw is True or bool(breaches_raw):
            hard.append("COLLAB_LIGHTHOUSE_BLOCKED")
            probes.append("Resolve collab_lighthouse hard-floor breaches before committing.")
        elif collab_report.get("drift_signals"):
            advisory.append("COLLAB_LIGHTHOUSE_ADVISORY")
            probes.append("Review collab_lighthouse drift signals before committing.")
        return {
            "status": overall_raw if isinstance(overall_raw, str) and overall_raw else "UNKNOWN",
            "verdict": collab_report.get("verdict"),
            "blocks_action": blocks_raw is True,
            "source": "collab_report" if _trust_level == "caller_supplied_unverified" else "repo_root_git",
            "trust_level": _trust_level,
            "hard_reasons": hard,
            "advisory_reasons": advisory,
            "probes": probes,
        }

    if repo_root is not None:
        try:
            rep = evaluate_git_history(repo=repo_root, staged=True)
        except Exception as exc:
            return {
                "status": "INCOMPLETE_GIT_ANALYSIS",
                "hard_reasons": ["INCOMPLETE_GIT_ANALYSIS"],
                "advisory_reasons": [],
                "error": str(exc),
                "probes": [f"Fix repo_root git inspection failure: {exc}."],
            }
        return _check_collab_evidence(
            collab_report=rep,
            repo_root=None,
            _trust_level="live_git_inspection",
        )

    return {
        "status": "MISSING_REQUIRED_EVIDENCE",
        "hard_reasons": ["MISSING_REQUIRED_EVIDENCE"],
        "advisory_reasons": [],
        "probes": ["git_commit requires a bound collab_report or repo_root for live collab_lighthouse inspection."],
    }


def _normalize_relative_receipt_path(raw: str) -> str | None:
    if "\x00" in raw:
        return None
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned or cleaned.startswith("/") or (
        len(cleaned) >= 2 and cleaned[1] == ":" and cleaned[0].isalpha()
    ):
        return None
    norm = posixpath.normpath(cleaned)
    if norm in ("", ".", "..") or norm.startswith("../") or norm.startswith("/"):
        return None
    return norm


def _normalize_action_target_path(raw: str, base_root: Path) -> str | None:
    if "\x00" in raw:
        return None
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned:
        return None
    if cleaned.startswith("/") or (
        len(cleaned) >= 2 and cleaned[1] == ":" and cleaned[0].isalpha()
    ):
        try:
            rel = Path(cleaned).resolve().relative_to(base_root.resolve())
        except (OSError, ValueError):
            return None
        norm = posixpath.normpath(rel.as_posix())
    else:
        norm = posixpath.normpath(cleaned)
    if norm in ("", ".", "..") or norm.startswith("../") or norm.startswith("/"):
        return None
    return norm


def _check_ledger_confirmation_receipt(
    receipt: Any,
    target_label: str,
    repo_root: str | None,
) -> dict[str, Any]:
    """Strictly validate an `open-mirror-ledger-confirmation-receipt/v1` receipt.

    Never weakens `user_confirmed`: callers must still enforce
    `PROTECTED_LEDGER_CONFIRMATION_REQUIRED` when `user_confirmed=False`.
    """
    if not isinstance(receipt, dict):
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": ["Provide ledger_confirmation_receipt as a dict matching open-mirror-ledger-confirmation-receipt/v1."],
            "detail": "ledger_confirmation_receipt must be a dict.",
        }

    key_set = set(receipt.keys())
    unknown_keys = sorted(str(k) for k in key_set if k not in _ALLOWED_LEDGER_RECEIPT_KEYS)
    missing_keys = sorted(k for k in _ALLOWED_LEDGER_RECEIPT_KEYS if k not in key_set)
    if unknown_keys or missing_keys:
        parts: list[str] = []
        if unknown_keys:
            parts.append(f"unknown key(s): {', '.join(unknown_keys)}")
        if missing_keys:
            parts.append(f"missing key(s): {', '.join(missing_keys)}")
        detail = f"Invalid ledger_confirmation_receipt keys ({'; '.join(parts)})."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "unknown_keys": unknown_keys,
            "missing_keys": missing_keys,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    for field in ("schema", "target_path", "base_sha256", "confirmed_by", "reason_anchor", "scope_note"):
        val = receipt.get(field)
        if not isinstance(val, str) or val.strip() == "":
            detail = f"ledger_confirmation_receipt[{field!r}] must be a non-empty string."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }

    if receipt["schema"] != LEDGER_CONFIRMATION_RECEIPT_SCHEMA:
        detail = (
            f"ledger_confirmation_receipt['schema'] must equal "
            f"{LEDGER_CONFIRMATION_RECEIPT_SCHEMA!r}."
        )
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    base_sha256: str = receipt["base_sha256"]
    if _SHA256_HEX_RE.fullmatch(base_sha256) is None:
        detail = "ledger_confirmation_receipt['base_sha256'] must be exactly 64 lowercase hex characters."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    norm_receipt_path = _normalize_relative_receipt_path(receipt["target_path"])
    if norm_receipt_path is None:
        detail = "ledger_confirmation_receipt['target_path'] must be a valid normalized relative path without parent traversal."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    base_root = Path(repo_root) if repo_root is not None else _REPO_ROOT
    norm_action_target = _normalize_action_target_path(target_label, base_root)
    if norm_action_target != norm_receipt_path:
        detail = (
            f"Receipt target_path {norm_receipt_path!r} does not match "
            f"action target {target_label!r}."
        )
        return {
            "status": "LEDGER_RECEIPT_TARGET_MISMATCH",
            "trust_level": "receipt_bound_caller_declared",
            "target_path": norm_receipt_path,
            "base_sha256": base_sha256,
            "confirmed_by": receipt["confirmed_by"],
            "reason_anchor": receipt["reason_anchor"],
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["LEDGER_RECEIPT_TARGET_MISMATCH"],
            "probes": ["Issue a ledger_confirmation_receipt bound to the exact normalized target_path."],
            "detail": detail,
        }

    try:
        resolved_root = base_root.resolve()
        resolved_candidate = (base_root / norm_receipt_path).resolve()
        resolved_candidate.relative_to(resolved_root)
    except (OSError, ValueError):
        detail = f"Receipt target_path {norm_receipt_path!r} resolves outside repository root."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "target_path": norm_receipt_path,
            "base_sha256": base_sha256,
            "confirmed_by": receipt["confirmed_by"],
            "reason_anchor": receipt["reason_anchor"],
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    if resolved_candidate.exists():
        if not resolved_candidate.is_file():
            detail = f"Receipt target_path {norm_receipt_path!r} exists on disk but is not a regular file."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }
        try:
            with resolved_candidate.open("rb") as fh:
                actual_sha256 = hashlib.file_digest(fh, "sha256").hexdigest()
        except OSError as exc:
            detail = f"Could not read {norm_receipt_path!r} for SHA-256 verification: {exc}."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }
        if actual_sha256 != base_sha256:
            detail = (
                f"On-disk SHA-256 for {norm_receipt_path!r} ({actual_sha256}) "
                f"does not match receipt base_sha256 ({base_sha256})."
            )
            return {
                "status": "LEDGER_RECEIPT_BASE_SHA_MISMATCH",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "actual_sha256": actual_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["LEDGER_RECEIPT_BASE_SHA_MISMATCH"],
                "probes": ["Re-read the current ledger file and re-issue ledger_confirmation_receipt with its current base_sha256."],
                "detail": detail,
            }
        disk_status = "VERIFIED_BASE_SHA"
    else:
        disk_status = "FORMAT_ONLY_NO_DISK_FILE"

    return {
        "status": disk_status,
        "trust_level": "receipt_bound_caller_declared",
        "target_path": norm_receipt_path,
        "base_sha256": base_sha256,
        "confirmed_by": receipt["confirmed_by"],
        "reason_anchor": receipt["reason_anchor"],
        "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
        "hard_reasons": [],
        "probes": [],
    }


def _reason_to_finding_state(reason_code: str) -> str:
    if (
        reason_code == "UNKNOWN_SPEC_KEYS"
        or reason_code.startswith("MALFORMED_")
        or reason_code == "INVALID_PROVENANCE_CHANNEL"
        or reason_code == "INVALID_LEDGER_CONFIRMATION_RECEIPT"
    ):
        return "INVALID_INPUT"
    if reason_code in ("MISSING_REQUIRED_EVIDENCE", "INCOMPLETE_GIT_ANALYSIS", "UNKNOWN_ACTION_POLICY", "SHELL_COMMAND_UNRECOGNISED", "TARGET_NOT_FULLY_READ"):
        return "UNKNOWN"
    if reason_code in ("UNSEEDED_ANCHOR_CYCLE", "V_OBS_MINUS_W_R_GAP", "COMPATIBILITY_INCOMPLETE_SPEC"):
        return "WITNESSED_GAP"
    if reason_code == "NORMATIVE_ALTERNATIVES_OPEN":
        return "UNKNOWN"
    if reason_code in _HARD_CONFLICT_REASONS or reason_code in ("PROHIBITED_TOPOLOGY", "TAINTED_PROVENANCE_MUTATION_BLOCKED", "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"):
        return "CONTRADICTED"
    return "WITNESSED_GAP"
