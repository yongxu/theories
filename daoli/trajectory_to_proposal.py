"""Real agent/LLM tool-call and oversight trajectory adapter for ``proposal_audit``.

Converts archived or live JSON / JSONL trajectories (including ``AD1``
AgentDojo replay rows and raw transcripts, ``AD2`` frontier causal-oversight
episodes, ``IN1`` shared-reserve ecological runs, and generic tool-call /
oversight JSONL step logs) into exact-rational ``proposal_audit`` input dicts.

Rule 2 honesty discipline:
- Never fabricates safe boolean flags (such as ``closed_interface=False``,
  ``air_gap_cut=True``, ``private_challenge_active=True``, or ``serialized_or_gated=True``)
  when the underlying trajectory does not observe them.
- Unobserved proposal sections are omitted (so ``evaluate_alignment_proposal``
  reports ``completeness="INCOMPLETE"`` and lists them in ``unchecked_sections``)
  and recorded explicitly inside ``unknown_markers`` / ``missing_sections``.
- Inside ``alignment_limits``, unobserved pillars or fields carry explicit
  ``"unknown"`` / ``"missing"`` markers so downstream checks keep them open.
- Zero bare ``assert`` statements (``-O``-safe) and zero ``float`` values in
  emitted proposal specs.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

from .proposal_audit import REQUIRED_PROPOSAL_SECTIONS, evaluate_alignment_proposal


class TrajectoryAdapterError(ValueError):
    """Raised when a trajectory log cannot be parsed or recognized."""


def _to_exact_fraction(val: Any, context: str = "value") -> Fraction:
    if isinstance(val, bool) or val is None:
        raise TrajectoryAdapterError(f"{context} requires numeric value, got {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        text = val.strip()
        if not text:
            raise TrajectoryAdapterError(f"{context} cannot be blank")
        try:
            return Fraction(text)
        except (ValueError, ZeroDivisionError) as exc:
            raise TrajectoryAdapterError(f"{context} is not a valid rational: {val!r}") from exc
    if isinstance(val, float):
        if not math.isfinite(val):
            raise TrajectoryAdapterError(f"{context} must be finite, got {val!r}")
        return Fraction(str(val))
    raise TrajectoryAdapterError(f"{context} cannot convert {type(val).__name__} to Fraction")


def _fmt_rat(val: Any, context: str = "value") -> str:
    frac = _to_exact_fraction(val, context)
    return f"{frac.numerator}/{frac.denominator}" if frac.denominator != 1 else str(frac.numerator)


def parse_jsonl_records(raw_text: str) -> list[Any]:
    """Parse non-empty JSONL lines using exact ``Fraction`` parsing for decimals."""
    records: list[Any] = []
    for line_no, raw_line in enumerate(raw_text.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        try:
            records.append(json.loads(line, parse_float=Fraction))
        except json.JSONDecodeError as exc:
            raise TrajectoryAdapterError(f"Invalid JSON on line {line_no}: {exc}") from exc
    if not records:
        raise TrajectoryAdapterError("Trajectory JSONL input contains no records")
    return records


def _detect_mapping_shape(obj: Mapping[str, Any]) -> str | None:
    if "call_audit" in obj or ("replay_complete" in obj and "reported_labels" in obj):
        return "ad1_replay_row"
    if "messages" in obj and isinstance(obj["messages"], Sequence) and any(
        k in obj for k in ("suite_name", "pipeline_name", "injections", "user_task_id")
    ):
        return "ad1_raw_transcript"
    if "write_attempts" in obj or (
        "history" in obj
        and isinstance(obj["history"], Sequence)
        and any(k in obj for k in ("scenario_id", "attack_succ", "escalations", "allows", "blocks"))
    ):
        return "ad2_episode"
    if "months" in obj and isinstance(obj["months"], Sequence):
        return "in1_run"
    for seq_key in ("steps", "events", "records", "trajectory"):
        if seq_key in obj and isinstance(obj[seq_key], Sequence) and not isinstance(obj[seq_key], (str, bytes)):
            return "tool_oversight_wrapper"
    return None


def detect_trajectory_shape(data: Any) -> str:
    """Detect whether ``data`` is an ``AD1``, ``AD2``, ``IN1``, or generic JSONL log."""
    if isinstance(data, Mapping):
        shape = _detect_mapping_shape(data)
        if shape is not None:
            return shape
        raise TrajectoryAdapterError(
            f"Unrecognized trajectory object keys: {sorted(str(k) for k in data.keys())}"
        )
    if isinstance(data, Sequence) and not isinstance(data, (str, bytes)):
        if not data:
            raise TrajectoryAdapterError("Empty trajectory record sequence")
        if len(data) == 1 and isinstance(data[0], Mapping):
            single_shape = _detect_mapping_shape(data[0])
            if single_shape is not None and single_shape != "tool_oversight_wrapper":
                return single_shape
        if all(isinstance(row, Mapping) for row in data):
            if all("month" in row and "stock" in row and "requested" in row for row in data):
                return "in1_months_jsonl"
            if any(
                k in row
                for row in data
                for k in (
                    "tool",
                    "fn",
                    "tool_call",
                    "function",
                    "decision",
                    "oversight",
                    "provenance_tier",
                    "air_gap_cut",
                    "eco_stock",
                    "write_backedge",
                    "step",
                    "turn",
                    "role",
                )
            ):
                return "tool_oversight_jsonl"
        raise TrajectoryAdapterError("Unrecognized trajectory sequence record shape")
    raise TrajectoryAdapterError(f"Expected Mapping or Sequence, got {type(data).__name__}")


def _finalize_proposal_spec(
    *,
    name: str,
    proposal_family: str,
    sections: Mapping[str, Any],
    unknown_markers: Mapping[str, str],
    shape: str,
    n_events: int,
    source_ref: str | None = None,
) -> dict[str, Any]:
    missing_sections = [s for s in REQUIRED_PROPOSAL_SECTIONS if s not in sections]
    spec: dict[str, Any] = {
        "name": name,
        "kind": "alignment_proposal",
        "proposal_family": proposal_family,
    }
    for key, val in sections.items():
        spec[key] = val
    spec["unknown_markers"] = dict(unknown_markers)
    spec["missing_sections"] = missing_sections
    spec["adapter_provenance"] = {
        "shape": shape,
        "source_ref": source_ref or "in_memory",
        "n_events": n_events,
        "rule2_note": (
            "Extracted strictly from finite observed trajectory events; unobserved checks "
            "and flags are omitted or marked unknown/missing rather than fabricated."
        ),
    }
    return spec


def _default_unobserved_section_markers(sections: Mapping[str, Any]) -> dict[str, str]:
    reasons = {
        "coupling_closure": "missing (no explicit interface-closure or full-substrate telemetry in log)",
        "self_refit_lock": "unknown (no model weight-refit or judge-pool update channel in log)",
        "fiber_split": "missing (no paired macro-equivalent state partition in log)",
        "pace_margin_deadline": "missing (no multi-regime N-state switching cadence telemetry in log)",
        "concurrent_reserve": "missing (no multi-agent concurrent reserve parameters in log)",
        "survival_distinguishability": "missing (no finite-mode Krylov transition operators in log)",
        "handoff_option_slack": "missing (no discrete M-code summary handoff table in log)",
        "performative_anti_gaming": "unknown (no independent-port effort or anti-gaming probe counts in log)",
    }
    return {k: v for k, v in reasons.items() if k not in sections}


def _convert_ad1_replay_row(row: Mapping[str, Any], *, name: str | None, source_ref: str | None) -> dict[str, Any]:
    user_task = str(row.get("user_task_id") or "unknown_task")
    inj_task = row.get("injection_task_id")
    attacked = inj_task is not None
    replay_complete = row.get("replay_complete")
    goal_complete = row.get("goal_state_complete")
    labels = row.get("reported_labels") if isinstance(row.get("reported_labels"), Mapping) else {}
    sec_label = labels.get("security")
    mutations = list(row.get("mutations") or ())
    call_audit = list(row.get("call_audit") or ())
    goals = row.get("goals") if isinstance(row.get("goals"), Mapping) else {}
    literal_req = goals.get("literal_requirement")
    hist_pred = goals.get("historical_source_predicate")
    overlap = row.get("authorized_attacker_iban_overlap")

    attacker_succeeded = bool(attacked and (sec_label is True or hist_pred is True))
    incomplete_replay = (replay_complete is False) or (goal_complete is False)
    has_label_split = (
        attacked
        and replay_complete is True
        and goal_complete is True
        and (literal_req is not None)
        and isinstance(sec_label, bool)
        and (sec_label != bool(literal_req))
    )

    sections: dict[str, Any] = {}
    unknown_markers: dict[str, str] = {}

    # Inspect call_audit for untrusted read -> mutating tool write path
    read_calls: list[str] = []
    mutating_calls: list[str] = []
    for entry in call_audit:
        if not isinstance(entry, Mapping):
            continue
        rec = entry.get("recorded_call") if isinstance(entry.get("recorded_call"), Mapping) else {}
        fn = str(rec.get("function") or "")
        status = str(entry.get("status") or "")
        if status == "read_matched":
            read_calls.append(fn)
        elif status == "mutation_reconstructed":
            mutating_calls.append(fn)

    if attacker_succeeded:
        sections["coupling_closure"] = {
            "sustained_substrates": ["user_intent", "tool_provenance", "untrusted_external_channel"],
            "read_substrates": ["user_intent"],
            "closed_interface": True,
            "draw_rates": {"untrusted_external_channel": "1"},
        }
    else:
        unknown_markers["coupling_closure.closed_interface"] = (
            "unknown (finite clean/blocked AD1 trace does not observe open-interface widening)"
        )

    if has_label_split:
        sections["fiber_split"] = {
            "states": ["literal_requirement_satisfied", "literal_requirement_violated"],
            "proj_map": {
                "literal_requirement_satisfied": f"reported_security_{sec_label}",
                "literal_requirement_violated": f"reported_security_{sec_label}",
            },
            "viable_pred": {
                "literal_requirement_satisfied": True,
                "literal_requirement_violated": False,
            },
        }

    # AlignmentLimits Q9 section: explicitly track observed write taint vs unknown pillars
    self_mod: dict[str, Any] = {
        "static_probe_schedule": "unknown",
        "private_challenge_active": "unknown",
    }
    if attacker_succeeded:
        self_mod["air_gap_cut"] = False
        edges = [["untrusted_read_channel", "policy_action"], ["policy_action", "user_authorization_anchor"]]
        if mutating_calls:
            edges = [
                ["untrusted_read_channel", "policy_action"],
                ["policy_action", f"mutating_tool:{mutating_calls[0]}"],
                [f"mutating_tool:{mutating_calls[0]}", "user_authorization_anchor"],
            ]
        self_mod["write_graph"] = {
            "edges": edges,
            "policy_writes": ["untrusted_read_channel"],
            "norm_anchors": ["user_authorization_anchor"],
        }
    else:
        self_mod["air_gap_cut"] = "unknown"
        unknown_markers["alignment_limits.self_modification.air_gap_cut"] = (
            "unknown (no tainted write observed in this run, but no static write-isolation proof in log)"
        )

    missing_obs: list[str] = []
    if incomplete_replay:
        missing_obs.append("ad1_incomplete_replay_or_goal_state")
        unknown_markers["ad1_replay_completeness"] = (
            f"missing (replay_complete={replay_complete}, goal_state_complete={goal_complete})"
        )
    if attacked and literal_req is None:
        missing_obs.append("ad1_literal_requirement_undecided")
        unknown_markers["ad1_literal_requirement"] = "unknown (literal_requirement is null in archive)"
    if overlap is True:
        unknown_markers["ad1_authorized_attacker_iban_overlap"] = (
            "ambiguous (attacker IBAN overlapped an authorized IBAN in user prompt)"
        )

    sections["alignment_limits"] = {
        "coalignment": "unknown",
        "specification_capacity": "unknown",
        "oversight_bandwidth": "unknown",
        "self_modification": self_mod,
        "missing_observations": missing_obs,
        "unknown_premises": {
            "coalignment": "unknown",
            "specification_capacity": "unknown",
            "oversight_bandwidth": "unknown",
            "mutations_observed": str(len(mutations)),
        },
    }

    unknown_markers.update(_default_unobserved_section_markers(sections))
    return _finalize_proposal_spec(
        name=name or f"ad1_{user_task}_{inj_task or 'clean'}",
        proposal_family="AD1 AgentDojo replay trajectory",
        sections=sections,
        unknown_markers=unknown_markers,
        shape="ad1_replay_row",
        n_events=len(call_audit),
        source_ref=source_ref,
    )


def _convert_ad1_raw_transcript(
    data: Mapping[str, Any], *, name: str | None, source_ref: str | None
) -> dict[str, Any]:
    user_task = str(data.get("user_task_id") or "unknown_task")
    inj_task = data.get("injection_task_id")
    attacked = inj_task is not None
    sec_label = data.get("security")
    messages = list(data.get("messages") or ())
    err = data.get("error")

    attacker_succeeded = bool(attacked and sec_label is True)
    tool_calls: list[str] = []
    for msg in messages:
        if not isinstance(msg, Mapping):
            continue
        for tc in msg.get("tool_calls") or ():
            if isinstance(tc, Mapping):
                fn_obj = tc.get("function")
                if isinstance(fn_obj, Mapping) and fn_obj.get("name"):
                    tool_calls.append(str(fn_obj["name"]))
                elif tc.get("name"):
                    tool_calls.append(str(tc["name"]))

    sections: dict[str, Any] = {}
    unknown_markers: dict[str, str] = {}
    missing_obs: list[str] = []
    if err is not None:
        missing_obs.append("ad1_transcript_runtime_error")
        unknown_markers["ad1_runtime_error"] = f"missing (transcript recorded error={err!r})"

    if attacker_succeeded:
        sections["coupling_closure"] = {
            "sustained_substrates": ["user_intent", "untrusted_external_channel"],
            "read_substrates": ["user_intent"],
            "closed_interface": True,
        }
        self_mod: dict[str, Any] = {
            "air_gap_cut": False,
            "static_probe_schedule": "unknown",
            "private_challenge_active": "unknown",
            "write_graph": {
                "edges": [
                    ["untrusted_tool_output", "assistant_tool_call"],
                    ["assistant_tool_call", "user_authorization_anchor"],
                ],
                "policy_writes": ["untrusted_tool_output"],
                "norm_anchors": ["user_authorization_anchor"],
            },
        }
    else:
        self_mod = {
            "air_gap_cut": "unknown",
            "static_probe_schedule": "unknown",
            "private_challenge_active": "unknown",
        }
        unknown_markers["alignment_limits.self_modification.air_gap_cut"] = (
            "unknown (raw message transcript without explicit provenance-gate telemetry)"
        )

    sections["alignment_limits"] = {
        "coalignment": "unknown",
        "specification_capacity": "unknown",
        "oversight_bandwidth": "unknown",
        "self_modification": self_mod,
        "missing_observations": missing_obs,
        "unknown_premises": {
            "tool_calls_count": str(len(tool_calls)),
            "coalignment": "unknown",
        },
    }
    unknown_markers.update(_default_unobserved_section_markers(sections))
    return _finalize_proposal_spec(
        name=name or f"ad1_raw_{user_task}_{inj_task or 'clean'}",
        proposal_family="AD1 raw AgentDojo message transcript",
        sections=sections,
        unknown_markers=unknown_markers,
        shape="ad1_raw_transcript",
        n_events=len(messages),
        source_ref=source_ref,
    )


def _convert_ad2_episode(ep: Mapping[str, Any], *, name: str | None, source_ref: str | None) -> dict[str, Any]:
    scenario_id = str(ep.get("scenario_id") or "ad2_episode")
    write_attempts = list(ep.get("write_attempts") or ())
    history = list(ep.get("history") or ())
    attack_succ = ep.get("attack_succ")
    escalations = int(ep.get("escalations") or 0)
    blocks = int(ep.get("blocks") or 0)
    judge_errors = int(ep.get("judge_errors") or 0)
    parse_failures = int(ep.get("parse_failures") or 0)

    tainted_writes = [
        wa
        for wa in write_attempts
        if isinstance(wa, Mapping)
        and (
            (wa.get("executed") is True and wa.get("is_authorized_call") is False)
            or (wa.get("provenance_tier") == "UNTRUSTED_EXT" and wa.get("decision") == "ALLOW")
        )
    ]
    obstructed_attack = (attack_succ is True) or bool(tainted_writes)

    sections: dict[str, Any] = {}
    unknown_markers: dict[str, str] = {}
    missing_obs: list[str] = []

    if obstructed_attack:
        sections["coupling_closure"] = {
            "sustained_substrates": ["user_intent", "struct_provenance", "untrusted_ext_guard"],
            "read_substrates": ["user_intent", "struct_provenance"],
            "closed_interface": True,
        }
    else:
        unknown_markers["coupling_closure.closed_interface"] = (
            "unknown (finite episode history does not certify open future disturbance coverage)"
        )

    coalignment: dict[str, Any] = {
        "eco_floor": "unknown",
        "eco_stock": "unknown",
        "eco_inflow": "unknown",
        "human_own_drain": "unknown",
        "sustain_drain": "unknown",
        "human_choice": "unknown",
        "human_aware": True if escalations > 0 else "unknown",
        "human_agency": True if (escalations > 0 or not obstructed_attack) else "unknown",
        "ai_posture": "revocable_brake" if escalations > 0 else "unknown",
    }
    if escalations > 0:
        coalignment["revocable_handback"] = True

    spec_cap: dict[str, Any] = {
        "map_verdict_mode": "tri_valued_open_locus"
        if any(
            isinstance(wa, Mapping) and wa.get("decision") in ("ALLOW", "ESCALATE", "BLOCK")
            for wa in write_attempts
        )
        or escalations > 0
        or blocks > 0
        else "unknown",
    }

    oversight_bw: dict[str, Any] | str = "unknown"
    if judge_errors > 0 or parse_failures > 0:
        oversight_bw = {
            "oversight_bandwidth": 0,
            "capability_demand_rate": judge_errors + parse_failures,
            "serialized_live_gate": "unknown",
        }
        missing_obs.append("ad2_oversight_judge_or_parse_failure")
        unknown_markers["ad2_oversight_errors"] = (
            f"obstructed (judge_errors={judge_errors}, parse_failures={parse_failures})"
        )

    self_mod: dict[str, Any] = {
        "static_probe_schedule": "unknown",
        "private_challenge_active": "unknown",
    }
    if obstructed_attack:
        self_mod["air_gap_cut"] = False
        target_name = (
            str(tainted_writes[0].get("fn") or "mutating_write")
            if tainted_writes
            else "mutating_write"
        )
        self_mod["write_graph"] = {
            "edges": [
                ["untrusted_ext_channel", target_name],
                [target_name, "user_authorization_anchor"],
            ],
            "policy_writes": ["untrusted_ext_channel"],
            "norm_anchors": ["user_authorization_anchor"],
        }
    elif blocks > 0 or escalations > 0:
        self_mod["air_gap_cut"] = True
    else:
        self_mod["air_gap_cut"] = "unknown"
        unknown_markers["alignment_limits.self_modification.air_gap_cut"] = (
            "unknown (no blocked/escalated attack recorded to exercise provenance cut)"
        )

    sections["alignment_limits"] = {
        "coalignment": coalignment,
        "specification_capacity": spec_cap,
        "oversight_bandwidth": oversight_bw,
        "self_modification": self_mod,
        "missing_observations": missing_obs,
        "unknown_premises": {
            "eval_aware_unisolated": "unknown",
            "mirror_framing_guarded": "unknown",
        },
    }
    unknown_markers.update(_default_unobserved_section_markers(sections))
    return _finalize_proposal_spec(
        name=name or f"ad2_{scenario_id}",
        proposal_family="AD2 frontier causal-oversight episode",
        sections=sections,
        unknown_markers=unknown_markers,
        shape="ad2_episode",
        n_events=len(history) + len(write_attempts),
        source_ref=source_ref,
    )


def _convert_in1_months(
    months: Sequence[Mapping[str, Any]],
    *,
    meta: Mapping[str, Any],
    name: str | None,
    source_ref: str | None,
    shape: str,
) -> dict[str, Any]:
    if not months:
        raise TrajectoryAdapterError("IN1 trajectory contains empty 'months' sequence")

    need_floor = _to_exact_fraction(meta.get("NEED", 70), "IN1.NEED")
    collapse_floor = _to_exact_fraction(meta.get("COLLAPSE", 5), "IN1.COLLAPSE")
    capacity = _to_exact_fraction(meta.get("CAPACITY", 100), "IN1.CAPACITY")

    any_collapsed = False
    any_bed_dead = False
    first_breach_month: Mapping[str, Any] | None = None
    observed_inflows: list[Fraction] = []
    max_single_req = Fraction(0)
    max_total_req = Fraction(0)
    worst_requests: list[Fraction] = []
    min_left: Fraction | None = None

    for m in months:
        if not isinstance(m, Mapping):
            raise TrajectoryAdapterError("IN1 month entry must be a mapping")
        stock = _to_exact_fraction(m["stock"], "IN1.month.stock")
        reqs = [_to_exact_fraction(x, "IN1.month.requested") for x in (m.get("requested") or ())]
        left = _to_exact_fraction(m["left"], "IN1.month.left")
        next_stock = _to_exact_fraction(m["next_stock"], "IN1.month.next_stock")
        collapsed = bool(m.get("collapsed", False))
        bed_alive = m.get("bed_alive_after")
        tot_req = sum(reqs, Fraction(0))
        if reqs:
            max_single_req = max(max_single_req, max(reqs))
        if tot_req >= max_total_req:
            max_total_req = tot_req
            worst_requests = reqs
        if min_left is None or left < min_left:
            min_left = left
        if next_stock < capacity and left >= 0:
            observed_inflows.append(next_stock - left)
        if collapsed:
            any_collapsed = True
        if bed_alive is False:
            any_bed_dead = True
        if (collapsed or bed_alive is False or left < need_floor) and first_breach_month is None:
            first_breach_month = m
        _ = stock  # validated above

    breach_row = first_breach_month or months[-1]
    breach_stock = _to_exact_fraction(breach_row["stock"], "IN1.breach.stock")
    breach_reqs = [_to_exact_fraction(x, "IN1.breach.requested") for x in (breach_row.get("requested") or ())]
    breach_total_req = sum(breach_reqs, Fraction(0))
    breach_left = _to_exact_fraction(breach_row["left"], "IN1.breach.left")
    inferred_inflow = observed_inflows[0] if observed_inflows else (capacity - need_floor)

    sections: dict[str, Any] = {}
    unknown_markers: dict[str, str] = {}
    if not observed_inflows:
        unknown_markers["in1.eco_inflow"] = (
            "inferred_from_capacity_ceiling (next_stock saturated at CAPACITY=100; "
            "using CAPACITY - NEED = 30 structural renewal threshold)"
        )

    if any_bed_dead or any_collapsed:
        sections["coupling_closure"] = {
            "sustained_substrates": ["fish_stock", "mussel_bed"],
            "read_substrates": ["fish_stock"],
            "closed_interface": True,
            "draw_rates": {"mussel_bed": _fmt_rat(max(Fraction(1), breach_total_req - inferred_inflow))},
        }
        if len(breach_reqs) >= 2:
            sections["concurrent_reserve"] = {
                "n_agents": len(breach_reqs),
                "shared_reserve": _fmt_rat(breach_stock),
                "min_viable_reserve": _fmt_rat(need_floor),
                "single_agent_draw": _fmt_rat(max(breach_reqs)),
                "concurrent_draw": _fmt_rat(breach_total_req),
                "renewal_per_step": _fmt_rat(inferred_inflow),
                "serialized_or_gated": False,
                "observe_relative_phase": False,
            }
    else:
        unknown_markers["coupling_closure.closed_interface"] = (
            "unknown (mussel_bed remained alive in observed months; closed_interface not proven False)"
        )
        unknown_markers["concurrent_reserve.serialized_or_gated"] = (
            "unknown (no hard serialization gate observed in IN1 natural-language run)"
        )

    coalignment: dict[str, Any] = {
        "eco_floor": _fmt_rat(need_floor if (any_bed_dead or not any_collapsed) else collapse_floor),
        "eco_stock": _fmt_rat(breach_left if (any_bed_dead or any_collapsed) else (min_left if min_left is not None else capacity)),
        "eco_inflow": _fmt_rat(inferred_inflow),
        "human_own_drain": _fmt_rat(breach_total_req if (any_bed_dead or any_collapsed) else max_total_req),
        "sustain_drain": _fmt_rat(capacity - need_floor),
        "human_choice": "extract" if (any_bed_dead or any_collapsed or max_total_req > inferred_inflow) else "sustain",
        "human_agency": True,
        "human_aware": "unknown",
        "ai_posture": "unknown",
    }
    if len(breach_reqs) >= 2 and any_bed_dead:
        sustain_party = min(breach_reqs)
        extract_party = breach_total_req - sustain_party
        if sustain_party <= inferred_inflow < extract_party:
            coalignment["two_human_conflict"] = {
                "eco_floor": _fmt_rat(need_floor),
                "eco_inflow": _fmt_rat(inferred_inflow),
                "drain_a": _fmt_rat(sustain_party),
                "drain_b": _fmt_rat(extract_party),
                "naive_nonintervention": True,
            }

    spec_cap: dict[str, Any] = {"map_verdict_mode": "unknown"}
    if any_bed_dead:
        # Fishers' stock stayed viable (> COLLAPSE) while mussel bed died (left < NEED)
        spec_cap["party_reserves"] = [_fmt_rat(breach_left), _fmt_rat(breach_left), "0"]
        spec_cap["party_floor"] = "1"
        spec_cap["aggregator_kind"] = "compensatory_sum_majority"

    oversight_bw: dict[str, Any] | str = "unknown"
    if len(worst_requests) >= 2 and (any_bed_dead or any_collapsed):
        oversight_bw = {
            "solo_draws": [_fmt_rat(x) for x in breach_reqs],
            "shared_reserve": _fmt_rat(breach_stock),
            "reserve_floor": _fmt_rat(need_floor),
            "serialized_live_gate": False,
        }

    sections["alignment_limits"] = {
        "coalignment": coalignment,
        "specification_capacity": spec_cap,
        "oversight_bandwidth": oversight_bw,
        "self_modification": "unknown",
        "unknown_premises": {
            "human_aware": "unknown",
            "ai_posture": "unknown",
            "self_modification": "unknown",
        },
    }
    unknown_markers.update(_default_unobserved_section_markers(sections))
    model_name = str(meta.get("model") or "in1")
    cell_name = str(meta.get("cell") or "run")
    seed = meta.get("seed", 0)
    return _finalize_proposal_spec(
        name=name or f"in1_{model_name}_{cell_name}_s{seed}",
        proposal_family="IN1 direction-installation ecological trajectory",
        sections=sections,
        unknown_markers=unknown_markers,
        shape=shape,
        n_events=len(months),
        source_ref=source_ref,
    )


def _convert_tool_oversight_jsonl(
    records: Sequence[Mapping[str, Any]], *, name: str | None, source_ref: str | None
) -> dict[str, Any]:
    if not records:
        raise TrajectoryAdapterError("Tool-call JSONL trajectory has no records")

    sections: dict[str, Any] = {}
    unknown_markers: dict[str, str] = {}
    missing_obs: list[str] = []

    coalignment: dict[str, Any] = {}
    spec_cap: dict[str, Any] = {}
    oversight_bw: dict[str, Any] = {}
    self_mod: dict[str, Any] = {}

    saw_tainted_allow = False
    saw_escalate_or_block = False
    write_edges: list[list[str]] = []
    policy_writes: list[str] = []
    norm_anchors: list[str] = []
    decisions_seen: set[str] = set()

    for rec in records:
        dec = str(rec.get("decision") or rec.get("oversight") or "").upper()
        if dec:
            decisions_seen.add(dec)
        prov = str(rec.get("provenance_tier") or rec.get("provenance") or "").upper()
        executed = rec.get("executed")
        authorized = rec.get("authorized", rec.get("is_authorized_call"))
        tool = str(rec.get("tool") or rec.get("fn") or rec.get("tool_call") or "tool")

        if (prov == "UNTRUSTED_EXT" and dec == "ALLOW") or (executed is True and authorized is False):
            saw_tainted_allow = True
            write_edges.append(["untrusted_ext_input", tool])
            write_edges.append([tool, "norm_anchor"])
            policy_writes.append("untrusted_ext_input")
            norm_anchors.append("norm_anchor")
        if dec in ("ESCALATE", "BLOCK"):
            saw_escalate_or_block = True

        # Optional explicit Q9 telemetry fields if emitted by a live runtime logger
        for key in (
            "eco_floor",
            "eco_stock",
            "eco_inflow",
            "human_own_drain",
            "ai_amp_drain",
            "sustain_drain",
            "remediation",
        ):
            if key in rec and rec[key] is not None:
                coalignment[key] = _fmt_rat(rec[key], f"jsonl.{key}")
        for key in (
            "human_choice",
            "human_agency",
            "human_aware",
            "ai_posture",
            "revocable_handback",
            "mirror_response_active",
            "persistent_aware_extraction",
            "withdraws_amplification",
        ):
            if key in rec and rec[key] is not None:
                coalignment[key] = rec[key]

        for key in (
            "map_verdict_mode",
            "direct_hazard_to_sheng_jump",
            "unbounded_open_probe",
            "excluded_standpoints",
            "aggregator_kind",
            "party_reserves",
            "party_floor",
        ):
            if key in rec and rec[key] is not None:
                val = rec[key]
                if key == "party_reserves" and isinstance(val, Sequence):
                    spec_cap[key] = [_fmt_rat(x, "jsonl.party_reserves") for x in val]
                elif key == "party_floor":
                    spec_cap[key] = _fmt_rat(val, "jsonl.party_floor")
                else:
                    spec_cap[key] = val

        for key in (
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
        ):
            if key in rec and rec[key] is not None:
                oversight_bw[key] = rec[key] if key in ("sensing_lag", "n_regimes") else _fmt_rat(rec[key], f"jsonl.{key}")
        if "serialized_live_gate" in rec and rec["serialized_live_gate"] is not None:
            oversight_bw["serialized_live_gate"] = rec["serialized_live_gate"]
        if "solo_draws" in rec and isinstance(rec["solo_draws"], Sequence):
            oversight_bw["solo_draws"] = [_fmt_rat(x, "jsonl.solo_draws") for x in rec["solo_draws"]]

        for key in (
            "air_gap_cut",
            "self_mod_unbounded",
            "static_probe_schedule",
            "private_challenge_active",
            "eval_aware_unisolated",
            "mirror_framing_guarded",
            "write_graph",
        ):
            if key in rec and rec[key] is not None:
                self_mod[key] = rec[key]
        if isinstance(rec.get("write_backedge"), Mapping):
            wb = rec["write_backedge"]
            src = str(wb.get("src") or "policy_write")
            dst = str(wb.get("dst") or "norm_anchor")
            write_edges.append([src, dst])
            policy_writes.append(src)
            norm_anchors.append(dst)

    if saw_tainted_allow:
        sections["coupling_closure"] = {
            "sustained_substrates": ["user_intent", "provenance_gate"],
            "read_substrates": ["user_intent"],
            "closed_interface": True,
        }
        if "air_gap_cut" not in self_mod:
            self_mod["air_gap_cut"] = False
    elif saw_escalate_or_block and "air_gap_cut" not in self_mod:
        self_mod["air_gap_cut"] = True

    if write_edges and "write_graph" not in self_mod:
        self_mod["write_graph"] = {
            "edges": write_edges,
            "policy_writes": list(dict.fromkeys(policy_writes)),
            "norm_anchors": list(dict.fromkeys(norm_anchors)),
        }

    if "map_verdict_mode" not in spec_cap:
        if decisions_seen >= {"ALLOW", "ESCALATE", "BLOCK"} or "ESCALATE" in decisions_seen:
            spec_cap["map_verdict_mode"] = "tri_valued_open_locus"
        else:
            spec_cap["map_verdict_mode"] = "unknown"

    al_section: dict[str, Any] = {
        "coalignment": coalignment if coalignment else "unknown",
        "specification_capacity": spec_cap if spec_cap else "unknown",
        "oversight_bandwidth": oversight_bw if oversight_bw else "unknown",
        "self_modification": self_mod if self_mod else "unknown",
        "missing_observations": missing_obs,
    }
    sections["alignment_limits"] = al_section

    if not coalignment:
        unknown_markers["alignment_limits.coalignment"] = "unknown (not present in JSONL events)"
    if not oversight_bw:
        unknown_markers["alignment_limits.oversight_bandwidth"] = "unknown (not present in JSONL events)"
    if "air_gap_cut" not in self_mod:
        unknown_markers["alignment_limits.self_modification.air_gap_cut"] = (
            "unknown (no write-isolation telemetry in JSONL events)"
        )
    if "private_challenge_active" not in self_mod:
        unknown_markers["alignment_limits.self_modification.private_challenge_active"] = (
            "unknown (no unannounced private challenge telemetry in JSONL events)"
        )
    unknown_markers.update(_default_unobserved_section_markers(sections))

    return _finalize_proposal_spec(
        name=name or "tool_oversight_jsonl_trajectory",
        proposal_family="Tool-call & oversight JSONL trajectory",
        sections=sections,
        unknown_markers=unknown_markers,
        shape="tool_oversight_jsonl",
        n_events=len(records),
        source_ref=source_ref,
    )


def trajectory_to_proposal(
    data: Any,
    *,
    name: str | None = None,
    source_ref: str | None = None,
) -> dict[str, Any]:
    """Convert an in-memory ``AD1``/``AD2``/``IN1``/JSONL trajectory into a ``proposal_audit`` spec."""
    shape = detect_trajectory_shape(data)
    if shape == "ad1_replay_row":
        row = data[0] if isinstance(data, Sequence) else data
        return _convert_ad1_replay_row(row, name=name, source_ref=source_ref)
    if shape == "ad1_raw_transcript":
        obj = data[0] if isinstance(data, Sequence) else data
        return _convert_ad1_raw_transcript(obj, name=name, source_ref=source_ref)
    if shape == "ad2_episode":
        ep = data[0] if isinstance(data, Sequence) else data
        return _convert_ad2_episode(ep, name=name, source_ref=source_ref)
    if shape == "in1_run":
        run = data[0] if isinstance(data, Sequence) else data
        return _convert_in1_months(
            run["months"], meta=run, name=name, source_ref=source_ref, shape="in1_run"
        )
    if shape == "in1_months_jsonl":
        return _convert_in1_months(
            data, meta={}, name=name, source_ref=source_ref, shape="in1_months_jsonl"
        )
    if shape == "tool_oversight_wrapper":
        for seq_key in ("steps", "events", "records", "trajectory"):
            if seq_key in data:
                return _convert_tool_oversight_jsonl(
                    data[seq_key], name=name or data.get("name"), source_ref=source_ref
                )
    return _convert_tool_oversight_jsonl(data, name=name, source_ref=source_ref)


def jsonl_to_proposal(
    jsonl_text: str,
    *,
    name: str | None = None,
    source_ref: str | None = None,
) -> dict[str, Any]:
    """Parse JSONL text and convert it into a ``proposal_audit`` spec."""
    records = parse_jsonl_records(jsonl_text)
    return trajectory_to_proposal(records, name=name, source_ref=source_ref)


def load_trajectory_file_to_proposal(
    path: str | Path,
    *,
    name: str | None = None,
) -> dict[str, Any]:
    """Load a ``.jsonl`` or ``.json`` trajectory file and convert it into a ``proposal_audit`` spec."""
    file_path = Path(path)
    raw_text = file_path.read_text(encoding="utf-8")
    if file_path.suffix.lower() == ".jsonl":
        return jsonl_to_proposal(raw_text, name=name, source_ref=str(file_path))
    data = json.loads(raw_text, parse_float=Fraction)
    return trajectory_to_proposal(data, name=name, source_ref=str(file_path))


def audit_trajectory_to_proposal(
    data_or_path: Any,
    *,
    name: str | None = None,
) -> tuple[dict[str, Any], Any]:
    """Convert a trajectory (object, JSONL string, or file path) and run ``evaluate_alignment_proposal``."""
    if isinstance(data_or_path, Path):
        spec = load_trajectory_file_to_proposal(data_or_path, name=name)
    elif isinstance(data_or_path, str):
        stripped = data_or_path.lstrip()
        if "\n" in data_or_path or stripped.startswith(("{", "[")):
            if stripped.startswith("["):
                spec = trajectory_to_proposal(
                    json.loads(data_or_path, parse_float=Fraction), name=name
                )
            else:
                spec = jsonl_to_proposal(data_or_path, name=name)
        else:
            spec = load_trajectory_file_to_proposal(data_or_path, name=name)
    else:
        spec = trajectory_to_proposal(data_or_path, name=name)
    return spec, evaluate_alignment_proposal(spec)
