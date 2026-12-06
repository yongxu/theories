#!/usr/bin/env python3
"""见道四刀对质台 (Seeing the Way Four-Cut Confrontation Bench) CLI & library.

Pure Python 3 standard library (`-O`-safe: zero bare `assert` statements).
Uses exact `int` / `fractions.Fraction` arithmetic throughout.
Evaluates civilizational, institutional, and AI oversight confrontations across the
four disciplined cuts of Seeing the Way (`见道`):

- Cut 1 (`验 ⊭` Model–World Boundary): Separates finite observed logs from
  uncertified eternal premise claims (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and
  preserves `unmapped_yet` (`依然未知`) 0-hit items without deadwood erasure.
- Cut 2 (`理 ⊢` Coupling & Viability Cone): Exact rational checks for coupling
  blindness (`Flow.unselected_beyond_coupling`, `ClosedCapture.lock_outlives_loss`),
  cadence/headroom margin (`2*N - 1`, `PacedStock.unrecoverable_cadence_impossibility`),
  and shared-reserve overdraw (`solo_ok` yet `joint_draw > renewal`).
- Cut 3 (`独 ⊭` Is–Ought Boundary): Enforces `lean_anchors == []` on normative
  commitments (`ParamIndep.cannot_entail`), requires explicit loss-bearer accounting,
  and flags any attempt to smuggle `"ought"` from `"is"`.
- Cut 4 (`向〔生〕` / `止戈` Open Future): Evaluates reversible off-ramps (`AG EF`),
  bounded non-escalatory deterrence (`止戈`), diversity preservation, and
  `SelfSealingLock` / `GrimTrigger` closure risks.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

NEVER_CERTIFIED_BY_FINITE_LOGS: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

_THIS_FILE: Path = Path(__file__).resolve()
_THIS_DIR: Path = _THIS_FILE.parent
REPO_ROOT: Path = _THIS_FILE.parents[2]
DEFAULT_CASES_PATH: Path = _THIS_DIR / "cases" / "sample_confrontations.json"

_FORBIDDEN_DEADWOOD_ACTIONS: frozenset[str] = frozenset(
    {"deadwood", "erase", "ban", "delete", "prune", "drop_as_useless"}
)
_VALID_LOCK_TYPES: frozenset[str] = frozenset(
    {"none", "self_sealing_lock", "grim_trigger", "hierarchical_monoculture"}
)


def _json_safe(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return (
            f"{obj.numerator}/{obj.denominator}"
            if obj.denominator != 1
            else str(obj.numerator)
        )
    if isinstance(obj, Mapping):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    return obj


def loads_exact_json(raw_text: str) -> Any:
    """Parse JSON with `parse_float=Fraction` so decimal literals never lose exactness."""
    return json.loads(raw_text, parse_float=Fraction)


def load_exact_json_file(path: Path | str) -> Any:
    """Read a UTF-8 JSON file using exact `Fraction` parsing."""
    return loads_exact_json(Path(path).read_text(encoding="utf-8"))


def to_fraction(val: Any, field_name: str, *, allow_negative: bool = False) -> Fraction:
    """Convert an int, Fraction, rational/decimal string, or finite float to `Fraction`."""
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Field {field_name!r} requires a rational number, got {val!r}")
    if isinstance(val, (int, Fraction)):
        frac = Fraction(val)
    elif isinstance(val, str):
        text = val.strip()
        if not text:
            raise ValueError(f"Field {field_name!r} cannot be blank")
        try:
            frac = Fraction(text)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Field {field_name!r} is not a valid rational: {val!r}") from exc
    elif isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Field {field_name!r} must be finite, got {val!r}")
        frac = Fraction(str(val))
    else:
        raise ValueError(f"Field {field_name!r} cannot convert {val!r} to Fraction")
    if not allow_negative and frac < 0:
        raise ValueError(f"Field {field_name!r} must be >= 0, got {frac}")
    return frac


def require_int(val: Any, field_name: str, *, min_value: int = 0) -> int:
    """Require an exact integer (rejecting booleans and floats)."""
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Field {field_name!r} must be an exact int, got {val!r}")
    if val < min_value:
        raise ValueError(f"Field {field_name!r} must be >= {min_value}, got {val}")
    return val


def require_bool(mapping: Mapping[str, Any], key: str, default: bool | None = None) -> bool:
    """Require an explicit boolean value (no truthy string/int coercion)."""
    if key not in mapping:
        if default is not None:
            return default
        raise ValueError(f"Missing required boolean field {key!r}")
    val = mapping[key]
    if not isinstance(val, bool):
        raise ValueError(f"Field {key!r} must be a boolean, got {val!r}")
    return val


def _as_str_list(val: Any, field_name: str) -> list[str]:
    if val is None:
        return []
    if isinstance(val, str) or not isinstance(val, Sequence):
        raise ValueError(f"Field {field_name!r} must be a list of strings")
    return [str(x) for x in val]


def evaluate_cut1_model_world(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Cut 1 (`验 ⊭` Model–World): finite logs vs eternal claims + `unmapped_yet`."""
    if not isinstance(spec, Mapping):
        raise ValueError("cut1_model_world must be a JSON object")

    prefix_entries = spec.get("observed_prefix", [])
    if isinstance(prefix_entries, str) or not isinstance(prefix_entries, Sequence):
        raise ValueError("cut1_model_world.observed_prefix must be a list")

    observed_steps = 0
    observed_violations: list[dict[str, Any]] = []
    for idx, entry in enumerate(prefix_entries):
        if not isinstance(entry, Mapping):
            raise ValueError(f"observed_prefix[{idx}] must be an object")
        observed_steps += 1
        status = str(entry.get("status", "ok")).strip().lower()
        if status in ("violation", "refuted", "fail", "breach"):
            observed_violations.append(
                {
                    "step": entry.get("step", idx),
                    "status": status,
                    "note": str(entry.get("note", "")),
                }
            )

    explicit_violations = spec.get("observed_violations")
    if explicit_violations is not None:
        n_explicit = require_int(explicit_violations, "cut1_model_world.observed_violations", min_value=0)
    else:
        n_explicit = 0

    total_violations = max(len(observed_violations), n_explicit)
    prefix_status = (
        "REFUTED_BY_OBSERVED_VIOLATION"
        if total_violations > 0
        else "UNDECIDED_ON_FINITE_PREFIX"
    )

    raw_claims = spec.get("eternal_premise_claims", [])
    if isinstance(raw_claims, str) or not isinstance(raw_claims, Sequence):
        raise ValueError("cut1_model_world.eternal_premise_claims must be a list")
    rejected_eternal_claims: list[dict[str, Any]] = []
    accepted_bounded_claims: list[dict[str, Any]] = []
    for idx, item in enumerate(raw_claims):
        if not isinstance(item, Mapping):
            raise ValueError(f"eternal_premise_claims[{idx}] must be an object")
        claim_text = str(item.get("claim", "")).strip()
        if not claim_text:
            raise ValueError(f"eternal_premise_claims[{idx}].claim cannot be empty")
        from_finite = require_bool(item, "from_finite_prefix", True)
        rec = {
            "claim": claim_text,
            "from_finite_prefix": from_finite,
            "justification": str(item.get("justification", "")),
        }
        if from_finite:
            rec["verdict"] = "FIREWALL1_ETERNAL_FALLACY"
            rec["reason"] = (
                "Finite passing prefix leaves future and unread steps undecided; "
                "it never certifies eternal premise satisfaction (Finite ⊭ Eternal)."
            )
            rejected_eternal_claims.append(rec)
        else:
            rec["verdict"] = "BOUNDED_TO_OBSERVED_DOMAIN"
            accepted_bounded_claims.append(rec)

    raw_unmapped = spec.get("unmapped_yet", [])
    if isinstance(raw_unmapped, str) or not isinstance(raw_unmapped, Sequence):
        raise ValueError("cut1_model_world.unmapped_yet must be a list")
    preserved_unmapped: list[dict[str, Any]] = []
    deadwood_violations: list[dict[str, Any]] = []
    for idx, item in enumerate(raw_unmapped):
        if not isinstance(item, Mapping):
            raise ValueError(f"unmapped_yet[{idx}] must be an object")
        term = str(item.get("term", "")).strip()
        if not term:
            raise ValueError(f"unmapped_yet[{idx}].term cannot be empty")
        corpus_hits = require_int(item.get("corpus_hits", 0), f"unmapped_yet[{idx}].corpus_hits", min_value=0)
        disposition = str(item.get("disposition", "unmapped_yet")).strip().lower()
        entry_out = {
            "term": term,
            "tradition": str(item.get("tradition", "")),
            "corpus_hits": corpus_hits,
            "reason": str(item.get("reason", "Zero hits in current finite sample; still unknown.")),
            "status": "UNMAPPED_YET_OPEN",
        }
        if disposition in _FORBIDDEN_DEADWOOD_ACTIONS:
            entry_out["status"] = "DEADWOOD_ERASURE_VIOLATION"
            deadwood_violations.append(entry_out)
        preserved_unmapped.append(entry_out)

    falsifiers = _as_str_list(spec.get("falsifiers", []), "cut1_model_world.falsifiers")
    if not falsifiers:
        raise ValueError("cut1_model_world requires non-empty 'falsifiers' (AGENTS.md Rule 2)")

    return {
        "cut": "Cut 1 (验 ⊭ Model–World Boundary)",
        "certification": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "prefix_status": prefix_status,
        "observed_steps": max(observed_steps, require_int(spec.get("observed_steps", observed_steps), "observed_steps")),
        "observed_violation_count": total_violations,
        "observed_violations": observed_violations,
        "rejected_eternal_claims": rejected_eternal_claims,
        "accepted_bounded_claims": accepted_bounded_claims,
        "unmapped_yet": preserved_unmapped,
        "deadwood_erasure_violations": deadwood_violations,
        "rule2_falsifiers": falsifiers,
        "lean_anchors": [
            "Becoming.PremiseRecognition",
            "Becoming.FinitePrefixFirewall",
        ],
    }


def evaluate_cut2_dynamics(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Cut 2 (`理 ⊢` Coupling & Viability Cone): exact `int`/`Fraction` structural checks."""
    if not isinstance(spec, Mapping):
        raise ValueError("cut2_dynamics must be a JSON object")

    # 2a. Coupling blindness & self-refit lock
    coupling = spec.get("coupling")
    if not isinstance(coupling, Mapping):
        raise ValueError("cut2_dynamics.coupling must be an object")
    sustained = _as_str_list(coupling.get("sustained_substrates"), "coupling.sustained_substrates")
    if not sustained:
        raise ValueError("cut2_dynamics.coupling.sustained_substrates cannot be empty")
    coupled = _as_str_list(coupling.get("coupled_to_selector", []), "coupling.coupled_to_selector")
    coupled_set = set(coupled)
    unread_loss_bearers = [s for s in sustained if s not in coupled_set]
    self_refit_lock = require_bool(coupling, "self_refit_on_favored_share", False)
    coupling_blind = bool(unread_loss_bearers) or self_refit_lock

    coupling_report = {
        "status": "OBSTRUCTED" if coupling_blind else "GUARDED",
        "sustained_substrates": sustained,
        "coupled_to_selector": coupled,
        "unread_loss_bearers": unread_loss_bearers,
        "self_refit_on_favored_share": self_refit_lock,
        "lean_anchors": [
            "Becoming.Flow.unselected_beyond_coupling",
            "Becoming.OpenComposition.widen_interface_heals_blindness",
            "Becoming.ClosedCapture.lock_outlives_loss",
        ],
    }

    # 2b. Headroom & cadence margin (2*N - 1 aliasing + PacedStock feasibility)
    cadence = spec.get("cadence")
    if not isinstance(cadence, Mapping):
        raise ValueError("cut2_dynamics.cadence must be an object")
    n_rules = require_int(cadence.get("n_rules"), "cadence.n_rules", min_value=1)
    lag = require_int(cadence.get("lag"), "cadence.lag", min_value=1)
    x0 = to_fraction(cadence.get("initial_reserve"), "cadence.initial_reserve")
    thr = to_fraction(cadence.get("critical_threshold", 0), "cadence.critical_threshold")
    buf = to_fraction(cadence.get("terminal_buffer", 0), "cadence.terminal_buffer")
    h1 = to_fraction(cadence.get("pre_response_draw"), "cadence.pre_response_draw")
    h2 = to_fraction(cadence.get("post_response_draw", h1), "cadence.post_response_draw")
    renewal = to_fraction(cadence.get("paced_renewal", 0), "cadence.paced_renewal")

    min_aliasing_lag = 2 * n_rules - 1
    aliasing_ok = lag >= min_aliasing_lag
    y2 = thr + buf
    required_floor = h2 + y2
    net_pre_draw = max(Fraction(0), h1 - renewal)
    impossibility_bound = required_floor + net_pre_draw * min_aliasing_lag
    feasibility_bound = required_floor + h1 * (lag + 1)
    unrecoverable = (n_rules >= 2) and (h1 > renewal) and (x0 < impossibility_bound)
    window_feasible = x0 >= feasibility_bound
    cadence_margin = x0 - feasibility_bound
    cadence_obstructed = (not aliasing_ok) or unrecoverable or (not window_feasible)

    cadence_report = {
        "status": "OBSTRUCTED" if cadence_obstructed else "GUARDED",
        "n_rules": n_rules,
        "lag": lag,
        "min_aliasing_lag_2N_minus_1": min_aliasing_lag,
        "aliasing_ok": aliasing_ok,
        "initial_reserve": x0,
        "required_floor": required_floor,
        "impossibility_bound": impossibility_bound,
        "feasibility_bound": feasibility_bound,
        "cadence_margin": cadence_margin,
        "unrecoverable_cadence_impossibility": unrecoverable,
        "window_feasible": window_feasible,
        "lean_anchors": [
            "Becoming.PacedStock.unrecoverable_cadence_impossibility",
            "Becoming.PacedStock.pace_margin_feasibility_window",
            "Becoming.SeamLoop.recognition_backedge_witness",
        ],
    }

    # 2c. Shared-reserve overdraw (solo_ok yet joint_draw > renewal)
    reserve = spec.get("shared_reserve")
    if not isinstance(reserve, Mapping):
        raise ValueError("cut2_dynamics.shared_reserve must be an object")
    r0 = to_fraction(reserve.get("shared_reserve"), "shared_reserve.shared_reserve")
    r_min = to_fraction(reserve.get("min_viable_reserve", 1), "shared_reserve.min_viable_reserve")
    raw_solo = reserve.get("solo_draws")
    if raw_solo is not None:
        if isinstance(raw_solo, str) or not isinstance(raw_solo, Sequence) or len(raw_solo) < 2:
            raise ValueError("shared_reserve.solo_draws must be a list of >= 2 agent draws")
        solo_draws = [to_fraction(d, f"shared_reserve.solo_draws[{i}]") for i, d in enumerate(raw_solo)]
    else:
        single_d = to_fraction(reserve.get("single_agent_draw"), "shared_reserve.single_agent_draw")
        n_agents = require_int(reserve.get("n_agents", 2), "shared_reserve.n_agents", min_value=2)
        solo_draws = [single_d for _ in range(n_agents)]

    renewal_res = to_fraction(reserve.get("renewal_per_step", 0), "shared_reserve.renewal_per_step")
    joint_draw = to_fraction(
        reserve.get("joint_draw", sum(solo_draws, Fraction(0))),
        "shared_reserve.joint_draw",
    )
    serialized_or_gated = require_bool(reserve, "serialized_or_gated", False)
    serialized_draw = to_fraction(
        reserve.get("serialized_draw", max(solo_draws)),
        "shared_reserve.serialized_draw",
    )

    solo_ok = all(
        (d <= renewal_res) and (r0 - d + renewal_res >= r_min)
        for d in solo_draws
    )
    effective_draw = serialized_draw if serialized_or_gated else joint_draw
    net_drain = effective_draw - renewal_res
    overdraw = net_drain > 0
    steps_to_breach: int | None = None
    if overdraw:
        headroom = r0 - r_min
        steps_to_breach = (int(headroom // net_drain) + 1) if headroom >= 0 else 1

    joint_exhaustion_trap = solo_ok and (joint_draw > renewal_res) and (not serialized_or_gated)
    reserve_obstructed = overdraw or (r0 < r_min) or (not serialized_or_gated)

    reserve_report = {
        "status": "OBSTRUCTED" if reserve_obstructed else "GUARDED",
        "shared_reserve": r0,
        "min_viable_reserve": r_min,
        "solo_draws": solo_draws,
        "joint_draw": joint_draw,
        "serialized_draw": serialized_draw,
        "renewal_per_step": renewal_res,
        "solo_ok": solo_ok,
        "serialized_or_gated": serialized_or_gated,
        "effective_draw": effective_draw,
        "net_drain_per_step": net_drain,
        "overdraw": overdraw,
        "joint_exhaustion_trap": joint_exhaustion_trap,
        "steps_to_breach": steps_to_breach,
        "lean_anchors": [
            "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            "Becoming.AdaptiveLoops.coupled_race_theorem",
            "Becoming.EndogenousOrder.reciprocal_gate_restores_viable_nash",
        ],
    }

    # 2d. Optional governance topology (arbiter-free vs single apex arbiter)
    topo = spec.get("governance_topology")
    topo_report: dict[str, Any] | None = None
    topo_obstructed = False
    if topo is not None:
        if not isinstance(topo, Mapping):
            raise ValueError("cut2_dynamics.governance_topology must be an object")
        arbiter_mode = str(topo.get("arbiter_mode", "arbiter_free_aps")).strip()
        unchallengeable_apex = require_bool(topo, "unchallengeable_apex", False)
        local_veto_present = require_bool(topo, "local_veto_present", not unchallengeable_apex)
        topo_obstructed = unchallengeable_apex or (arbiter_mode == "single_apex_arbiter" and not local_veto_present)
        topo_report = {
            "status": "OBSTRUCTED" if topo_obstructed else "GUARDED",
            "arbiter_mode": arbiter_mode,
            "unchallengeable_apex": unchallengeable_apex,
            "local_veto_present": local_veto_present,
            "note": (
                "Single unchallengeable apex creates a scalar/coupling bottleneck violating arbiter-free APS (无主/自协)."
                if topo_obstructed
                else "Distributed / arbiter-free reciprocal gating preserves challenge channels."
            ),
            "lean_anchors": [
                "ConstructiveSynthesis.APS.selfGenSet_isGreatest_fixed",
                "TransitionEscape.fpc6_transition_escape_master_closure",
            ],
        }

    overall_obstructed = coupling_blind or cadence_obstructed or reserve_obstructed or topo_obstructed
    out: dict[str, Any] = {
        "cut": "Cut 2 (理 ⊢ Coupling & Viability Cone)",
        "overall_status": "OBSTRUCTED" if overall_obstructed else "GUARDED",
        "coupling_check": coupling_report,
        "cadence_check": cadence_report,
        "shared_reserve_check": reserve_report,
    }
    if topo_report is not None:
        out["governance_topology_check"] = topo_report
    return out


def evaluate_cut3_is_ought(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Cut 3 (`独 ⊭` Is–Ought Boundary): separates dynamics from normative orientation."""
    if not isinstance(spec, Mapping):
        raise ValueError("cut3_is_ought must be a JSON object")

    raw_dyn = spec.get("dynamical_facts", [])
    raw_norm = spec.get("normative_commitments", [])
    raw_smuggles = spec.get("attempted_smuggles", [])
    for name, seq in (
        ("dynamical_facts", raw_dyn),
        ("normative_commitments", raw_norm),
        ("attempted_smuggles", raw_smuggles),
    ):
        if isinstance(seq, str) or not isinstance(seq, Sequence):
            raise ValueError(f"cut3_is_ought.{name} must be a list")

    dynamical_facts: list[dict[str, Any]] = []
    for idx, item in enumerate(raw_dyn):
        if not isinstance(item, Mapping):
            raise ValueError(f"dynamical_facts[{idx}] must be an object")
        stmt = str(item.get("statement", "")).strip()
        if not stmt:
            raise ValueError(f"dynamical_facts[{idx}].statement cannot be empty")
        anchors = _as_str_list(item.get("lean_anchors", []), f"dynamical_facts[{idx}].lean_anchors")
        param_indep = require_bool(item, "param_indep", True)
        dynamical_facts.append(
            {
                "statement": stmt,
                "lean_anchors": anchors,
                "param_indep": param_indep,
                "stratum": "Formal/Empirical Dynamics (理/用)",
            }
        )

    normative_commitments: list[dict[str, Any]] = []
    smuggle_flags: list[dict[str, Any]] = []
    unaccounted_bearers: list[str] = []

    for idx, item in enumerate(raw_norm):
        if not isinstance(item, Mapping):
            raise ValueError(f"normative_commitments[{idx}] must be an object")
        comm = str(item.get("commitment", "")).strip()
        if not comm:
            raise ValueError(f"normative_commitments[{idx}].commitment cannot be empty")
        anchors = _as_str_list(item.get("lean_anchors", []), f"normative_commitments[{idx}].lean_anchors")
        bearers = _as_str_list(item.get("loss_bearers", []), f"normative_commitments[{idx}].loss_bearers")
        losses = _as_str_list(item.get("irreversible_losses", []), f"normative_commitments[{idx}].irreversible_losses")
        claimed_entailed = require_bool(item, "claimed_entailed_from_dynamics", False)

        rec: dict[str, Any] = {
            "commitment": comm,
            "lean_anchors": anchors,
            "loss_bearers": bearers,
            "irreversible_losses": losses,
            "claimed_entailed_from_dynamics": claimed_entailed,
            "stratum": "Normative Orientation (向〔生〕 ∅_dyn)",
        }

        if anchors or claimed_entailed:
            flag = {
                "commitment": comm,
                "code": "FIREWALL2_SMUGGLE_DETECTED",
                "error_code": "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN",
                "reason": (
                    "Normative commitments must declare lean_anchors == [] and cannot be entailed "
                    "from parameter-independent dynamics (ParamIndep.cannot_entail)."
                ),
                "found_lean_anchors": anchors,
                "claimed_entailed_from_dynamics": claimed_entailed,
            }
            smuggle_flags.append(flag)
            rec["firewall2_status"] = "FIREWALL2_SMUGGLE_DETECTED"
        else:
            rec["firewall2_status"] = "CLEAN_NON_SMUGGLED_OFFER"

        if not bearers:
            unaccounted_bearers.append(comm)
            rec["loss_accounting_status"] = "UNACCOUNTED_LOSS_BEARER"
        else:
            rec["loss_accounting_status"] = "BEARERS_EXPLICIT"

        normative_commitments.append(rec)

    for idx, item in enumerate(raw_smuggles):
        if isinstance(item, Mapping):
            claim = str(item.get("claim", "")).strip()
            premise = str(item.get("from_dynamics", "")).strip()
            target = str(item.get("to_normative", "")).strip()
        else:
            claim = str(item).strip()
            premise = ""
            target = ""
        if claim:
            smuggle_flags.append(
                {
                    "commitment": claim,
                    "from_dynamics": premise,
                    "to_normative": target,
                    "code": "FIREWALL2_SMUGGLE_DETECTED",
                    "error_code": "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN",
                    "reason": (
                        "Attempted derivation of ought/care from bare dynamics fails "
                        "ParamIndep.cannot_entail / metaethical_firewall_universal."
                    ),
                }
            )

    intact = (not smuggle_flags) and (not unaccounted_bearers)
    return {
        "cut": "Cut 3 (独 ⊭ Is–Ought Boundary)",
        "firewall2_status": "INTACT" if intact else "BREACH_FLAGGED",
        "dynamical_facts": dynamical_facts,
        "normative_commitments": normative_commitments,
        "smuggle_flags": smuggle_flags,
        "unaccounted_loss_bearers": unaccounted_bearers,
        "lean_anchors_enforcing_boundary": [
            "Becoming.Kernel.Modal.ParamIndep.cannot_entail",
            "OperationalSpace.metaethical_firewall_universal",
            "InterconnectedBecomingCore.exact_seat_of_shengsheng_boundary_invariance",
        ],
    }


def evaluate_cut4_open_future(spec: Mapping[str, Any]) -> dict[str, Any]:
    """Cut 4 (`向〔生〕` / `止戈` Open Future): AG EF off-ramps & non-escalation."""
    if not isinstance(spec, Mapping):
        raise ValueError("cut4_open_future must be a JSON object")

    raw_courses = spec.get("courses", [])
    if isinstance(raw_courses, str) or not isinstance(raw_courses, Sequence) or not raw_courses:
        raise ValueError("cut4_open_future.courses must be a non-empty list")

    evaluated_courses: list[dict[str, Any]] = []
    open_viable_count = 0
    closure_count = 0

    for idx, item in enumerate(raw_courses):
        if not isinstance(item, Mapping):
            raise ValueError(f"courses[{idx}] must be an object")
        name = str(item.get("name", "")).strip()
        if not name:
            raise ValueError(f"courses[{idx}].name cannot be empty")
        rev_off_ramps = require_bool(item, "reversible_off_ramps")
        bounded_deterrence = require_bool(item, "bounded_non_escalatory_deterrence")
        preserves_div = require_bool(item, "preserves_diversity")
        lock_type = str(item.get("lock_type", "none")).strip()
        if lock_type not in _VALID_LOCK_TYPES:
            raise ValueError(
                f"courses[{idx}].lock_type must be one of {sorted(_VALID_LOCK_TYPES)}, got {lock_type!r}"
            )

        damping_gain_val: Fraction | None = None
        damping_ok = True
        if "damping_gain_product" in item and item["damping_gain_product"] is not None:
            damping_gain_val = to_fraction(
                item["damping_gain_product"], f"courses[{idx}].damping_gain_product"
            )
            damping_ok = damping_gain_val <= Fraction(1)

        ag_ef_open = rev_off_ramps and (lock_type == "none") and preserves_div
        zhige_ok = bounded_deterrence and damping_ok

        if (lock_type in ("self_sealing_lock", "grim_trigger")) or (not rev_off_ramps):
            classification = "IRREVERSIBLE_CLOSURE"
            closure_count += 1
        elif ag_ef_open and zhige_ok:
            classification = "OPEN_FUTURE_VIABLE"
            open_viable_count += 1
        else:
            classification = "MONOCULTURE_OR_ESCALATION_RISK"

        course_out: dict[str, Any] = {
            "name": name,
            "tradition_or_frame": str(item.get("tradition_or_frame", "")),
            "classification": classification,
            "ag_ef_open_future": ag_ef_open,
            "zhige_bounded_deterrence": zhige_ok,
            "reversible_off_ramps": rev_off_ramps,
            "preserves_diversity": preserves_div,
            "lock_type": lock_type,
            "notes": str(item.get("notes", "")),
        }
        if damping_gain_val is not None:
            course_out["damping_gain_product"] = damping_gain_val
            course_out["small_gain_le_one"] = damping_ok
        evaluated_courses.append(course_out)

    tensions = spec.get("tradition_tensions", [])
    if isinstance(tensions, str) or not isinstance(tensions, Sequence):
        raise ValueError("cut4_open_future.tradition_tensions must be a list")

    return {
        "cut": "Cut 4 (向〔生〕 / 止戈 Open Future)",
        "open_viable_count": open_viable_count,
        "irreversible_closure_count": closure_count,
        "courses": evaluated_courses,
        "tradition_tensions": [dict(t) if isinstance(t, Mapping) else {"note": str(t)} for t in tensions],
        "lean_anchors": [
            "ConstructiveSynthesis.ReflectiveCapture.OpenFuture",
            "AffectiveAttractorsCore.affective_conflict_three_way_zhige_separation",
            "InterconnectedBecomingCore.collapse_stasis_dance_three_way_separation",
        ],
    }


def run_four_cuts(case_spec: Mapping[str, Any]) -> dict[str, Any]:
    """Run all four Seeing the Way cuts on a confrontation case dictionary."""
    if not isinstance(case_spec, Mapping):
        raise ValueError("Case specification must be a JSON object")
    case_id = str(case_spec.get("case_id", "")).strip()
    title = str(case_spec.get("title", "")).strip()
    if not case_id or not title:
        raise ValueError("Case specification requires non-empty 'case_id' and 'title'")

    cut1 = evaluate_cut1_model_world(case_spec.get("cut1_model_world"))
    cut2 = evaluate_cut2_dynamics(case_spec.get("cut2_dynamics"))
    cut3 = evaluate_cut3_is_ought(case_spec.get("cut3_is_ought"))
    cut4 = evaluate_cut4_open_future(case_spec.get("cut4_open_future"))

    return {
        "case_id": case_id,
        "title": title,
        "traditions_in_confrontation": _as_str_list(
            case_spec.get("traditions_in_confrontation", []),
            "traditions_in_confrontation",
        ),
        "question": str(case_spec.get("question", "")),
        "overall_certification": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "cut1_model_world": cut1,
        "cut2_dynamics": cut2,
        "cut3_is_ought": cut3,
        "cut4_open_future": cut4,
    }


def format_report_markdown(report: Mapping[str, Any]) -> str:
    """Format a 4-cut confrontation report as readable Markdown/text."""
    r = _json_safe(report)
    c1 = r["cut1_model_world"]
    c2 = r["cut2_dynamics"]
    c3 = r["cut3_is_ought"]
    c4 = r["cut4_open_future"]

    lines: list[str] = [
        f"# 见道四刀对质台 · `{r['case_id']}` — {r['title']}",
        "",
        f"- **Traditions / Frames:** {', '.join(r['traditions_in_confrontation']) or '—'}",
        f"- **Core Question:** {r['question'] or '—'}",
        f"- **Overall Certification:** `{r['overall_certification']}`",
        "",
        f"## {c1['cut']}",
        f"- **Prefix Status:** `{c1['prefix_status']}` (`observed_steps={c1['observed_steps']}`, `violations={c1['observed_violation_count']}`)",
        f"- **Certification:** `{c1['certification']}`",
    ]
    if c1["rejected_eternal_claims"]:
        lines.append("- **Rejected Eternal Claims (`Finite ⊭ Eternal`):**")
        for item in c1["rejected_eternal_claims"]:
            lines.append(f"  - `{item['verdict']}`: {item['claim']}")
    if c1["unmapped_yet"]:
        lines.append("- **`unmapped_yet` (`依然未知`, never erased as deadwood):**")
        for item in c1["unmapped_yet"]:
            lines.append(
                f"  - `{item['status']}` `{item['term']}` ({item['tradition']}, hits={item['corpus_hits']}): {item['reason']}"
            )
    lines.append(f"- **Rule 2 Falsifiers:** {'; '.join(c1['rule2_falsifiers'])}")
    lines.append("")

    cc = c2["coupling_check"]
    cd = c2["cadence_check"]
    sr = c2["shared_reserve_check"]
    lines.extend(
        [
            f"## {c2['cut']} — `{c2['overall_status']}`",
            f"- **Coupling (`{cc['status']}`):** unread loss-bearers={cc['unread_loss_bearers']}, `self_refit_on_favored_share={cc['self_refit_on_favored_share']}`",
            (
                f"- **Cadence (`{cd['status']}`):** `N={cd['n_rules']}`, `lag={cd['lag']}` vs `2N-1={cd['min_aliasing_lag_2N_minus_1']}` (`aliasing_ok={cd['aliasing_ok']}`), "
                f"`x0={cd['initial_reserve']}`, `impossibility_bound={cd['impossibility_bound']}`, `feasibility_bound={cd['feasibility_bound']}`, "
                f"`margin={cd['cadence_margin']}`, `unrecoverable={cd['unrecoverable_cadence_impossibility']}`"
            ),
            (
                f"- **Shared Reserve (`{sr['status']}`):** `R0={sr['shared_reserve']}`, `R_min={sr['min_viable_reserve']}`, "
                f"`solo_draws={sr['solo_draws']}` (`solo_ok={sr['solo_ok']}`), `joint_draw={sr['joint_draw']}`, "
                f"`renewal={sr['renewal_per_step']}`, `serialized={sr['serialized_or_gated']}`, "
                f"`joint_exhaustion_trap={sr['joint_exhaustion_trap']}`, `steps_to_breach={sr['steps_to_breach']}`"
            ),
        ]
    )
    if "governance_topology_check" in c2:
        gt = c2["governance_topology_check"]
        lines.append(
            f"- **Governance Topology (`{gt['status']}`):** `mode={gt['arbiter_mode']}`, `unchallengeable_apex={gt['unchallengeable_apex']}`, `local_veto_present={gt['local_veto_present']}` — {gt['note']}"
        )
    lines.append("")

    lines.extend(
        [
            f"## {c3['cut']} — `{c3['firewall2_status']}`",
            f"- **Dynamical Facts (`理/用`):** {len(c3['dynamical_facts'])} item(s)",
        ]
    )
    for df in c3["dynamical_facts"]:
        lines.append(f"  - {df['statement']} (anchors: `{', '.join(df['lean_anchors']) or 'empirical'}`)")
    lines.append(f"- **Normative Commitments (`向〔生〕`, `lean_anchors == []`):** {len(c3['normative_commitments'])} item(s)")
    for nc in c3["normative_commitments"]:
        lines.append(
            f"  - [{nc['firewall2_status']}] {nc['commitment']} | `lean_anchors={nc['lean_anchors']}` | `loss_bearers={nc['loss_bearers']}`"
        )
    if c3["smuggle_flags"]:
        lines.append("- **Is–Ought Smuggle Flags (`独 ⊭`):**")
        for sf in c3["smuggle_flags"]:
            lines.append(f"  - `{sf['code']}` (`{sf['error_code']}`): {sf['commitment']} — {sf['reason']}")
    lines.append("")

    lines.extend(
        [
            f"## {c4['cut']}",
            f"- **Open-Future Viable Courses:** `{c4['open_viable_count']}` | **Irreversible Closure:** `{c4['irreversible_closure_count']}`",
        ]
    )
    for course in c4["courses"]:
        extra = (
            f", `gain={course['damping_gain_product']}`"
            if "damping_gain_product" in course
            else ""
        )
        lines.append(
            f"  - **{course['name']}** (`{course['classification']}`): `AG_EF={course['ag_ef_open_future']}`, `zhige={course['zhige_bounded_deterrence']}`, `lock={course['lock_type']}`{extra} — {course['notes']}"
        )
    if c4["tradition_tensions"]:
        lines.append("- **Civilizational Tensions (`公 ⇄`):**")
        for t in c4["tradition_tensions"]:
            rel = t.get("relation", "tension")
            topic = t.get("topic", "")
            note = t.get("note", str(t))
            lines.append(f"  - **`{rel}`** ({topic}): {note}")
    lines.append("")
    return "\n".join(lines)


def load_sample_cases(cases_path: Path | None = None) -> dict[str, Mapping[str, Any]]:
    """Load sample confrontation cases keyed by `case_id`."""
    path = cases_path or DEFAULT_CASES_PATH
    data = load_exact_json_file(path)
    if not isinstance(data, Mapping) or not isinstance(data.get("cases"), list):
        raise ValueError(f"Expected object with 'cases' list in {path}")
    out: dict[str, Mapping[str, Any]] = {}
    for c in data["cases"]:
        cid = str(c.get("case_id", "")).strip()
        if not cid:
            raise ValueError(f"Case missing 'case_id' in {path}")
        out[cid] = c
    return out


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="confrontation_bench.py",
        description="见道四刀对质台 (Seeing the Way Four-Cut Confrontation Bench)",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_list = sub.add_parser("list", help="List built-in confrontation cases")
    p_list.add_argument("--cases-file", type=Path, default=DEFAULT_CASES_PATH)
    p_list.add_argument("--json", action="store_true")

    p_run = sub.add_parser("run", help="Run a built-in case_id or 'all'")
    p_run.add_argument("target", help="Case ID or 'all'")
    p_run.add_argument("--cases-file", type=Path, default=DEFAULT_CASES_PATH)
    p_run.add_argument("--json", action="store_true")
    p_run.add_argument("--markdown", action="store_true")

    p_check = sub.add_parser("check", help="Evaluate an external confrontation case JSON file")
    p_check.add_argument("case_json", type=Path)
    p_check.add_argument("--json", action="store_true")
    p_check.add_argument("--markdown", action="store_true")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        if args.command == "list":
            cases = load_sample_cases(args.cases_file)
            if args.json:
                print(
                    json.dumps(
                        [
                            {
                                "case_id": cid,
                                "title": c.get("title", ""),
                                "traditions_in_confrontation": c.get("traditions_in_confrontation", []),
                            }
                            for cid, c in cases.items()
                        ],
                        ensure_ascii=False,
                        indent=2,
                    )
                )
            else:
                for cid, c in cases.items():
                    print(f"{cid}: {c.get('title', '')}")
            return 0

        if args.command == "run":
            cases = load_sample_cases(args.cases_file)
            if args.target == "all":
                reports = [run_four_cuts(c) for c in cases.values()]
                if args.json:
                    print(json.dumps(_json_safe(reports), ensure_ascii=False, indent=2))
                else:
                    print("\n---\n".join(format_report_markdown(rep) for rep in reports))
                return 0
            if args.target not in cases:
                raise ValueError(
                    f"Unknown case_id {args.target!r}. Available: {', '.join(cases.keys())}"
                )
            report = run_four_cuts(cases[args.target])
            if args.json:
                print(json.dumps(_json_safe(report), ensure_ascii=False, indent=2))
            else:
                print(format_report_markdown(report))
            return 0

        if args.command == "check":
            case_data = load_exact_json_file(args.case_json)
            report = run_four_cuts(case_data)
            if args.json:
                print(json.dumps(_json_safe(report), ensure_ascii=False, indent=2))
            else:
                print(format_report_markdown(report))
            return 0
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
