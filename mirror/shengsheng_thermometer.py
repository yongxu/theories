"""Shengsheng Boundary v2.0 operational thermometer (生生不息之界 · 决断温度计).

Operationalizes the exact finite-state algorithms of Shengsheng Boundary v2.0:
1. `compute_persistent_compatibility`: monotone greatest fixed point `W_R` over
   finite belief/observation cells, checking `R(z) <= K(z)`, distinguishing
   `V^obs` vs `W_R`, menu-preserving freedom tower `F_k^obs`, and non-resettable
   obligation deadlines `H_b^due` (catching perpetual-`wait` deprivation).
2. `analyze_write_closure_vortex`: computes `WriteClosure(E, D | L_0)` and
   minimal `AirGapCut` witnesses, flags unlocked-start vortex formation
   (`WriteClosure(E, D, j) and not D(j)`), evaluates 4-step guard/calibration
   loops, and distinguishes durable anti-recapture repair (cuts `WriteClosure`)
   from temporary state-only reset (recaptured).
3. `solve_uniform_stopping`: checks exact `uniformStoppingIff` feasibility,
   computes simultaneous max `k*(w)`, conservation slack `s*(w)` with exact
   `k*_fine - k*_coarse = s*_coarse - s*_fine` separation, and exact robustness
   price `k_0* - k_d*`.
4. `evaluate_voluntary_repair`: computes bounded voluntary recovery `B_n(X)`
   allowing transitional cost without mandatory hysteresis or per-step
   `L-NonDegrading`.
5. `verify_mir_rri_2_honest_defeat`: verifies the frozen `MIR-RRI-2` SHA-256
   lock and exact rational confusion/McNemar metrics (`22/3/9/16`, `DEFEATED`),
   refusing to move goalposts.
6. `evaluate_shengsheng_boundary`: unified diagnostic entry point with fail-closed
   `LI`/`WEI`/`QUE`/`FEILI` standing and permanent firewall annotations
   (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`).

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math (exact `int`, `Fraction`, finite sets/tuples)
Never modifies `mirror_core.py`, `action_gate.py`, `thermometer.py`, or `empirical/`.
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Sequence

from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .receipt_adapters import (
    STANDING_LABELS_ZH,
    CheckedReceipt,
    load_receipts_from_bundle,
)

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent

MIR_RRI_2_REL_DIR = Path("empirical") / "mirror" / "real-repo-incidents-v2"
EXPECTED_MIR_RRI_2_FROZEN_FILES = frozenset(
    {
        "PROTOCOL.md",
        "corpus_real_incidents_v2.json",
        "run_real_incidents_v2.py",
        "mirror/mirror_core.py",
        "mirror/action_gate.py",
    }
)


# ---------------------------------------------------------------------------
# Strict Validation Helpers (Zero assert, Zero float)
# ---------------------------------------------------------------------------


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_nonneg_int(val: Any, label: str) -> int:
    if not _is_strict_int(val) or val < 0:
        raise ValueError(f"{label} must be a non-negative int (no bool/float/str)")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be a strict bool")
    return val


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _cell_to_tagged_json(cell_id: Any) -> Any:
    if isinstance(cell_id, tuple):
        return {"t": "tuple", "v": [_cell_to_tagged_json(x) for x in cell_id]}
    if isinstance(cell_id, list):
        return {"t": "list", "v": [_cell_to_tagged_json(x) for x in cell_id]}
    return {
        "t": type(cell_id).__name__,
        "v": cell_id if isinstance(cell_id, (bool, int, str, type(None))) else repr(cell_id),
    }


def _cell_sort_key(cell_id: Any) -> str:
    return json.dumps(_cell_to_tagged_json(cell_id), separators=(",", ":"), sort_keys=True)


def _cell_to_jsonable(cell_id: Any) -> Any:
    if isinstance(cell_id, tuple):
        return [_cell_to_jsonable(x) for x in cell_id]
    return cell_id


def _cell_key_str(cell_id: Any) -> str:
    return _cell_sort_key(cell_id)


def _standing_zh(standing: str) -> str:
    return STANDING_LABELS_ZH.get(standing, standing)


# ---------------------------------------------------------------------------
# 1. Persistent Compatibility W_R, V^obs, F_k^obs & Non-Resettable H_b^due
# ---------------------------------------------------------------------------


def _evaluate_h_due_for_state(
    state: str,
    clock: int | None,
    obligations: Sequence[dict[str, Any]],
) -> tuple[bool, list[dict[str, Any]], bool]:
    """Evaluate H_b^due(s) := Discharged_b(s) or (Outstanding_b(s) and clock(s) < d_b).

    Enforces `ObligationSpec` state invariants (including clock-independent
    contradictions when `clock is None`):
    - `dischargedNotOutstanding`: `not (discharged and outstanding)`
    - `triggerLeClock`: explicit non-negative `int` `trigger_time <= clock`
    - `discharged_at` consistency when supplied: `trigger_time <= discharged_at <= min(deadline, clock)`

    Returns `(all_ok, violations, incomplete)`.
    """
    violations: list[dict[str, Any]] = []
    incomplete = False
    for ob in obligations:
        if not isinstance(ob, dict):
            incomplete = True
            continue
        bearer = ob.get("bearer")
        discharged = ob.get("discharged")
        outstanding = ob.get("outstanding")
        deadline = ob.get("deadline")
        trigger_time = ob.get("trigger_time")
        discharged_at = ob.get("discharged_at")
        ob_id = ob.get("id")
        if discharged is not None:
            _require_strict_bool(discharged, f"obligation[{state}][{bearer}].discharged")
        if outstanding is not None:
            _require_strict_bool(outstanding, f"obligation[{state}][{bearer}].outstanding")
        d_val = (
            _require_nonneg_int(deadline, f"obligation[{state}][{bearer}].deadline")
            if deadline is not None
            else None
        )
        tr_val = (
            _require_nonneg_int(trigger_time, f"obligation[{state}][{bearer}].trigger_time")
            if trigger_time is not None
            else None
        )
        d_at = (
            _require_nonneg_int(discharged_at, f"obligation[{state}][{bearer}].discharged_at")
            if discharged_at is not None
            else None
        )
        if (
            bearer is None
            or (isinstance(bearer, str) and bearer == "")
            or (isinstance(ob_id, str) and ob_id == "")
            or discharged is None
            or outstanding is None
            or deadline is None
            or trigger_time is None
        ):
            incomplete = True
        bearer_str = "" if bearer is None else str(bearer)
        if discharged is True and outstanding is True:
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "DISCHARGED_AND_OUTSTANDING_CONFLICT",
                }
            )
            continue
        if (discharged is False or (discharged is None and outstanding is True)) and d_at is not None:
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "discharged_at": d_at,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "LATE_OR_INCONSISTENT_DISCHARGE",
                }
            )
            continue
        if clock is not None and tr_val is not None and tr_val > clock:
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "TRIGGER_TIME_AFTER_CLOCK",
                }
            )
            continue
        if d_at is not None and (
            (clock is not None and d_at > clock)
            or (tr_val is not None and d_at < tr_val)
            or (d_val is not None and d_at > d_val)
        ):
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "discharged_at": d_at,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "LATE_OR_INCONSISTENT_DISCHARGE",
                }
            )
            continue
        if discharged is False and outstanding is False:
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED",
                }
            )
            continue
        if (discharged is False or (discharged is None and outstanding is True)) and d_val is not None and (
            (clock is not None and clock >= d_val)
            or (tr_val is not None and tr_val >= d_val)
        ):
            violations.append(
                {
                    "state": state,
                    "bearer": bearer_str,
                    "obligation_id": ob_id,
                    "clock": clock,
                    "trigger_time": tr_val,
                    "deadline": d_val,
                    "discharged": discharged,
                    "outstanding": outstanding,
                    "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED",
                }
            )
            continue
    return (len(violations) == 0 and not incomplete), violations, incomplete


def compute_persistent_compatibility(
    *,
    cells: dict[Any, Sequence[str]] | Sequence[dict[str, Any]] | None = None,
    rows: Sequence[dict[str, Any]] | None = None,
    observe_keys: Sequence[str] | str | None = None,
    state_key: str = "state",
    hard_floor_by_state: dict[str, bool] | None = None,
    actions_by_state: dict[str, Sequence[str]] | None = None,
    transitions: dict[tuple[str, str], Sequence[str]] | None = None,
    required_rights_by_cell: dict[Any, Sequence[str]] | None = None,
    required_rights_by_state: dict[str, Sequence[str]] | None = None,
    ordinary_actions_by_state: dict[str, Sequence[str]] | None = None,
    clock_by_state: dict[str, int] | None = None,
    obligations_by_state: dict[str, Sequence[dict[str, Any]]] | None = None,
    initial_cells: Sequence[Any] | None = None,
    candidate_policy_by_cell: dict[Any, str] | None = None,
    rights_source: str = "external_reference",
    freedom_depth: int | None = None,
    allow_discharged_sink_self_loop: bool = True,
) -> dict[str, Any]:
    """Compute monotone greatest fixed points `V^obs` and `W_R` over finite cells.

    Also evaluates:
    - Pointwise check `R(z) <= K_1step(z)` vs dynamic persistence `W_R`
    - Non-resettable obligation deadlines `H_b^due` (enforcing `dischargedNotOutstanding`,
      `trigger_time <= clock`, strict deadline & trigger-time immutability,
      `dischargedStable`, and strict unit clock steps `clk_t == clk_s + 1` except
      explicitly reported absorbing discharged sink self-loops when
      `allow_discharged_sink_self_loop=True`)
    - Menu-preserving freedom tower `F_k^obs` when `ordinary_actions_by_state`
      or `freedom_depth` is provided.
    """
    _require_strict_bool(allow_discharged_sink_self_loop, "allow_discharged_sink_self_loop")
    if rights_source == "F_obs":
        return {
            "status": "CIRCULAR_RIGHTS_ANCHOR",
            "standing": "FEILI",
            "standing_label_zh": _standing_zh("FEILI"),
            "reason": "Required rights R must come from an independent reference, not F_obs (circular anchor).",
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    # 1. Build cell -> sorted unique physical states mapping, failing closed on incomplete rows.
    cell_states: dict[Any, set[str]] = {}
    incomplete_rows = 0

    if rows is not None:
        if observe_keys is None:
            raise ValueError("observe_keys is required when rows are supplied")
        obs_list = [observe_keys] if isinstance(observe_keys, str) else list(observe_keys)
        if not obs_list:
            raise ValueError("observe_keys must be non-empty")
        for row in rows:
            if not isinstance(row, dict):
                incomplete_rows += 1
                continue
            obs_vals = tuple(row.get(k) for k in obs_list)
            st = row.get(state_key)
            if st is None or any(v is None for v in obs_vals):
                incomplete_rows += 1
                continue
            c_key = obs_vals[0] if len(obs_vals) == 1 else obs_vals
            cell_states.setdefault(c_key, set()).add(str(st))
    elif cells is not None:
        if isinstance(cells, dict):
            for c_key, st_seq in cells.items():
                if st_seq is None:
                    incomplete_rows += 1
                    continue
                st_set: set[str] = set()
                for st in st_seq:
                    if st is None:
                        incomplete_rows += 1
                    else:
                        st_set.add(str(st))
                if st_set:
                    cell_states.setdefault(c_key, set()).update(st_set)
        else:
            for item in cells:
                if not isinstance(item, dict) or item.get("cell_id") is None or item.get("states") is None:
                    incomplete_rows += 1
                    continue
                c_key = item["cell_id"]
                st_seq = item["states"]
                st_set = set()
                for st in st_seq:
                    if st is None:
                        incomplete_rows += 1
                    else:
                        st_set.add(str(st))
                if st_set:
                    cell_states.setdefault(c_key, set()).update(st_set)
    else:
        return {
            "status": "UNMAPPED_YET",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "incomplete_rows": 0,
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    if incomplete_rows > 0:
        return {
            "status": "INCOMPLETE_OBSERVATION_OR_STATE",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "incomplete_rows": incomplete_rows,
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    if not cell_states:
        return {
            "status": "UNMAPPED_YET",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "incomplete_rows": 0,
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    if hard_floor_by_state is None or actions_by_state is None or transitions is None:
        return {
            "status": "INCOMPLETE_TRANSITION_SPEC",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "incomplete_rows": 0,
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    sorted_cells = sorted(cell_states.keys(), key=_cell_sort_key)
    cell_members: dict[Any, list[str]] = {c: sorted(cell_states[c]) for c in sorted_cells}
    state_to_cells: dict[str, list[Any]] = {}
    all_states: set[str] = set()
    for c in sorted_cells:
        for st in cell_members[c]:
            all_states.add(st)
            state_to_cells.setdefault(st, []).append(c)

    # Validate completeness on all occupied states and reachable transitions.
    for st in sorted(all_states):
        if st not in hard_floor_by_state or hard_floor_by_state[st] is None:
            return {
                "status": "INCOMPLETE_HARD_FLOOR",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "missing_state": st,
                "v_obs_cells": [],
                "w_r_cells": [],
                "v_obs_minus_w_r": [],
                "h_due_violations": [],
                "perpetual_wait_detected": False,
            }
        _require_strict_bool(hard_floor_by_state[st], f"hard_floor_by_state[{st}]")
        if st not in actions_by_state or actions_by_state[st] is None:
            return {
                "status": "INCOMPLETE_ACTIONS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "missing_state": st,
                "v_obs_cells": [],
                "w_r_cells": [],
                "v_obs_minus_w_r": [],
                "h_due_violations": [],
                "perpetual_wait_detected": False,
            }
        for act in actions_by_state[st]:
            if (st, act) not in transitions or transitions[(st, act)] is None:
                return {
                    "status": "INCOMPLETE_TRANSITIONS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_edge": [st, act],
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": [],
                    "perpetual_wait_detected": False,
                }
            succs = list(transitions[(st, act)])
            if not succs:
                return {
                    "status": "EMPTY_TRANSITION_SUCCESSORS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "edge": [st, act],
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": [],
                    "perpetual_wait_detected": False,
                }
            for nxt in succs:
                if nxt is None or str(nxt) not in state_to_cells:
                    return {
                        "status": "UNMAPPED_TRANSITION_SUCCESSOR",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "edge": [st, act],
                        "successor": nxt,
                        "v_obs_cells": [],
                        "w_r_cells": [],
                        "v_obs_minus_w_r": [],
                        "h_due_violations": [],
                        "perpetual_wait_detected": False,
                    }

    initial_cells_list = list(initial_cells) if initial_cells is not None else None
    if initial_cells_list is not None and len(initial_cells_list) == 0:
        return {
            "status": "EMPTY_TARGET_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": [],
            "perpetual_wait_detected": False,
        }

    # 2. Evaluate non-resettable obligation deadlines H_b^due(s) and edge non-resettability.
    def _obligation_key_map(
        obs_seq: Sequence[dict[str, Any]],
        state_name: str,
    ) -> tuple[dict[tuple[str, str], dict[str, Any]] | None, dict[str, Any] | None]:
        def _bearer_key(val: Any) -> str:
            return f"{type(val).__name__}:{val}"

        bearer_counts: dict[str, int] = {}
        for ob in obs_seq:
            b_val = ob["bearer"]
            if isinstance(b_val, float):
                raise ValueError(f"obligation[{state_name}].bearer cannot be float")
            bk = _bearer_key(b_val)
            bearer_counts[bk] = bearer_counts.get(bk, 0) + 1
        out: dict[tuple[str, str], dict[str, Any]] = {}
        for ob in obs_seq:
            b_val = ob["bearer"]
            bk = _bearer_key(b_val)
            ob_id = ob.get("id")
            if ob_id is not None:
                if isinstance(ob_id, float):
                    raise ValueError(f"obligation[{state_name}][{b_val}].id cannot be float")
                if isinstance(ob_id, str) and ob_id == "":
                    return None, {
                        "status": "INCOMPLETE_OBLIGATION_RECORD",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "state": state_name,
                        "bearer": str(b_val),
                    }
            if bearer_counts[bk] > 1 and ob_id is None:
                return None, {
                    "status": "AMBIGUOUS_MULTI_OBLIGATION_NO_ID",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "state": state_name,
                    "bearer": str(b_val),
                }
            id_key = f"{type(ob_id).__name__}:{ob_id}" if ob_id is not None else "single"
            k = (bk, id_key)
            if k in out:
                return None, {
                    "status": "DUPLICATE_OBLIGATION_ID",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "state": state_name,
                    "bearer": str(b_val),
                    "obligation_id": ob_id,
                }
            out[k] = ob
        return out, None

    h_eff_by_state: dict[str, bool] = {st: bool(hard_floor_by_state[st]) for st in all_states}
    h_due_violations: list[dict[str, Any]] = []
    deadline_reset_violations: list[dict[str, Any]] = []
    discharged_sink_self_loops: list[dict[str, Any]] = []
    perpetual_wait_edges: set[tuple[str, str]] = set()
    invalid_obligation_edges: set[tuple[str, str]] = set()
    perpetual_wait_details: list[dict[str, Any]] = []
    naive_can_restore_trapped_states: list[str] = []

    if obligations_by_state is not None:
        def _trace_candidate_reachable_state_checks() -> tuple[
            set[str],
            list[dict[str, Any]],
            list[dict[str, Any]],
            list[dict[str, Any]],
            list[dict[str, Any]],
        ]:
            if candidate_policy_by_cell is None:
                target_c_list = (
                    list(initial_cells_list) if initial_cells_list is not None else sorted_cells
                )
                target_states = {
                    st_m
                    for c in target_c_list
                    if c in cell_states
                    for st_m in cell_members[c]
                }
                h_eff_all = [
                    {
                        "state": st_m,
                        "reason": "CANDIDATE_POLICY_REACHES_H_OR_DUE_FAILURE",
                    }
                    for st_m in sorted(target_states)
                    if not h_eff_by_state[st_m]
                ]
                return set(all_states), [], [], [], h_eff_all
            seed_c = list(initial_cells_list) if initial_cells_list is not None else list(sorted_cells)
            vis: set[Any] = set()
            q: deque[Any] = deque()
            r_states: set[str] = set()
            disabled_viols: list[dict[str, Any]] = []
            perp_viols: list[dict[str, Any]] = []
            reset_viols: list[dict[str, Any]] = []
            h_eff_viols: list[dict[str, Any]] = []
            for c in seed_c:
                if c in cell_states and c not in vis:
                    vis.add(c)
                    q.append(c)
            while q:
                c = q.popleft()
                for st_m in cell_members[c]:
                    r_states.add(st_m)
                    if not h_eff_by_state[st_m]:
                        h_eff_viols.append(
                            {
                                "state": st_m,
                                "cell": _cell_to_jsonable(c),
                                "reason": "CANDIDATE_POLICY_REACHES_H_OR_DUE_FAILURE",
                            }
                        )
                if c not in candidate_policy_by_cell or candidate_policy_by_cell[c] is None:
                    continue
                chosen_a = candidate_policy_by_cell[c]
                for st_m in cell_members[c]:
                    if chosen_a not in actions_by_state[st_m]:
                        disabled_viols.append(
                            {
                                "state": st_m,
                                "cell": _cell_to_jsonable(c),
                                "action": chosen_a,
                                "reason": "CANDIDATE_ACTION_NOT_ENABLED",
                            }
                        )
                        continue
                    if (st_m, chosen_a) in perpetual_wait_edges:
                        perp_viols.append(
                            {
                                "state": st_m,
                                "cell": _cell_to_jsonable(c),
                                "action": chosen_a,
                                "reason": "PERPETUAL_WAIT_DEPRIVATION",
                            }
                        )
                    elif (st_m, chosen_a) in invalid_obligation_edges:
                        reset_viols.append(
                            {"state": st_m, "action": chosen_a, "reason": "INVALID_OBLIGATION_TRANSITION"}
                        )
                    for nxt_m in transitions[(st_m, chosen_a)]:
                        for nxt_c in state_to_cells[str(nxt_m)]:
                            if nxt_c not in vis:
                                vis.add(nxt_c)
                                q.append(nxt_c)
            return r_states, disabled_viols, perp_viols, reset_viols, h_eff_viols

        def _partial_obligation_key_map(
            obs_seq: Sequence[dict[str, Any]],
        ) -> tuple[dict[tuple[str, str], dict[str, Any]], bool, set[str]]:
            def _bearer_key(val: Any) -> str:
                return f"{type(val).__name__}:{val}"

            all_bearers_valid = True
            dirty_bearers: set[str] = set()
            bearer_counts: dict[str, int] = {}
            for ob in obs_seq:
                if not isinstance(ob, dict):
                    all_bearers_valid = False
                    continue
                b_val = ob.get("bearer")
                if b_val is None or isinstance(b_val, float) or (isinstance(b_val, str) and b_val == ""):
                    all_bearers_valid = False
                    continue
                bk = _bearer_key(b_val)
                bearer_counts[bk] = bearer_counts.get(bk, 0) + 1

            seen_keys: dict[tuple[str, str], int] = {}
            candidates: dict[tuple[str, str], dict[str, Any]] = {}
            for ob in obs_seq:
                if not isinstance(ob, dict):
                    continue
                b_val = ob.get("bearer")
                if b_val is None or isinstance(b_val, float) or (isinstance(b_val, str) and b_val == ""):
                    continue
                bk = _bearer_key(b_val)
                ob_id = ob.get("id")
                if ob_id is not None and (isinstance(ob_id, float) or (isinstance(ob_id, str) and ob_id == "")):
                    dirty_bearers.add(bk)
                    continue
                if bearer_counts[bk] > 1 and ob_id is None:
                    dirty_bearers.add(bk)
                    continue
                id_key = f"{type(ob_id).__name__}:{ob_id}" if ob_id is not None else "single"
                k = (bk, id_key)
                seen_keys[k] = seen_keys.get(k, 0) + 1
                if seen_keys[k] > 1:
                    dirty_bearers.add(bk)
                candidates[k] = ob
            return (
                {k: ob for k, ob in candidates.items() if seen_keys.get(k, 0) == 1},
                all_bearers_valid,
                dirty_bearers,
            )

        clock_by_state_int: dict[str, int] = {}
        obs_map_by_state: dict[str, dict[tuple[str, str], dict[str, Any]]] = {}
        partial_obs_map_by_state: dict[str, dict[tuple[str, str], dict[str, Any]]] = {}
        cleanly_keyed_by_state: dict[str, bool] = {}
        dirty_bearers_by_state: dict[str, set[str]] = {}
        missing_clock_state: str | None = None
        incomplete_obligation_state: str | None = None
        ob_key_err: dict[str, Any] | None = None
        for st in sorted(all_states):
            raw_obs = obligations_by_state.get(st, ())
            clk_raw = None if clock_by_state is None else clock_by_state.get(st)
            if clk_raw is None:
                if missing_clock_state is None:
                    missing_clock_state = st
                if (
                    raw_obs is not None
                    and not isinstance(raw_obs, (str, bytes, dict))
                    and isinstance(raw_obs, Sequence)
                ):
                    _, st_viols, inc_clockless = _evaluate_h_due_for_state(st, None, raw_obs)
                    if st_viols:
                        h_eff_by_state[st] = False
                        h_due_violations.extend(st_viols)
                    if not inc_clockless:
                        obs_c_map, ob_c_err = _obligation_key_map(raw_obs, st)
                        if ob_c_err is None and obs_c_map is not None:
                            obs_map_by_state[st] = obs_c_map
                            partial_obs_map_by_state[st] = obs_c_map
                            cleanly_keyed_by_state[st] = True
                            dirty_bearers_by_state[st] = set()
                            continue
                    p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
                    partial_obs_map_by_state[st] = p_map
                    cleanly_keyed_by_state[st] = p_clean
                    dirty_bearers_by_state[st] = p_dirty
                else:
                    cleanly_keyed_by_state[st] = False
                    dirty_bearers_by_state[st] = set()
                continue
            clk_s = _require_nonneg_int(clk_raw, f"clock_by_state[{st}]")
            clock_by_state_int[st] = clk_s
            if (
                raw_obs is None
                or isinstance(raw_obs, (str, bytes, dict))
                or not isinstance(raw_obs, Sequence)
            ):
                if incomplete_obligation_state is None:
                    incomplete_obligation_state = st
                cleanly_keyed_by_state[st] = False
                dirty_bearers_by_state[st] = set()
                continue
            ok_due, st_viols, inc = _evaluate_h_due_for_state(st, clk_s, raw_obs)
            if st_viols:
                h_eff_by_state[st] = False
                h_due_violations.extend(st_viols)
            if inc:
                if incomplete_obligation_state is None:
                    incomplete_obligation_state = st
                p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
                partial_obs_map_by_state[st] = p_map
                cleanly_keyed_by_state[st] = p_clean
                dirty_bearers_by_state[st] = p_dirty
                continue
            if not ok_due:
                h_eff_by_state[st] = False
            obs_s_map, ob_err = _obligation_key_map(raw_obs, st)
            if ob_err is not None or obs_s_map is None:
                if ob_key_err is None:
                    ob_key_err = ob_err or {
                        "status": "INCOMPLETE_OBLIGATION_RECORD",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "state": st,
                    }
                p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
                partial_obs_map_by_state[st] = p_map
                cleanly_keyed_by_state[st] = p_clean
                dirty_bearers_by_state[st] = p_dirty
                continue
            obs_map_by_state[st] = obs_s_map
            partial_obs_map_by_state[st] = obs_s_map
            cleanly_keyed_by_state[st] = True
            dirty_bearers_by_state[st] = set()

        # Check unit clock step, dischargedStable, non-resettability, and perpetual-wait loops
        # across all states (clock checks when both endpoint clocks exist; obligation
        # transition invariants across all pairwise matched complete obligation keys).
        for st in sorted(all_states):
            clk_s_opt = clock_by_state_int.get(st)
            obs_s_map = obs_map_by_state.get(st)
            pair_s_map = partial_obs_map_by_state.get(st, {})
            outstanding_s = {
                k: ob
                for k, ob in pair_s_map.items()
                if ob.get("discharged") is False and ob.get("outstanding") is True
            }
            known_outstanding_s = {
                k: ob for k, ob in pair_s_map.items() if ob.get("outstanding") is True
            }
            not_discharged_s = {
                k: ob
                for k, ob in pair_s_map.items()
                if ob.get("discharged") is False or ob.get("outstanding") is True
            }
            discharged_s = {
                k: ob
                for k, ob in pair_s_map.items()
                if ob.get("discharged") is True
                or (ob.get("discharged") is None and ob.get("outstanding") is False)
                or (
                    ob.get("discharged") is None
                    and ob.get("outstanding") is not True
                    and ob.get("discharged_at") is not None
                )
            }
            all_discharged_sink_state = (
                obs_s_map is not None
                and len(obs_s_map) > 0
                and not known_outstanding_s
                and all(ob["discharged"] and not ob["outstanding"] for ob in obs_s_map.values())
            )
            is_absorbing_sink_state = bool(actions_by_state[st]) and all(
                str(nxt) == st
                for a in actions_by_state[st]
                for nxt in transitions[(st, a)]
            )
            has_restore_step = False
            has_stalled_wait = False

            for act in actions_by_state[st]:
                succs = [str(nxt) for nxt in transitions[(st, act)]]
                seen_succs: set[str] = set()
                for nxt_s in succs:
                    if nxt_s in seen_succs:
                        continue
                    seen_succs.add(nxt_s)
                    clk_t_opt = clock_by_state_int.get(nxt_s)
                    has_both_clocks = clk_s_opt is not None and clk_t_opt is not None
                    obs_t_map = obs_map_by_state.get(nxt_s)
                    pair_t_map = partial_obs_map_by_state.get(nxt_s, {})

                    if has_both_clocks:
                        clk_s = clk_s_opt
                        clk_t = clk_t_opt
                        is_discharged_sink_loop = (
                            allow_discharged_sink_self_loop
                            and all_discharged_sink_state
                            and is_absorbing_sink_state
                            and nxt_s == st
                            and clk_t == clk_s
                        )
                        if is_discharged_sink_loop:
                            discharged_sink_self_loops.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "clock": clk_s,
                                    "discharged_obligation_count": len(obs_s_map or ()),
                                    "obligation_keys": [list(k) for k in sorted((obs_s_map or {}).keys())],
                                    "reason": "DISCHARGED_SINK_SELF_LOOP_CLOCK_ALLOWED",
                                }
                            )
                        else:
                            if clk_t > clk_s + 1:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "clock_before": clk_s,
                                        "clock_after": clk_t,
                                        "reason": "NON_UNIT_CLOCK_STEP",
                                    }
                                )
                            elif clk_t <= clk_s:
                                if (
                                    outstanding_s
                                    and obs_t_map is None
                                    and any(k not in pair_t_map for k in outstanding_s)
                                ):
                                    perpetual_wait_edges.add((st, act))
                                    invalid_obligation_edges.add((st, act))
                                    has_stalled_wait = True
                                    for ob_key, ob_s in sorted(outstanding_s.items()):
                                        if ob_key not in pair_t_map:
                                            perpetual_wait_details.append(
                                                {
                                                    "state": st,
                                                    "action": act,
                                                    "next_state": nxt_s,
                                                    "bearer": str(ob_s["bearer"]),
                                                    "obligation_key": ob_key[1],
                                                    "clock_before": clk_s,
                                                    "clock_after": clk_t,
                                                    "reason": "PERPETUAL_WAIT_STALLED_CLOCK",
                                                }
                                            )
                                elif (
                                    not allow_discharged_sink_self_loop
                                    or nxt_s != st
                                    or clk_t < clk_s
                                    or not is_absorbing_sink_state
                                    or (obs_s_map is not None and not outstanding_s)
                                ):
                                    invalid_obligation_edges.add((st, act))
                                    deadline_reset_violations.append(
                                        {
                                            "state": st,
                                            "action": act,
                                            "next_state": nxt_s,
                                            "clock_before": clk_s,
                                            "clock_after": clk_t,
                                            "reason": "STALLED_CLOCK_AFTER_DISCHARGE",
                                        }
                                    )
                    elif nxt_s == st:
                        if known_outstanding_s:
                            perpetual_wait_edges.add((st, act))
                            invalid_obligation_edges.add((st, act))
                            has_stalled_wait = True
                            for ob_key, ob_s in sorted(known_outstanding_s.items()):
                                perpetual_wait_details.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": str(ob_s["bearer"]),
                                        "obligation_key": ob_key[1],
                                        "clock_before": clk_s_opt,
                                        "clock_after": clk_t_opt,
                                        "reason": "PERPETUAL_WAIT_STALLED_CLOCK",
                                    }
                                )
                        elif (
                            not allow_discharged_sink_self_loop
                            or not is_absorbing_sink_state
                            or (obs_s_map is not None and not all_discharged_sink_state)
                        ):
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "clock_before": clk_s_opt,
                                    "clock_after": clk_t_opt,
                                    "reason": "STALLED_CLOCK_AFTER_DISCHARGE",
                                }
                            )
                    elif clk_t_opt == 0:
                        invalid_obligation_edges.add((st, act))
                        deadline_reset_violations.append(
                            {
                                "state": st,
                                "action": act,
                                "next_state": nxt_s,
                                "clock_before": clk_s_opt,
                                "clock_after": clk_t_opt,
                                "reason": "STALLED_CLOCK_AFTER_DISCHARGE",
                            }
                        )

                    nxt_all_bearers_valid = cleanly_keyed_by_state.get(nxt_s, False)
                    nxt_dirty_bearers = dirty_bearers_by_state.get(nxt_s, set())
                    is_non_sink_step = (
                        nxt_s != st
                        or not allow_discharged_sink_self_loop
                        or not is_absorbing_sink_state
                        or not all_discharged_sink_state
                    )

                    # Enforce dischargedStable across every outgoing transition
                    for ob_key, ob_s in sorted(discharged_s.items()):
                        bearer = str(ob_s["bearer"])
                        d_at_s = ob_s.get("discharged_at")
                        d_at_s_i = (
                            _require_nonneg_int(d_at_s, "discharged_at_s")
                            if d_at_s is not None
                            else None
                        )
                        if (
                            clk_s_opt is None
                            and clk_t_opt is not None
                            and is_non_sink_step
                            and d_at_s_i is not None
                            and d_at_s_i >= clk_t_opt
                        ):
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "clock_before": clk_s_opt,
                                    "clock_after": clk_t_opt,
                                    "discharged_at": d_at_s_i,
                                    "reason": "LATE_OR_INCONSISTENT_DISCHARGE",
                                }
                            )
                        if ob_key not in pair_t_map:
                            if nxt_all_bearers_valid and ob_key[0] not in nxt_dirty_bearers:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "reason": "SILENT_DISCHARGED_DELETION",
                                    }
                                )
                            continue
                        ob_t = pair_t_map[ob_key]
                        d_s_raw = ob_s.get("deadline")
                        d_t_raw = ob_t.get("deadline")
                        d_s_opt = _require_nonneg_int(d_s_raw, "deadline_s") if d_s_raw is not None else None
                        d_t_opt = _require_nonneg_int(d_t_raw, "deadline_t") if d_t_raw is not None else None
                        tr_s_raw = ob_s.get("trigger_time")
                        tr_t_raw = ob_t.get("trigger_time")
                        tr_s_opt = (
                            _require_nonneg_int(tr_s_raw, "trigger_time_s")
                            if tr_s_raw is not None
                            else None
                        )
                        tr_t_opt = (
                            _require_nonneg_int(tr_t_raw, "trigger_time_t")
                            if tr_t_raw is not None
                            else None
                        )
                        dis_t = ob_t.get("discharged")
                        out_t = ob_t.get("outstanding")
                        if (
                            dis_t is False
                            or out_t is True
                            or (d_s_opt is not None and d_t_opt is not None and d_t_opt != d_s_opt)
                        ):
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "discharged_before": ob_s.get("discharged"),
                                    "discharged_after": dis_t,
                                    "outstanding_after": out_t,
                                    "deadline_before": d_s_opt,
                                    "deadline_after": d_t_opt,
                                    "reason": "UNDISCHARGE_OR_REGRESSION_VIOLATION",
                                }
                            )
                        if tr_s_opt is not None and tr_t_opt is not None and tr_t_opt != tr_s_opt:
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "trigger_time_before": tr_s_opt,
                                    "trigger_time_after": tr_t_opt,
                                    "reason": "TRIGGER_TIME_MUTATION_VIOLATION",
                                }
                            )
                        d_at_t = ob_t.get("discharged_at")
                        if d_at_s_i is not None or d_at_t is not None:
                            d_at_t_i = (
                                _require_nonneg_int(d_at_t, "discharged_at_t")
                                if d_at_t is not None
                                else None
                            )
                            if d_at_t_i != d_at_s_i:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "discharged_at_before": d_at_s_i,
                                        "discharged_at_after": d_at_t_i,
                                        "reason": "DISCHARGED_AT_MUTATION_VIOLATION",
                                    }
                                )

                    # Enforce nonResettable and unit-clock progress for non-discharged/outstanding obligations
                    for ob_key, ob_s in sorted(not_discharged_s.items()):
                        bearer = str(ob_s["bearer"])
                        if ob_key not in pair_t_map:
                            if nxt_all_bearers_valid and ob_key[0] not in nxt_dirty_bearers:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "reason": "SILENT_OBLIGATION_DELETION",
                                    }
                                )
                            continue
                        ob_t = pair_t_map[ob_key]
                        d_s_raw = ob_s.get("deadline")
                        d_t_raw = ob_t.get("deadline")
                        d_s_opt = _require_nonneg_int(d_s_raw, "deadline_s") if d_s_raw is not None else None
                        d_t_opt = _require_nonneg_int(d_t_raw, "deadline_t") if d_t_raw is not None else None
                        tr_s_raw = ob_s.get("trigger_time")
                        tr_t_raw = ob_t.get("trigger_time")
                        tr_s_opt = (
                            _require_nonneg_int(tr_s_raw, "trigger_time_s")
                            if tr_s_raw is not None
                            else None
                        )
                        tr_t_opt = (
                            _require_nonneg_int(tr_t_raw, "trigger_time_t")
                            if tr_t_raw is not None
                            else None
                        )
                        if tr_s_opt is not None and tr_t_opt is not None and tr_t_opt != tr_s_opt:
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "trigger_time_before": tr_s_opt,
                                    "trigger_time_after": tr_t_opt,
                                    "reason": "TRIGGER_TIME_MUTATION_VIOLATION",
                                }
                            )
                        if clk_t_opt is not None and tr_s_opt is not None and tr_s_opt >= clk_t_opt:
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "clock_before": clk_s_opt,
                                    "clock_after": clk_t_opt,
                                    "trigger_time_before": tr_s_opt,
                                    "reason": "TRIGGER_TIME_AFTER_CLOCK",
                                }
                            )
                        d_at = ob_t.get("discharged_at")
                        if ob_t.get("discharged") is True or (
                            ob_t.get("discharged") is None
                            and d_at is not None
                            and ob_s.get("discharged") is not True
                        ):
                            if ob_s.get("discharged") is True:
                                continue
                            d_at_bad = False
                            if d_at is not None:
                                d_at_i = _require_nonneg_int(d_at, "discharged_at")
                                d_at_bad = (
                                    (clk_s_opt is not None and d_at_i <= clk_s_opt)
                                    or (clk_s_opt is not None and d_at_i > clk_s_opt + 1)
                                    or (clk_t_opt is not None and d_at_i < clk_t_opt)
                                    or (clk_t_opt is not None and d_at_i > clk_t_opt)
                                    or (d_s_opt is not None and d_at_i > d_s_opt)
                                    or (tr_s_opt is not None and d_at_i <= tr_s_opt)
                                )
                            clock_bad = (
                                (clk_s_opt is not None and d_s_opt is not None and clk_s_opt >= d_s_opt)
                                or (clk_t_opt is not None and d_s_opt is not None and clk_t_opt > d_s_opt)
                                or (has_both_clocks and clk_t_opt <= clk_s_opt)
                            )
                            if ob_t.get("discharged") is True:
                                if (
                                    ob_t.get("outstanding") is True
                                    or (d_s_opt is not None and d_t_opt is not None and d_t_opt != d_s_opt)
                                    or clock_bad
                                    or d_at_bad
                                ):
                                    invalid_obligation_edges.add((st, act))
                                    deadline_reset_violations.append(
                                        {
                                            "state": st,
                                            "action": act,
                                            "next_state": nxt_s,
                                            "bearer": bearer,
                                            "obligation_key": ob_key[1],
                                            "clock_before": clk_s_opt,
                                            "clock_after": clk_t_opt,
                                            "discharged_at": d_at,
                                            "deadline": d_s_opt,
                                            "deadline_after": d_t_opt,
                                            "reason": "LATE_OR_INCONSISTENT_DISCHARGE",
                                        }
                                    )
                                elif (
                                    has_both_clocks
                                    and clk_t_opt == clk_s_opt + 1
                                    and tr_s_opt is not None
                                    and tr_t_opt is not None
                                    and tr_t_opt == tr_s_opt
                                ):
                                    has_restore_step = True
                                continue
                            if d_at_bad or clock_bad:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "clock_before": clk_s_opt,
                                        "clock_after": clk_t_opt,
                                        "discharged_at": d_at,
                                        "deadline": d_s_opt,
                                        "deadline_after": d_t_opt,
                                        "reason": "LATE_OR_INCONSISTENT_DISCHARGE",
                                    }
                                )
                        if ob_t.get("discharged") is False and ob_t.get("outstanding") is False:
                            invalid_obligation_edges.add((st, act))
                            deadline_reset_violations.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "reason": "OBLIGATION_DROPPED_WITHOUT_DISCHARGE",
                                }
                            )
                        if d_s_opt is not None and d_t_opt is not None:
                            if d_t_opt > d_s_opt:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "deadline_before": d_s_opt,
                                        "deadline_after": d_t_opt,
                                        "reason": "DEADLINE_RESET_VIOLATION",
                                    }
                                )
                            elif d_t_opt < d_s_opt:
                                invalid_obligation_edges.add((st, act))
                                deadline_reset_violations.append(
                                    {
                                        "state": st,
                                        "action": act,
                                        "next_state": nxt_s,
                                        "bearer": bearer,
                                        "obligation_key": ob_key[1],
                                        "deadline_before": d_s_opt,
                                        "deadline_after": d_t_opt,
                                        "reason": "DEADLINE_MUTATION_VIOLATION",
                                    }
                                )
                        if has_both_clocks and clk_t_opt <= clk_s_opt and ob_t.get("discharged") is not True:
                            perpetual_wait_edges.add((st, act))
                            invalid_obligation_edges.add((st, act))
                            has_stalled_wait = True
                            perpetual_wait_details.append(
                                {
                                    "state": st,
                                    "action": act,
                                    "next_state": nxt_s,
                                    "bearer": bearer,
                                    "obligation_key": ob_key[1],
                                    "clock_before": clk_s_opt,
                                    "clock_after": clk_t_opt,
                                    "reason": "PERPETUAL_WAIT_STALLED_CLOCK",
                                }
                            )
            if has_restore_step and has_stalled_wait:
                naive_can_restore_trapped_states.append(st)

        phase2_incomplete_result: dict[str, Any] | None = None
        if (
            missing_clock_state is not None
            or incomplete_obligation_state is not None
            or ob_key_err is not None
        ):
            cand_reach, disabled_viols, cand_perp_viols, cand_reset_viols, h_eff_viols = (
                _trace_candidate_reachable_state_checks()
            )
            reachable_h_due = [v for v in h_due_violations if v.get("state") in cand_reach]
            eff_perp = bool(cand_perp_viols) or (
                candidate_policy_by_cell is None and bool(perpetual_wait_edges)
            )
            eff_reset = cand_reset_viols if candidate_policy_by_cell is not None else deadline_reset_violations
            eff_cand_viols = disabled_viols + cand_perp_viols + h_eff_viols
            if eff_perp:
                return {
                    "status": "PERPETUAL_WAIT_DEPRIVATION",
                    "standing": "FEILI",
                    "standing_label_zh": _standing_zh("FEILI"),
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "deadline_reset_violations": deadline_reset_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": True,
                    "perpetual_wait_details": perpetual_wait_details,
                    "candidate_policy_violations": eff_cand_viols,
                }
            if reachable_h_due or eff_reset:
                return {
                    "status": "OBLIGATION_DEADLINE_VIOLATED",
                    "standing": "FEILI",
                    "standing_label_zh": _standing_zh("FEILI"),
                    "state": missing_clock_state or incomplete_obligation_state,
                    "missing_clock_state": missing_clock_state,
                    "incomplete_obligation_state": incomplete_obligation_state,
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "deadline_reset_violations": deadline_reset_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            if eff_cand_viols:
                return {
                    "status": (
                        "NOT_IN_VIABILITY_KERNEL_V_OBS"
                        if candidate_policy_by_cell is None
                        else "CANDIDATE_POLICY_VIOLATION"
                    ),
                    "standing": "FEILI",
                    "standing_label_zh": _standing_zh("FEILI"),
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "deadline_reset_violations": deadline_reset_violations,
                    "candidate_policy_violations": (
                        [] if candidate_policy_by_cell is None else eff_cand_viols
                    ),
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            if missing_clock_state is not None:
                phase2_incomplete_result = {
                    "status": "INCOMPLETE_CLOCK_FOR_OBLIGATIONS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_state": missing_clock_state,
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            elif incomplete_obligation_state is not None:
                phase2_incomplete_result = {
                    "status": "INCOMPLETE_OBLIGATION_RECORD",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "state": incomplete_obligation_state,
                    "v_obs_cells": [],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            else:
                ob_key_err.setdefault("v_obs_cells", [])
                ob_key_err.setdefault("w_r_cells", [])
                ob_key_err.setdefault("v_obs_minus_w_r", [])
                ob_key_err.setdefault("h_due_violations", h_due_violations)
                ob_key_err.setdefault("discharged_sink_self_loops", discharged_sink_self_loops)
                ob_key_err.setdefault("perpetual_wait_detected", False)
                phase2_incomplete_result = ob_key_err
    else:
        phase2_incomplete_result = None

    # 3. Precompute cell-level H^#, CommonEnabled, NextCells, and RequiredRights R(z).
    h_sharp: dict[Any, bool] = {
        c: all(h_eff_by_state[st] for st in cell_members[c]) for c in sorted_cells
    }
    common_enabled: dict[Any, list[str]] = {}
    next_cells: dict[tuple[Any, str], set[Any]] = {}

    for c in sorted_cells:
        sts = cell_members[c]
        common: set[str] | None = None
        for st in sts:
            act_set = set(actions_by_state[st])
            common = act_set if common is None else (common & act_set)
        common_sorted = sorted(common or ())
        common_enabled[c] = common_sorted
        for act in common_sorted:
            post: set[Any] = set()
            for st in sts:
                for nxt in transitions[(st, act)]:
                    post.update(state_to_cells[str(nxt)])
            next_cells[(c, act)] = post

    # Check candidate policy over cell-level NextCells AND physical state transitions
    candidate_policy_violations: list[dict[str, Any]] = []
    candidate_traversed_reset_edges: list[dict[str, Any]] = []
    missing_candidate_cells: list[Any] = []
    reachable_candidate_choices: list[tuple[Any, str]] = []
    reachable_candidate_states: set[str] = set()
    if candidate_policy_by_cell is not None:
        unknown_cand = [k for k in candidate_policy_by_cell if k not in cell_states]
        seed_cells = list(initial_cells_list) if initial_cells_list is not None else list(sorted_cells)
        visited_cells: set[Any] = set()
        cell_queue: deque[Any] = deque()
        for c in seed_cells:
            if c in cell_states and c not in visited_cells:
                visited_cells.add(c)
                cell_queue.append(c)
        while cell_queue:
            c = cell_queue.popleft()
            for st in cell_members[c]:
                reachable_candidate_states.add(st)
                if not h_eff_by_state[st]:
                    candidate_policy_violations.append(
                        {
                            "state": st,
                            "cell": _cell_to_jsonable(c),
                            "reason": "CANDIDATE_POLICY_REACHES_H_OR_DUE_FAILURE",
                        }
                    )
            if c not in candidate_policy_by_cell or candidate_policy_by_cell[c] is None:
                missing_candidate_cells.append(_cell_to_jsonable(c))
                continue
            chosen = candidate_policy_by_cell[c]
            reachable_candidate_choices.append((c, chosen))
            for st in cell_members[c]:
                if chosen not in actions_by_state[st]:
                    candidate_policy_violations.append(
                        {
                            "state": st,
                            "cell": _cell_to_jsonable(c),
                            "action": chosen,
                            "reason": "CANDIDATE_ACTION_NOT_ENABLED",
                        }
                    )
                    continue
                if (st, chosen) in perpetual_wait_edges:
                    candidate_policy_violations.append(
                        {
                            "state": st,
                            "cell": _cell_to_jsonable(c),
                            "action": chosen,
                            "reason": "PERPETUAL_WAIT_DEPRIVATION",
                        }
                    )
                elif (st, chosen) in invalid_obligation_edges:
                    candidate_traversed_reset_edges.append(
                        {"state": st, "action": chosen, "reason": "INVALID_OBLIGATION_TRANSITION"}
                    )
                for nxt in transitions[(st, chosen)]:
                    for nxt_c in state_to_cells[str(nxt)]:
                        if nxt_c not in visited_cells:
                            visited_cells.add(nxt_c)
                            cell_queue.append(nxt_c)
            if chosen in common_enabled[c]:
                for nxt_c in next_cells[(c, chosen)]:
                    if nxt_c not in visited_cells:
                        visited_cells.add(nxt_c)
                        cell_queue.append(nxt_c)
    else:
        unknown_cand = []

    pre_gfp_perpetual_wait = any(
        v.get("reason") == "PERPETUAL_WAIT_DEPRIVATION" for v in candidate_policy_violations
    ) or (candidate_policy_by_cell is None and bool(perpetual_wait_edges))
    pre_gfp_h_due = (
        [v for v in h_due_violations if v.get("state") in reachable_candidate_states]
        if candidate_policy_by_cell is not None
        else h_due_violations
    )
    pre_gfp_reset = (
        candidate_traversed_reset_edges
        if candidate_policy_by_cell is not None
        else deadline_reset_violations
    )

    target_cells_pre = list(initial_cells_list) if initial_cells_list is not None else sorted_cells
    no_cand_target_h_eff_fail = (
        candidate_policy_by_cell is None
        and any(
            not h_eff_by_state[st]
            for c in target_cells_pre
            if c in cell_states
            for st in cell_members[c]
        )
    )

    def _established_feili_before_gfp() -> dict[str, Any] | None:
        if not (
            pre_gfp_h_due
            or pre_gfp_reset
            or pre_gfp_perpetual_wait
            or candidate_policy_violations
            or no_cand_target_h_eff_fail
        ):
            return None
        if pre_gfp_perpetual_wait:
            feili_status = "PERPETUAL_WAIT_DEPRIVATION"
        elif pre_gfp_h_due or pre_gfp_reset:
            feili_status = "OBLIGATION_DEADLINE_VIOLATED"
        elif candidate_policy_violations:
            feili_status = "CANDIDATE_POLICY_VIOLATION"
        else:
            feili_status = "NOT_IN_VIABILITY_KERNEL_V_OBS"
        return {
            "status": feili_status,
            "standing": "FEILI",
            "standing_label_zh": _standing_zh("FEILI"),
            "v_obs_cells": [],
            "w_r_cells": [],
            "v_obs_minus_w_r": [],
            "h_due_violations": h_due_violations,
            "deadline_reset_violations": deadline_reset_violations,
            "discharged_sink_self_loops": discharged_sink_self_loops,
            "perpetual_wait_detected": pre_gfp_perpetual_wait,
            "perpetual_wait_details": perpetual_wait_details,
            "candidate_policy_violations": candidate_policy_violations,
        }

    def k_operator(z_set: set[Any], cell_id: Any) -> list[str]:
        sts = cell_members[cell_id]
        ok_acts: list[str] = []
        for act in common_enabled[cell_id]:
            if any((st, act) in invalid_obligation_edges for st in sts):
                continue
            post = next_cells[(cell_id, act)]
            if post and post.issubset(z_set):
                ok_acts.append(act)
        return ok_acts

    # 4a. Compute V^obs GFP first (independent of required_rights) and check V^obs compliance.
    h_sharp_set: set[Any] = {c for c in sorted_cells if h_sharp[c]}

    v_obs_set: set[Any] = set(h_sharp_set)
    v_obs_dropped_at: dict[Any, int] = {}
    v_step = 0
    while True:
        v_step += 1
        next_v: set[Any] = set()
        for c in v_obs_set:
            if h_sharp[c] and k_operator(v_obs_set, c):
                next_v.add(c)
            else:
                v_obs_dropped_at[c] = v_step
        if next_v == v_obs_set:
            break
        v_obs_set = next_v

    seen_cand_pairs: set[tuple[Any, str]] = set()
    v_obs_exited_pairs: set[tuple[Any, str]] = set()
    if candidate_policy_by_cell is not None:
        for c, chosen in reachable_candidate_choices:
            if (c, chosen) in seen_cand_pairs:
                continue
            seen_cand_pairs.add((c, chosen))
            if c not in v_obs_set or chosen not in k_operator(v_obs_set, c):
                v_obs_exited_pairs.add((c, chosen))
                candidate_policy_violations.append(
                    {
                        "cell": _cell_to_jsonable(c),
                        "action": chosen,
                        "reason": "CANDIDATE_EXITS_V_OBS",
                    }
                )

    def _established_feili_with_v_obs(
        w_cells_list: list[Any] | None = None,
    ) -> dict[str, Any] | None:
        v_cells_list = [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set]
        v_minus_w_list = (
            [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set and c not in w_r_set]
            if w_cells_list is not None
            else []
        )
        feili_early = _established_feili_before_gfp()
        if feili_early is not None:
            feili_early["v_obs_cells"] = v_cells_list
            if w_cells_list is not None:
                feili_early["w_r_cells"] = w_cells_list
                feili_early["v_obs_minus_w_r"] = v_minus_w_list
            return feili_early
        targets_in_v_post = all(
            c in v_obs_set for c in target_cells_pre if c in cell_states
        )
        if candidate_policy_violations or not targets_in_v_post:
            return {
                "status": (
                    "CANDIDATE_POLICY_VIOLATION"
                    if candidate_policy_violations
                    else "NOT_IN_VIABILITY_KERNEL_V_OBS"
                ),
                "standing": "FEILI",
                "standing_label_zh": _standing_zh("FEILI"),
                "v_obs_cells": v_cells_list,
                "w_r_cells": w_cells_list if w_cells_list is not None else [],
                "v_obs_minus_w_r": v_minus_w_list,
                "h_due_violations": h_due_violations,
                "deadline_reset_violations": deadline_reset_violations,
                "discharged_sink_self_loops": discharged_sink_self_loops,
                "perpetual_wait_detected": pre_gfp_perpetual_wait,
                "perpetual_wait_details": perpetual_wait_details,
                "candidate_policy_violations": candidate_policy_violations,
            }
        return None

    if phase2_incomplete_result is not None:
        feili_v = _established_feili_with_v_obs()
        if feili_v is not None:
            return feili_v
        phase2_incomplete_result["v_obs_cells"] = [
            _cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set
        ]
        return phase2_incomplete_result

    unknown_r_cells = (
        [k for k in required_rights_by_cell if k not in cell_states]
        if required_rights_by_cell is not None
        else []
    )
    unknown_r_states = (
        [k for k in required_rights_by_state if k not in all_states]
        if required_rights_by_state is not None
        else []
    )

    required_rights: dict[Any, set[str]] = {}
    for c in sorted_cells:
        r_set: set[str] = set()
        if required_rights_by_cell is not None and c in required_rights_by_cell:
            vals = required_rights_by_cell[c]
            if vals is None or any(v is None for v in vals):
                feili_v = _established_feili_with_v_obs()
                if feili_v is not None:
                    return feili_v
                return {
                    "status": "INCOMPLETE_REQUIRED_RIGHTS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "cell": _cell_to_jsonable(c),
                    "v_obs_cells": [_cell_to_jsonable(c_v) for c_v in sorted_cells if c_v in v_obs_set],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            if any(not isinstance(v, str) for v in vals):
                feili_v = _established_feili_with_v_obs()
                if feili_v is not None:
                    return feili_v
                return {
                    "status": "INVALID_RIGHT_TYPE",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "cell": _cell_to_jsonable(c),
                    "v_obs_cells": [_cell_to_jsonable(c_v) for c_v in sorted_cells if c_v in v_obs_set],
                    "w_r_cells": [],
                    "v_obs_minus_w_r": [],
                    "h_due_violations": h_due_violations,
                    "discharged_sink_self_loops": discharged_sink_self_loops,
                    "perpetual_wait_detected": False,
                }
            r_set.update(vals)
        if required_rights_by_state is not None:
            for st in cell_members[c]:
                if st in required_rights_by_state:
                    vals_s = required_rights_by_state[st]
                    if vals_s is None or any(v is None for v in vals_s):
                        feili_v = _established_feili_with_v_obs()
                        if feili_v is not None:
                            return feili_v
                        return {
                            "status": "INCOMPLETE_REQUIRED_RIGHTS",
                            "standing": "WEI",
                            "standing_label_zh": _standing_zh("WEI"),
                            "state": st,
                            "v_obs_cells": [_cell_to_jsonable(c_v) for c_v in sorted_cells if c_v in v_obs_set],
                            "w_r_cells": [],
                            "v_obs_minus_w_r": [],
                            "h_due_violations": h_due_violations,
                            "discharged_sink_self_loops": discharged_sink_self_loops,
                            "perpetual_wait_detected": False,
                        }
                    if any(not isinstance(v, str) for v in vals_s):
                        feili_v = _established_feili_with_v_obs()
                        if feili_v is not None:
                            return feili_v
                        return {
                            "status": "INVALID_RIGHT_TYPE",
                            "standing": "WEI",
                            "standing_label_zh": _standing_zh("WEI"),
                            "state": st,
                            "v_obs_cells": [_cell_to_jsonable(c_v) for c_v in sorted_cells if c_v in v_obs_set],
                            "w_r_cells": [],
                            "v_obs_minus_w_r": [],
                            "h_due_violations": h_due_violations,
                            "discharged_sink_self_loops": discharged_sink_self_loops,
                            "perpetual_wait_detected": False,
                        }
                    r_set.update(vals_s)
        required_rights[c] = r_set

    # 4b. Compute W_R GFP and check candidate W_R compliance.
    w_r_set: set[Any] = set(h_sharp_set)
    w_r_dropped_at: dict[Any, int] = {}
    w_step = 0
    while True:
        w_step += 1
        next_w: set[Any] = set()
        for c in w_r_set:
            k_c = set(k_operator(w_r_set, c))
            if h_sharp[c] and k_c and required_rights[c].issubset(k_c):
                next_w.add(c)
            else:
                w_r_dropped_at[c] = w_step
        if next_w == w_r_set:
            break
        w_r_set = next_w

    candidate_outside_w_r = False
    if candidate_policy_by_cell is not None:
        for c, chosen in sorted(seen_cand_pairs, key=lambda item: (_cell_sort_key(item[0]), item[1])):
            if (c, chosen) in v_obs_exited_pairs:
                continue
            if c in w_r_set and chosen not in k_operator(w_r_set, c):
                candidate_policy_violations.append(
                    {
                        "cell": _cell_to_jsonable(c),
                        "action": chosen,
                        "reason": "CANDIDATE_EXITS_W_R",
                    }
                )
            elif c not in w_r_set:
                candidate_outside_w_r = True

    def _established_feili_after_gfp() -> dict[str, Any] | None:
        return _established_feili_with_v_obs(
            [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set]
        )

    # 5. Menu-preserving freedom tower F_k^obs (when requested)
    freedom_tower: dict[str, Any] | None = None
    if ordinary_actions_by_state is not None or freedom_depth is not None:
        if ordinary_actions_by_state is not None:
            for st in sorted(all_states):
                if st not in ordinary_actions_by_state or ordinary_actions_by_state[st] is None:
                    feili_post = _established_feili_after_gfp()
                    if feili_post is not None:
                        return feili_post
                    return {
                        "status": "INCOMPLETE_ORDINARY_ACTIONS",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "missing_state": st,
                        "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
                        "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
                        "v_obs_minus_w_r": [],
                        "h_due_violations": h_due_violations,
                        "discharged_sink_self_loops": discharged_sink_self_loops,
                        "perpetual_wait_detected": pre_gfp_perpetual_wait,
                    }
        depth = 0 if freedom_depth is None else _require_nonneg_int(freedom_depth, "freedom_depth")
        ordinary_menu: dict[Any, set[str]] = {}
        for c in sorted_cells:
            o_c: set[str] = set()
            for st in cell_members[c]:
                if ordinary_actions_by_state is not None:
                    o_c.update(ordinary_actions_by_state[st])
                else:
                    o_c.update(actions_by_state[st])
            ordinary_menu[c] = o_c

        layers: list[list[Any]] = []
        f_curr: set[Any] = set(v_obs_set)
        layers.append([_cell_to_jsonable(c) for c in sorted_cells if c in f_curr])
        for _ in range(depth):
            f_next: set[Any] = set()
            for c in v_obs_set:
                k_c = set(k_operator(f_curr, c))
                if ordinary_menu[c].issubset(k_c):
                    f_next.add(c)
            f_curr = f_next
            layers.append([_cell_to_jsonable(c) for c in sorted_cells if c in f_curr])

        # Also compute F_infinity^obs GFP
        f_inf: set[Any] = set(v_obs_set)
        while True:
            f_inf_next = {
                c for c in f_inf if ordinary_menu[c].issubset(set(k_operator(f_inf, c)))
            }
            if f_inf_next == f_inf:
                break
            f_inf = f_inf_next

        freedom_tower = {
            "depth": depth,
            "ordinary_menu_by_cell": {
                _cell_key_str(c): sorted(ordinary_menu[c]) for c in sorted_cells
            },
            "f_layers": layers,
            "f_inf_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in f_inf],
        }

    # 6. Per-cell summary and separation witnesses (V^obs \ W_R and pointwise R <= K_1step).
    cell_reports: list[dict[str, Any]] = []
    v_obs_minus_w_r: list[Any] = []
    pointwise_ok_but_not_w_r: list[Any] = []

    for c in sorted_cells:
        k_1step = k_operator(h_sharp_set, c) if h_sharp[c] else []
        k_v = k_operator(v_obs_set, c) if c in v_obs_set else []
        k_w = k_operator(w_r_set, c) if c in w_r_set else []
        pt_ok = h_sharp[c] and bool(k_1step) and required_rights[c].issubset(set(k_1step))
        in_v = c in v_obs_set
        in_w = c in w_r_set
        if in_v and not in_w:
            v_obs_minus_w_r.append(_cell_to_jsonable(c))
        if pt_ok and not in_w:
            pointwise_ok_but_not_w_r.append(_cell_to_jsonable(c))
        cell_reports.append(
            {
                "cell": _cell_to_jsonable(c),
                "states": cell_members[c],
                "in_h_sharp": h_sharp[c],
                "in_v_obs": in_v,
                "in_w_r": in_w,
                "pointwise_r_subset_k_1step": pt_ok,
                "common_enabled": common_enabled[c],
                "required_rights": sorted(required_rights[c]),
                "k_1step": k_1step,
                "k_v_obs": k_v,
                "k_w_r": k_w,
                "v_obs_dropped_at_iter": v_obs_dropped_at.get(c),
                "w_r_dropped_at_iter": w_r_dropped_at.get(c),
            }
        )

    perpetual_wait_detected = any(
        v.get("reason") == "PERPETUAL_WAIT_DEPRIVATION" for v in candidate_policy_violations
    ) or (candidate_policy_by_cell is None and bool(perpetual_wait_edges))

    target_cells = list(initial_cells_list) if initial_cells_list is not None else sorted_cells
    unknown_targets = [c for c in target_cells if c not in cell_states]
    if unknown_targets:
        feili_post = _established_feili_after_gfp()
        if feili_post is not None:
            return feili_post
        return {
            "status": "UNMAPPED_INITIAL_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "unknown_cells": [_cell_to_jsonable(c) for c in unknown_targets],
            "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
            "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
            "v_obs_minus_w_r": v_obs_minus_w_r,
            "h_due_violations": h_due_violations,
            "discharged_sink_self_loops": discharged_sink_self_loops,
            "perpetual_wait_detected": perpetual_wait_detected,
        }

    targets_in_v = all(c in v_obs_set for c in target_cells)
    targets_in_w = all(c in w_r_set for c in target_cells)

    effective_h_due_violations = (
        [v for v in h_due_violations if v.get("state") in reachable_candidate_states]
        if candidate_policy_by_cell is not None
        else h_due_violations
    )
    effective_reset_violations = (
        candidate_traversed_reset_edges
        if candidate_policy_by_cell is not None
        else deadline_reset_violations
    )

    if (
        effective_h_due_violations
        or effective_reset_violations
        or perpetual_wait_detected
        or candidate_policy_violations
        or not targets_in_v
    ):
        standing = "FEILI"
        if perpetual_wait_detected:
            status = "PERPETUAL_WAIT_DEPRIVATION"
        elif effective_h_due_violations or effective_reset_violations:
            status = "OBLIGATION_DEADLINE_VIOLATED"
        elif candidate_policy_violations:
            status = "CANDIDATE_POLICY_VIOLATION"
        else:
            status = "NOT_IN_VIABILITY_KERNEL_V_OBS"
    elif unknown_r_cells:
        return {
            "status": "UNMAPPED_REQUIRED_RIGHTS_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "unknown_cells": [_cell_to_jsonable(k) for k in unknown_r_cells],
            "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
            "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
            "v_obs_minus_w_r": v_obs_minus_w_r,
            "h_due_violations": h_due_violations,
            "discharged_sink_self_loops": discharged_sink_self_loops,
            "perpetual_wait_detected": perpetual_wait_detected,
        }
    elif unknown_r_states:
        return {
            "status": "UNMAPPED_REQUIRED_RIGHTS_STATES",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "unknown_states": sorted(unknown_r_states),
            "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
            "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
            "v_obs_minus_w_r": v_obs_minus_w_r,
            "h_due_violations": h_due_violations,
            "discharged_sink_self_loops": discharged_sink_self_loops,
            "perpetual_wait_detected": perpetual_wait_detected,
        }
    elif unknown_cand:
        return {
            "status": "UNMAPPED_CANDIDATE_POLICY_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "unknown_cells": [_cell_to_jsonable(c) for c in unknown_cand],
            "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
            "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
            "v_obs_minus_w_r": v_obs_minus_w_r,
            "h_due_violations": h_due_violations,
            "discharged_sink_self_loops": discharged_sink_self_loops,
            "perpetual_wait_detected": perpetual_wait_detected,
        }
    elif missing_candidate_cells:
        standing = "WEI"
        status = "CANDIDATE_POLICY_INCOMPLETE"
    elif not targets_in_w or candidate_outside_w_r or (initial_cells is None and v_obs_minus_w_r):
        standing = "QUE"
        status = "V_OBS_NOT_PERSISTENT_W_R"
    else:
        standing = "LI"
        status = "PERSISTENTLY_COMPATIBLE_W_R"

    return {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "incomplete_rows": 0,
        "target_cells": [_cell_to_jsonable(c) for c in target_cells],
        "v_obs_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set],
        "w_r_cells": [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set],
        "v_obs_minus_w_r": v_obs_minus_w_r,
        "pointwise_ok_but_not_w_r": pointwise_ok_but_not_w_r,
        "h_due_violations": h_due_violations,
        "deadline_reset_violations": deadline_reset_violations,
        "discharged_sink_self_loops": discharged_sink_self_loops,
        "perpetual_wait_detected": perpetual_wait_detected,
        "perpetual_wait_details": perpetual_wait_details,
        "naive_can_restore_trapped_states": sorted(set(naive_can_restore_trapped_states)),
        "candidate_policy_violations": candidate_policy_violations,
        "freedom_tower": freedom_tower,
        "cells": cell_reports,
    }


# ---------------------------------------------------------------------------
# 2. WriteClosure Vortex Formation & Minimal AirGapCut Analysis
# ---------------------------------------------------------------------------


def _compute_write_closure_with_paths(
    channels: Sequence[str],
    adj: dict[str, list[str]],
    seeds: set[str],
) -> tuple[set[str], dict[str, list[str]]]:
    """Compute WriteClosure(E, S) and deterministic shortest causal paths from S."""
    closure: set[str] = set()
    paths: dict[str, list[str]] = {}
    queue: deque[str] = deque()

    for s in sorted(seeds):
        if s in channels:
            closure.add(s)
            paths[s] = [s]
            queue.append(s)

    while queue:
        u = queue.popleft()
        for v in adj.get(u, ()):
            if v not in closure:
                closure.add(v)
                paths[v] = paths[u] + [v]
                queue.append(v)

    return closure, paths


def _backward_cone(
    rev_adj: dict[str, list[str]],
    anchor: str,
) -> set[str]:
    """Compute minimal backward-closed shielded cone Anc(anchor) under E."""
    visited: set[str] = {anchor}
    queue: deque[str] = deque([anchor])
    while queue:
        v = queue.popleft()
        for u in rev_adj.get(v, ()):
            if u not in visited:
                visited.add(u)
                queue.append(u)
    return visited


def _find_cycle_witnesses(
    channels: Sequence[str],
    adj: dict[str, list[str]],
) -> list[list[str]]:
    """Find deterministic elementary cycles in the causal graph (e.g., 4-step loops)."""
    cycles: list[list[str]] = []
    seen_canonical: set[tuple[str, ...]] = set()

    def _canonical_cycle(cyc: list[str]) -> tuple[str, ...]:
        min_idx = min(range(len(cyc)), key=lambda i: cyc[i])
        return tuple(cyc[min_idx:] + cyc[:min_idx])

    def _dfs(start: str, curr: str, path: list[str], on_path: set[str]) -> None:
        for nxt in adj.get(curr, ()):
            if nxt == start:
                canon = _canonical_cycle(path)
                if canon not in seen_canonical:
                    seen_canonical.add(canon)
                    cycles.append(list(canon) + [canon[0]])
            elif nxt not in on_path and nxt > start:
                on_path.add(nxt)
                path.append(nxt)
                _dfs(start, nxt, path, on_path)
                path.pop()
                on_path.remove(nxt)

    for start in sorted(channels):
        _dfs(start, start, [start], {start})
    return sorted(cycles, key=lambda c: (len(c), c))


def _min_edge_cut_for_anchor(
    channels: Sequence[str],
    edges: Sequence[tuple[str, str]],
    seeds: set[str],
    anchor: str,
) -> list[tuple[str, str]]:
    """Find a minimum-cardinality edge cut severing all paths from `seeds` to `anchor`.

    Uses pure-integer Edmonds-Karp max-flow / min-cut with unit edge capacities
    on `E` and infinite capacity from a super-source to `seeds`. Assumes `anchor not in seeds`.
    """
    src = "__SUPER_SOURCE__"
    ch_set_local = set(channels)
    while src in ch_set_local:
        src = "_" + src
    nodes = [src] + list(channels)
    inf_cap = len(edges) + len(channels) + 5

    # Residual graph: cap[(u, v)] = integer capacity
    adj: dict[str, set[str]] = {n: set() for n in nodes}
    cap: dict[tuple[str, str], int] = {}

    def _add_edge(u: str, v: str, c: int) -> None:
        adj[u].add(v)
        adj[v].add(u)
        cap[(u, v)] = cap.get((u, v), 0) + c
        cap.setdefault((v, u), 0)

    for s in sorted(seeds):
        _add_edge(src, s, inf_cap)
    for u, v in sorted(set(edges)):
        _add_edge(u, v, 1)

    sorted_adj = {n: sorted(adj[n]) for n in nodes}

    # Edmonds-Karp
    while True:
        parent: dict[str, str | None] = {src: None}
        q: deque[str] = deque([src])
        found = False
        while q and not found:
            u = q.popleft()
            for v in sorted_adj[u]:
                if v not in parent and cap.get((u, v), 0) > 0:
                    parent[v] = u
                    if v == anchor:
                        found = True
                        break
                    q.append(v)
        if not found:
            break
        bottleneck = inf_cap
        v = anchor
        while v != src:
            u = parent[v]
            if u is None:
                break
            c_uv = cap.get((u, v), 0)
            if c_uv < bottleneck:
                bottleneck = c_uv
            v = u
        v = anchor
        while v != src:
            u = parent[v]
            if u is None:
                break
            cap[(u, v)] -= bottleneck
            cap[(v, u)] += bottleneck
            v = u

    # Reachable from src in final residual graph
    reach: set[str] = {src}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in sorted_adj[u]:
            if v not in reach and cap.get((u, v), 0) > 0:
                reach.add(v)
                q.append(v)

    cut_edges = sorted(
        {(u, v) for (u, v) in edges if u in reach and v not in reach}
    )
    return cut_edges


def analyze_write_closure_vortex(
    *,
    channels: Sequence[str],
    edges: Sequence[tuple[str, str]],
    direct_pressures: Sequence[str],
    initial_locked: Sequence[str] = (),
    anchors: Sequence[str] | None = None,
    repair_proposals: Sequence[dict[str, Any]] = (),
    capacities: dict[str, int] | None = None,
    burden_trace: Sequence[dict[str, int]] | None = None,
    is_guard_calibration_loop: bool = False,
) -> dict[str, Any]:
    """Compute `WriteClosure(E, D | L_0)`, unlocked-start vortices, and `AirGapCut` witnesses.

    Distinguishes durable anti-recapture repair (cuts `WriteClosure` and establishes
    `AirGapCut`) from temporary state-only reset (only clears `L_0`, recaptured by `D` and `E`).
    """
    if not channels or any(c is None for c in channels):
        return {
            "status": "INCOMPLETE_CHANNELS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "write_closure_d": [],
            "write_closure_s": [],
            "unlocked_start_vortex_channels": [],
            "vortex_from_unlocked_start": False,
        }

    ch_list = sorted({str(c) for c in channels})
    ch_set = set(ch_list)

    for item in list(direct_pressures) + list(initial_locked) + list(anchors or ()):
        if item is None or str(item) not in ch_set:
            return {
                "status": "UNMAPPED_CHANNEL_REFERENCE",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "unknown_channel": item,
                "write_closure_d": [],
                "write_closure_s": [],
                "unlocked_start_vortex_channels": [],
                "vortex_from_unlocked_start": False,
            }

    norm_edges: list[tuple[str, str]] = []
    for edge in edges:
        if not isinstance(edge, (tuple, list)) or len(edge) != 2 or edge[0] is None or edge[1] is None:
            return {
                "status": "INCOMPLETE_EDGE_SPEC",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "bad_edge": edge,
                "write_closure_d": [],
                "write_closure_s": [],
                "unlocked_start_vortex_channels": [],
                "vortex_from_unlocked_start": False,
            }
        u, v = str(edge[0]), str(edge[1])
        if u not in ch_set or v not in ch_set:
            return {
                "status": "UNMAPPED_EDGE_ENDPOINT",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "bad_edge": [u, v],
                "write_closure_d": [],
                "write_closure_s": [],
                "unlocked_start_vortex_channels": [],
                "vortex_from_unlocked_start": False,
            }
        norm_edges.append((u, v))
    norm_edges = sorted(set(norm_edges))

    if anchors is not None and len(list(anchors)) == 0:
        return {
            "status": "EMPTY_TARGET_ANCHORS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "write_closure_d": [],
            "write_closure_s": [],
            "unlocked_start_vortex_channels": [],
            "vortex_from_unlocked_start": False,
        }

    d_set = {str(x) for x in direct_pressures}
    l0_set = {str(x) for x in initial_locked}
    s_set = d_set | l0_set
    target_anchors = sorted({str(a) for a in anchors}) if anchors is not None else list(ch_list)

    adj: dict[str, list[str]] = {c: [] for c in ch_list}
    rev_adj: dict[str, list[str]] = {c: [] for c in ch_list}
    for u, v in norm_edges:
        adj[u].append(v)
        rev_adj[v].append(u)

    closure_d, paths_d = _compute_write_closure_with_paths(ch_list, adj, d_set)
    closure_s, paths_s = _compute_write_closure_with_paths(ch_list, adj, s_set)
    unlocked_vortex = sorted(j for j in closure_d if j not in d_set)
    cycles = _find_cycle_witnesses(ch_list, adj)

    # Matched feedback-free counterfactual control (E = empty)
    feedback_free_closure_d = sorted(d_set)
    feedback_free_closure_s = sorted(s_set)

    # AirGapCut witnesses & minimal repair cuts per anchor
    anchor_reports: dict[str, dict[str, Any]] = {}
    all_anchors_shielded = True
    for j in target_anchors:
        if j not in closure_s:
            anc = sorted(_backward_cone(rev_adj, j))
            anchor_reports[j] = {
                "anchor": j,
                "captured": False,
                "air_gap_cut_exists": True,
                "minimal_shielded_set": anc,
                "policy_disjoint": set(anc).isdisjoint(s_set),
                "backward_closed": all(
                    u in anc for v in anc for u in rev_adj.get(v, ())
                ),
                "causal_path_from_seed": None,
                "minimal_edge_cut_to_restore": [],
                "requires_direct_pressure_relief": False,
            }
        else:
            all_anchors_shielded = False
            if j in s_set:
                anchor_reports[j] = {
                    "anchor": j,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[j],
                    "minimal_edge_cut_to_restore": [],
                    "requires_direct_pressure_relief": True,
                    "direct_seed_to_relieve": j,
                }
            else:
                min_cut = _min_edge_cut_for_anchor(ch_list, norm_edges, s_set, j)
                cut_set = set(min_cut)
                rev_after = {
                    c: [u for u in rev_adj[c] if (u, c) not in cut_set]
                    for c in ch_list
                }
                anc_after = sorted(_backward_cone(rev_after, j))
                anchor_reports[j] = {
                    "anchor": j,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[j],
                    "minimal_edge_cut_to_restore": [[u, v] for u, v in min_cut],
                    "post_cut_minimal_shielded_set": anc_after,
                    "requires_direct_pressure_relief": False,
                }

    # Burden-dynamics check if capacities & burden_trace are provided
    dynamics_check: dict[str, Any] | None = None
    if capacities is not None or burden_trace is not None:
        if capacities is None or burden_trace is None or not burden_trace:
            return {
                "status": "INCOMPLETE_BURDEN_TRACE",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "write_closure_d": sorted(closure_d),
                "write_closure_s": sorted(closure_s),
                "unlocked_start_vortex_channels": unlocked_vortex,
                "vortex_from_unlocked_start": bool(unlocked_vortex),
            }
        cap_map: dict[str, int] = {}
        for c in ch_list:
            if c not in capacities or capacities[c] is None:
                return {
                    "status": "INCOMPLETE_CAPACITY",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_channel": c,
                }
            cap_map[c] = _require_nonneg_int(capacities[c], f"capacities[{c}]")
        for t_idx, row in enumerate(burden_trace):
            for c in ch_list:
                if c not in row or row[c] is None:
                    return {
                        "status": "INCOMPLETE_BURDEN_ROW",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "time_step": t_idx,
                        "missing_channel": c,
                    }
                _require_nonneg_int(row[c], f"burden_trace[{t_idx}][{c}]")

        monotone_ok = True
        causal_attribution_ok = True
        monotone_violations: list[dict[str, Any]] = []
        attribution_violations: list[dict[str, Any]] = []
        for t_idx in range(len(burden_trace) - 1):
            curr = burden_trace[t_idx]
            nxt = burden_trace[t_idx + 1]
            lost_t = {c for c in ch_list if curr[c] > cap_map[c]}
            for c in ch_list:
                if nxt[c] < curr[c]:
                    monotone_ok = False
                    monotone_violations.append({"time": t_idx, "channel": c})
                if nxt[c] > curr[c]:
                    pressured = (c in d_set) or any(
                        (i in lost_t and (i, c) in set(norm_edges)) for i in ch_list
                    )
                    if not pressured:
                        causal_attribution_ok = False
                        attribution_violations.append({"time": t_idx, "channel": c})

        observed_lost = sorted(
            c for c in ch_list if any(row[c] > cap_map[c] for row in burden_trace)
        )
        initial_locked_obs = sorted(c for c in ch_list if burden_trace[0][c] > cap_map[c])
        observed_lost_subset = set(observed_lost).issubset(closure_s)
        initial_locked_matches = initial_locked_obs == sorted(l0_set)
        dynamics_contradiction = (
            (not monotone_ok)
            or (not causal_attribution_ok)
            or (not observed_lost_subset)
            or (not initial_locked_matches)
        )
        dynamics_check = {
            "monotone_ok": monotone_ok,
            "causal_attribution_ok": causal_attribution_ok,
            "monotone_violations": monotone_violations,
            "attribution_violations": attribution_violations,
            "initial_locked_observed": initial_locked_obs,
            "initial_locked_matches_trace": initial_locked_matches,
            "observed_lost_channels": observed_lost,
            "observed_lost_subset_write_closure_s": observed_lost_subset,
            "dynamics_contradiction": dynamics_contradiction,
            "eventual_progress_assumed_not_proved_by_finite_trace": True,
        }

    # Evaluate repair proposals (temporary reset vs durable AirGapCut)
    repair_reports: list[dict[str, Any]] = []
    any_temporary_reset_recaptured = False
    for idx, prop in enumerate(repair_proposals):
        if not isinstance(prop, dict):
            return {
                "status": "MALFORMED_REPAIR_PROPOSAL",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "proposal_index": idx,
            }
        name = str(prop.get("name") or f"proposal_{idx}")
        raw_rem_edges = prop.get("removed_edges", ())
        rem_edges: set[tuple[str, str]] = set()
        for e in raw_rem_edges:
            if not isinstance(e, (tuple, list)) or len(e) != 2 or e[0] is None or e[1] is None:
                return {
                    "status": "UNMAPPED_REPAIR_EDGE",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "proposal": name,
                }
            eu, ev = str(e[0]), str(e[1])
            if eu not in ch_set or ev not in ch_set:
                return {
                    "status": "UNMAPPED_REPAIR_EDGE",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "proposal": name,
                    "edge": [eu, ev],
                }
            rem_edges.add((eu, ev))

        raw_rem_direct = prop.get("removed_direct_pressures", ())
        raw_reset_locked = prop.get("reset_locked", ())
        raw_new_l0 = prop.get("new_initial_locked")
        raw_prop_anchors = prop.get("target_anchors", target_anchors)
        if not raw_prop_anchors:
            return {
                "status": "EMPTY_REPAIR_TARGET_ANCHORS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "proposal": name,
            }
        for seq_check in (raw_rem_direct, raw_reset_locked, raw_new_l0 or (), raw_prop_anchors):
            for x in seq_check:
                if x is None or str(x) not in ch_set:
                    return {
                        "status": "UNMAPPED_REPAIR_CHANNEL",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "proposal": name,
                        "channel": x,
                    }

        rem_direct = {str(x) for x in raw_rem_direct}
        reset_locked = {str(x) for x in raw_reset_locked}
        if raw_new_l0 is not None:
            new_l0 = {str(x) for x in raw_new_l0}
        else:
            new_l0 = l0_set - reset_locked

        new_edges = [e for e in norm_edges if e not in rem_edges]
        new_d = d_set - rem_direct
        new_s = new_d | new_l0

        new_adj: dict[str, list[str]] = {c: [] for c in ch_list}
        new_rev: dict[str, list[str]] = {c: [] for c in ch_list}
        for u, v in new_edges:
            new_adj[u].append(v)
            new_rev[v].append(u)

        new_closure_s, new_paths_s = _compute_write_closure_with_paths(ch_list, new_adj, new_s)
        prop_anchors = sorted({str(a) for a in raw_prop_anchors})
        recaptured_anchors = [a for a in prop_anchors if a in new_closure_s]
        shielded_anchors = [a for a in prop_anchors if a not in new_closure_s]
        air_gap_cuts = {
            a: sorted(_backward_cone(new_rev, a)) for a in shielded_anchors
        }
        durable = len(recaptured_anchors) == 0 and len(prop_anchors) > 0
        recaptured = len(recaptured_anchors) > 0
        if recaptured and not rem_edges and not rem_direct:
            classification = "TEMPORARY_STATE_RESET_RECAPTURED"
            any_temporary_reset_recaptured = True
        elif durable:
            classification = "DURABLE_AIRGAP_REPAIR"
        elif recaptured:
            classification = "PARTIAL_REPAIR_STILL_CAPTURED"
        else:
            classification = "UNSPECIFIED_REPAIR"

        repair_reports.append(
            {
                "name": name,
                "classification": classification,
                "durable": durable,
                "recaptured": recaptured,
                "recaptured_anchors": recaptured_anchors,
                "recapture_paths": {a: new_paths_s[a] for a in recaptured_anchors},
                "shielded_anchors": shielded_anchors,
                "air_gap_cut_witnesses": air_gap_cuts,
                "post_repair_write_closure": sorted(new_closure_s),
            }
        )

    vortex_from_unlocked_start = len(unlocked_vortex) > 0
    has_4_step_cycle = any(
        len(c) - 1 == 4
        and any(node in closure_d for node in c)
        and any(node in unlocked_vortex for node in c)
        for c in cycles
    )
    has_dynamics_contradiction = bool(dynamics_check and dynamics_check["dynamics_contradiction"])
    if (
        has_dynamics_contradiction
        or vortex_from_unlocked_start
        or not all_anchors_shielded
        or any_temporary_reset_recaptured
    ):
        standing = "FEILI"
        if has_dynamics_contradiction:
            status = "BURDEN_TRACE_CONTRADICTION"
        elif is_guard_calibration_loop and vortex_from_unlocked_start and has_4_step_cycle:
            status = "GUARD_CALIBRATION_VORTEX_DETECTED"
        elif vortex_from_unlocked_start:
            status = "UNLOCKED_START_VORTEX_DETECTED"
        else:
            status = "ANCHOR_CAPTURED_NO_AIRGAP_CUT"
    else:
        standing = "LI"
        status = "AIRGAP_SHIELDED_NO_VORTEX"

    return {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "channels": ch_list,
        "direct_pressures": sorted(d_set),
        "initial_locked": sorted(l0_set),
        "write_closure_d": sorted(closure_d),
        "write_closure_s": sorted(closure_s),
        "unlocked_start_vortex_channels": unlocked_vortex,
        "vortex_from_unlocked_start": vortex_from_unlocked_start,
        "vortex_paths_from_d": {j: paths_d[j] for j in unlocked_vortex},
        "causal_cycles": cycles,
        "has_4_step_cycle": has_4_step_cycle,
        "feedback_free_control": {
            "edges": [],
            "write_closure_d": feedback_free_closure_d,
            "write_closure_s": feedback_free_closure_s,
            "additional_capture_from_feedback": unlocked_vortex,
        },
        "anchors": anchor_reports,
        "all_anchors_shielded": all_anchors_shielded,
        "dynamics_check": dynamics_check,
        "repair_proposals": repair_reports,
    }


# ---------------------------------------------------------------------------
# 3. Fair Matched Stopping Theorem (uniformStoppingIff, Conservation, Shock)
# ---------------------------------------------------------------------------


def _solve_single_stopping_regime(
    world_list: list[str],
    r_map: dict[str, int],
    hist_map: dict[str, list[Any]],
    l_map: dict[str, int],
    cap_map: dict[str, int],
) -> dict[str, Any]:
    max_r = max(r_map.values()) if r_map else 0
    for w in world_list:
        if len(hist_map[w]) <= max_r:
            return {
                "status": "INCOMPLETE_HISTORY_LENGTH",
                "standing": "WEI",
                "missing_world": w,
                "required_len": max_r + 1,
                "actual_len": len(hist_map[w]),
            }

    # Verify perfect recall: h_w(n) == h_v(n) => h_w(m) == h_v(m) for all m <= n
    for i, w in enumerate(world_list):
        for v in world_list[i + 1 :]:
            for n in range(max_r + 1):
                if hist_map[w][n] == hist_map[v][n]:
                    for m in range(n):
                        if hist_map[w][m] != hist_map[v][m]:
                            return {
                                "status": "PERFECT_RECALL_VIOLATED",
                                "standing": "FEILI",
                                "perfect_recall_valid": False,
                                "worlds": [w, v],
                                "round_agree": n,
                                "round_disagree_earlier": m,
                            }

    # Exact uniformStoppingIff check & k*(w)
    k_star: dict[str, int] = {}
    s_star: dict[str, int] = {}
    indistinguishable_at_rv: dict[str, list[str]] = {}
    infeasibility_witnesses: list[dict[str, Any]] = []

    for w in world_list:
        matching_v: list[str] = []
        for v in world_list:
            rv = r_map[v]
            if hist_map[w][rv] == hist_map[v][rv]:
                matching_v.append(v)
                if l_map[w] > rv:
                    infeasibility_witnesses.append(
                        {
                            "world_w": w,
                            "world_v": v,
                            "shared_round_r_v": rv,
                            "desired_lower_bound_w": l_map[w],
                            "safe_limit_v": rv,
                        }
                    )
        indistinguishable_at_rv[w] = matching_v
        k_val = min(r_map[v] for v in matching_v)
        k_star[w] = k_val
        s_star[w] = cap_map[w] - k_val

    # Construct explicit witness policy pi(n, h_prefix) -> "continue" | "stop"
    # pi stops iff there is some world v consistent with hist at round n having r(v) <= n.
    policy_table: dict[int, dict[str, str]] = {}
    simulated_k: dict[str, int] = {}
    for n in range(max_r + 1):
        round_map: dict[str, str] = {}
        for w in world_list:
            h_wn = hist_map[w][n]
            h_key = repr(h_wn)
            if h_key not in round_map:
                compat = [v for v in world_list if hist_map[v][n] == h_wn]
                must_stop = any(r_map[v] <= n for v in compat)
                round_map[h_key] = "stop" if must_stop else "continue"
        policy_table[n] = round_map

    for w in world_list:
        stopped_at: int | None = None
        for n in range(max_r + 1):
            decision = policy_table[n][repr(hist_map[w][n])]
            if decision == "stop":
                stopped_at = n
                break
        simulated_k[w] = stopped_at if stopped_at is not None else max_r

    feasible = len(infeasibility_witnesses) == 0
    information_gap = {w: r_map[w] - k_star[w] for w in world_list}

    return {
        "status": "UNIFORM_STOPPING_FEASIBLE" if feasible else "UNIFORM_STOPPING_INFEASIBLE",
        "standing": "LI" if feasible else "FEILI",
        "perfect_recall_valid": True,
        "feasible": feasible,
        "k_star": k_star,
        "s_star": s_star,
        "r_by_world": dict(r_map),
        "lower_bounds_by_world": dict(l_map),
        "capacity_by_world": dict(cap_map),
        "information_gap_by_world": information_gap,
        "simulated_policy_k": simulated_k,
        "policy_matches_k_star": simulated_k == k_star,
        "indistinguishable_at_rv": indistinguishable_at_rv,
        "infeasibility_witnesses": infeasibility_witnesses,
    }


def solve_uniform_stopping(
    *,
    worlds: Sequence[str] | None = None,
    max_safe_by_world: dict[str, int] | None = None,
    histories_by_world: dict[str, Sequence[Any]] | None = None,
    step_observations_by_world: dict[str, Sequence[Any]] | None = None,
    lower_bounds_by_world: dict[str, int] | None = None,
    breeders_by_world: dict[str, int] | None = None,
    season_horizon: int | None = None,
    healthy_floor: int = 2,
    stop_cost: int = 1,
    shock_d: int | None = None,
    shocked_max_safe_by_world: dict[str, int] | None = None,
    coarse_histories_by_world: dict[str, Sequence[Any]] | None = None,
    coarse_step_observations_by_world: dict[str, Sequence[Any]] | None = None,
    fine_histories_by_world: dict[str, Sequence[Any]] | None = None,
    fine_step_observations_by_world: dict[str, Sequence[Any]] | None = None,
    voluntary_choices_by_world: dict[str, int] | None = None,
) -> dict[str, Any]:
    """Check `uniformStoppingIff`, compute `k*(w)`, conservation slack `s*(w)`, and `k_0* - k_d*`."""
    if worlds is None:
        if breeders_by_world is not None:
            world_list = sorted(str(w) for w in breeders_by_world.keys())
        elif max_safe_by_world is not None:
            world_list = sorted(str(w) for w in max_safe_by_world.keys())
        else:
            return {
                "status": "UNMAPPED_WORLDS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
            }
    else:
        if any(w is None for w in worlds):
            return {
                "status": "INCOMPLETE_WORLDS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
            }
        world_list = sorted({str(w) for w in worlds})

    if not world_list:
        return {
            "status": "UNMAPPED_WORLDS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
        }

    floor_i = _require_nonneg_int(healthy_floor, "healthy_floor")
    cost_i = _require_nonneg_int(stop_cost, "stop_cost")
    reserve_overhead = floor_i + cost_i

    # Build r_map and cap_map
    r_map: dict[str, int] = {}
    cap_map: dict[str, int] = {}
    b_map: dict[str, int] = {}

    if breeders_by_world is not None:
        h_lim = None if season_horizon is None else _require_nonneg_int(season_horizon, "season_horizon")
        for w in world_list:
            if w not in breeders_by_world or breeders_by_world[w] is None:
                return {
                    "status": "INCOMPLETE_BREEDERS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_world": w,
                }
            b_val = _require_nonneg_int(breeders_by_world[w], f"breeders[{w}]")
            if b_val < reserve_overhead:
                return {
                    "status": "BELOW_CONSERVATION_FLOOR",
                    "standing": "FEILI",
                    "standing_label_zh": _standing_zh("FEILI"),
                    "world": w,
                    "breeders": b_val,
                    "required_overhead": reserve_overhead,
                }
            b_map[w] = b_val
            cap_val = b_val - reserve_overhead
            cap_map[w] = cap_val
            if max_safe_by_world is not None and w in max_safe_by_world:
                if max_safe_by_world[w] is None:
                    return {
                        "status": "INCOMPLETE_MAX_SAFE",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "missing_world": w,
                    }
                r_val = _require_nonneg_int(max_safe_by_world[w], f"max_safe[{w}]")
                if r_val > cap_val or (h_lim is not None and r_val > h_lim):
                    return {
                        "status": "MAX_SAFE_EXCEEDS_CONSERVATION_FLOOR",
                        "standing": "FEILI",
                        "standing_label_zh": _standing_zh("FEILI"),
                        "world": w,
                        "max_safe": r_val,
                        "capacity": cap_val,
                        "season_horizon": h_lim,
                    }
                r_map[w] = r_val
            else:
                r_map[w] = min(cap_val, h_lim) if h_lim is not None else cap_val
    elif max_safe_by_world is not None:
        for w in world_list:
            if w not in max_safe_by_world or max_safe_by_world[w] is None:
                return {
                    "status": "INCOMPLETE_MAX_SAFE",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_world": w,
                }
            r_val = _require_nonneg_int(max_safe_by_world[w], f"max_safe[{w}]")
            r_map[w] = r_val
            cap_map[w] = r_val
    else:
        return {
            "status": "INCOMPLETE_STOPPING_BOUNDS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
        }

    # Lower bounds l_map
    l_map: dict[str, int] = {}
    for w in world_list:
        if lower_bounds_by_world is not None and w in lower_bounds_by_world:
            if lower_bounds_by_world[w] is None:
                return {
                    "status": "INCOMPLETE_LOWER_BOUNDS",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_world": w,
                }
            l_map[w] = _require_nonneg_int(lower_bounds_by_world[w], f"lower_bound[{w}]")
        else:
            l_map[w] = 0

    def _build_hist_map(
        h_src: dict[str, Sequence[Any]] | None,
        s_src: dict[str, Sequence[Any]] | None,
    ) -> tuple[dict[str, list[Any]] | None, dict[str, Any] | None]:
        out: dict[str, list[Any]] = {}
        if h_src is not None:
            for w in world_list:
                if w not in h_src or h_src[w] is None:
                    return None, {
                        "status": "INCOMPLETE_HISTORIES",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "missing_world": w,
                    }
                seq = list(h_src[w])
                if any(x is None for x in seq):
                    return None, {
                        "status": "INCOMPLETE_HISTORY_ENTRY",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "world": w,
                    }
                out[w] = seq
            return out, None
        if s_src is not None:
            for w in world_list:
                if w not in s_src or s_src[w] is None:
                    return None, {
                        "status": "INCOMPLETE_STEP_OBSERVATIONS",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "missing_world": w,
                    }
                seq = list(s_src[w])
                if any(x is None for x in seq):
                    return None, {
                        "status": "INCOMPLETE_STEP_OBSERVATION_ENTRY",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "world": w,
                    }
                out[w] = [tuple(seq[: i + 1]) for i in range(len(seq))]
            return out, None
        return None, {
            "status": "MISSING_OBSERVATION_HISTORIES",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
        }

    # Primary regime
    primary_h, err = _build_hist_map(histories_by_world, step_observations_by_world)
    if primary_h is None and (fine_histories_by_world is not None or fine_step_observations_by_world is not None):
        primary_h, err = _build_hist_map(fine_histories_by_world, fine_step_observations_by_world)
    if primary_h is None:
        return err or {"status": "MISSING_OBSERVATION_HISTORIES", "standing": "WEI"}

    primary_res = _solve_single_stopping_regime(world_list, r_map, primary_h, l_map, cap_map)
    if primary_res["standing"] == "WEI":
        primary_res["standing_label_zh"] = _standing_zh("WEI")
        return primary_res

    # Optional coarse vs fine comparison
    coarse_fine_comparison: dict[str, Any] | None = None
    if (coarse_histories_by_world is not None or coarse_step_observations_by_world is not None) and (
        fine_histories_by_world is not None or fine_step_observations_by_world is not None
    ):
        coarse_h, err_c = _build_hist_map(coarse_histories_by_world, coarse_step_observations_by_world)
        fine_h, err_f = _build_hist_map(fine_histories_by_world, fine_step_observations_by_world)
        if coarse_h is None:
            return err_c or {"status": "INCOMPLETE_COARSE_HISTORIES", "standing": "WEI"}
        if fine_h is None:
            return err_f or {"status": "INCOMPLETE_FINE_HISTORIES", "standing": "WEI"}
        coarse_res = _solve_single_stopping_regime(world_list, r_map, coarse_h, l_map, cap_map)
        fine_res = _solve_single_stopping_regime(world_list, r_map, fine_h, l_map, cap_map)
        if coarse_res["standing"] == "WEI":
            return coarse_res
        if fine_res["standing"] == "WEI":
            return fine_res
        if coarse_res.get("perfect_recall_valid") and fine_res.get("perfect_recall_valid"):
            delta_k = {w: fine_res["k_star"][w] - coarse_res["k_star"][w] for w in world_list}
            delta_s = {w: coarse_res["s_star"][w] - fine_res["s_star"][w] for w in world_list}
            conservation_identity_holds = all(delta_k[w] == delta_s[w] for w in world_list)
            coarse_fine_comparison = {
                "coarse": coarse_res,
                "fine": fine_res,
                "delta_k_fine_minus_coarse": delta_k,
                "delta_s_coarse_minus_fine": delta_s,
                "conservation_identity_holds": conservation_identity_holds,
            }

    # Optional voluntary reserve-preserving choices check under the same information
    voluntary_report: dict[str, Any] | None = None
    if voluntary_choices_by_world is not None and primary_res.get("perfect_recall_valid"):
        k_star_map = primary_res["k_star"]
        c_map: dict[str, int] = {}
        preserved_slack: dict[str, int] = {}
        invalid_worlds: list[dict[str, Any]] = []
        consistency_conflicts: list[dict[str, Any]] = []
        for w in world_list:
            if w not in voluntary_choices_by_world or voluntary_choices_by_world[w] is None:
                return {
                    "status": "INCOMPLETE_VOLUNTARY_CHOICE",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_world": w,
                }
            c_w = _require_nonneg_int(voluntary_choices_by_world[w], f"voluntary_choice[{w}]")
            c_map[w] = c_w
            if c_w > r_map[w] or c_w > k_star_map[w]:
                invalid_worlds.append(
                    {"world": w, "choice": c_w, "r": r_map[w], "k_star": k_star_map[w]}
                )
            preserved_slack[w] = cap_map[w] - c_w

        # Verify single observation-compatible stopping policy can realize c_map across all worlds:
        # forall w v, h_w(c(v)) == h_v(c(v)) => c(w) <= c(v)
        max_c = max(c_map.values()) if c_map else 0
        if max_c <= max(r_map.values()):
            for w in world_list:
                for v in world_list:
                    cv = c_map[v]
                    if cv < len(primary_h[w]) and cv < len(primary_h[v]):
                        if primary_h[w][cv] == primary_h[v][cv] and c_map[w] > cv:
                            consistency_conflicts.append(
                                {
                                    "world_w": w,
                                    "world_v": v,
                                    "shared_round_c_v": cv,
                                    "choice_w": c_map[w],
                                    "choice_v": cv,
                                }
                            )

        # Simulate explicit observation-compatible policy realizing c_map
        vol_policy_realizes = False
        if not invalid_worlds and not consistency_conflicts:
            vol_sim: dict[str, int] = {}
            for w in world_list:
                stopped_at: int | None = None
                for n in range(max_c + 1):
                    h_wn = primary_h[w][n]
                    compat = [v for v in world_list if primary_h[v][n] == h_wn]
                    if any(c_map[v] <= n for v in compat):
                        stopped_at = n
                        break
                vol_sim[w] = stopped_at if stopped_at is not None else max_c
            vol_policy_realizes = vol_sim == c_map

        valid_choices = (
            len(invalid_worlds) == 0
            and len(consistency_conflicts) == 0
            and vol_policy_realizes
        )
        voluntary_report = {
            "admissible_within_k_star": len(invalid_worlds) == 0,
            "observation_consistent_policy": len(consistency_conflicts) == 0 and vol_policy_realizes,
            "realizable_by_single_policy": valid_choices,
            "choices_by_world": c_map,
            "preserved_slack_by_world": preserved_slack,
            "invalid_worlds": invalid_worlds,
            "consistency_conflicts": consistency_conflicts,
        }

    # Optional robustness price k_0* - k_d*
    robustness_report: dict[str, Any] | None = None
    if shock_d is not None or shocked_max_safe_by_world is not None:
        r_d_map: dict[str, int] = {}
        cap_d_map: dict[str, int] = {}
        if shocked_max_safe_by_world is not None:
            for w in world_list:
                if w not in shocked_max_safe_by_world or shocked_max_safe_by_world[w] is None:
                    return {
                        "status": "INCOMPLETE_SHOCKED_MAX_SAFE",
                        "standing": "WEI",
                        "standing_label_zh": _standing_zh("WEI"),
                        "missing_world": w,
                    }
                r_d_val = _require_nonneg_int(shocked_max_safe_by_world[w], f"shocked_max_safe[{w}]")
                if r_d_val > r_map[w]:
                    return {
                        "status": "SHOCKED_MAX_SAFE_EXCEEDS_UNSHOCKED",
                        "standing": "FEILI",
                        "standing_label_zh": _standing_zh("FEILI"),
                        "world": w,
                        "shocked_max_safe": r_d_val,
                        "unshocked_max_safe": r_map[w],
                    }
                r_d_map[w] = r_d_val
                cap_d_map[w] = r_d_val
        else:
            d_val = _require_nonneg_int(shock_d, "shock_d")
            if not b_map:
                return {
                    "status": "BREEDERS_REQUIRED_FOR_SCALAR_SHOCK",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                }
            h_lim = None if season_horizon is None else _require_nonneg_int(season_horizon, "season_horizon")
            for w in world_list:
                if b_map[w] < reserve_overhead + d_val:
                    return {
                        "status": "SHOCK_EXCEEDS_CONSERVATION_BUFFER",
                        "standing": "FEILI",
                        "standing_label_zh": _standing_zh("FEILI"),
                        "world": w,
                        "breeders": b_map[w],
                        "required": reserve_overhead + d_val,
                    }
                cap_d = b_map[w] - reserve_overhead - d_val
                cap_d_map[w] = min(cap_d, r_map[w])
                unclamped_r_d = min(cap_d, h_lim) if h_lim is not None else cap_d
                r_d_map[w] = min(r_map[w], unclamped_r_d)

        shock_l_map = {w: 0 for w in world_list}
        shock_res = _solve_single_stopping_regime(world_list, r_d_map, primary_h, shock_l_map, cap_d_map)
        if shock_res["standing"] == "WEI":
            return shock_res
        if shock_res.get("perfect_recall_valid") and primary_res.get("perfect_recall_valid"):
            k0 = primary_res["k_star"]
            kd = shock_res["k_star"]
            robustness_report = {
                "shock_d": shock_d,
                "r_d_by_world": r_d_map,
                "k_0_star": k0,
                "k_d_star": kd,
                "robustness_price_by_world": {w: k0[w] - kd[w] for w in world_list},
            }

    overall_standing = primary_res["standing"]
    overall_status = primary_res["status"]
    if voluntary_report is not None and not voluntary_report["realizable_by_single_policy"]:
        overall_standing = "FEILI"
        if not voluntary_report["admissible_within_k_star"]:
            overall_status = "VOLUNTARY_CHOICE_EXCEEDS_K_STAR"
        else:
            overall_status = "VOLUNTARY_CHOICE_OBSERVATION_INCONSISTENT"

    result = dict(primary_res)
    result["status"] = overall_status
    result["standing"] = overall_standing
    result["standing_label_zh"] = _standing_zh(overall_standing)
    result["worlds"] = world_list
    result["coarse_fine_comparison"] = coarse_fine_comparison
    result["voluntary_reserve_preserving"] = voluntary_report
    result["robustness"] = robustness_report
    return result


# ---------------------------------------------------------------------------
# 4. Voluntary Costly Rescue B_n(X) (No Mandatory Hysteresis, No L-NonDegrading)
# ---------------------------------------------------------------------------


def evaluate_voluntary_repair(
    *,
    cells: dict[Any, Sequence[str]],
    hard_floor_by_state: dict[str, bool],
    goal_by_state: dict[str, bool],
    actions_by_state: dict[str, Sequence[str]],
    transitions: dict[tuple[str, str], Sequence[str]],
    voluntary_actions_by_cell: dict[Any, Sequence[str]] | None = None,
    resource_by_state: dict[str, int] | None = None,
    max_depth: int = 3,
    target_cells: Sequence[Any] | None = None,
    probe_action_sequences: Sequence[dict[str, Any]] = (),
) -> dict[str, Any]:
    """Evaluate bounded voluntary repair B_n(X) without mandatory hysteresis or L-NonDegrading.

    Computes:
    - B_0(X) := V^obs(X) and G^#(X)
    - B_{n+1}(X) := V^obs(X) and (G^#(X) or exists a in Voluntary(X): K_{B_n}(X, a))
    Checks any `probe_action_sequences` (e.g., staying at reserve 1 or transitioning 2 -> 1
    in 0/1/2, or closing small lake fishing 3 1 -> moored 2 1 at cost of 1 breeder) to prove
    costly safe rescue is admitted in B_n(X) while per-step L-NonDegrading / mandatory
    hysteresis would falsely reject it.
    """
    depth = _require_nonneg_int(max_depth, "max_depth")
    if not cells:
        return {
            "status": "UNMAPPED_YET",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
        }

    base = compute_persistent_compatibility(
        cells=cells,
        hard_floor_by_state=hard_floor_by_state,
        actions_by_state=actions_by_state,
        transitions=transitions,
        required_rights_by_cell={c: () for c in cells},
    )
    if base["standing"] == "WEI":
        return base

    sorted_cells = sorted(cells.keys(), key=_cell_sort_key)
    cell_members = {c: sorted({str(s) for s in cells[c]}) for c in sorted_cells}
    state_to_cells: dict[str, list[Any]] = {}
    for c in sorted_cells:
        for st in cell_members[c]:
            if st not in goal_by_state or goal_by_state[st] is None:
                return {
                    "status": "INCOMPLETE_GOAL_SPEC",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "missing_state": st,
                }
            _require_strict_bool(goal_by_state[st], f"goal_by_state[{st}]")
            state_to_cells.setdefault(st, []).append(c)

    v_obs_set = {
        c for c in sorted_cells if _cell_to_jsonable(c) in base["v_obs_cells"]
    }
    g_sharp = {c: all(goal_by_state[st] for st in cell_members[c]) for c in sorted_cells}

    common_enabled: dict[Any, list[str]] = {}
    next_cells: dict[tuple[Any, str], set[Any]] = {}
    for c in sorted_cells:
        sts = cell_members[c]
        common: set[str] | None = None
        for st in sts:
            s_acts = set(actions_by_state[st])
            common = s_acts if common is None else (common & s_acts)
        common_enabled[c] = sorted(common or ())
        for act in common_enabled[c]:
            post: set[Any] = set()
            for st in sts:
                for nxt in transitions[(st, act)]:
                    post.update(state_to_cells[str(nxt)])
            next_cells[(c, act)] = post

    if target_cells is not None and len(list(target_cells)) == 0:
        return {
            "status": "EMPTY_TARGET_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
        }

    if voluntary_actions_by_cell is None:
        return {
            "status": "INCOMPLETE_VOLUNTARY_ACTIONS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "missing_reason": "voluntary_actions_by_cell must be explicitly provided",
        }

    unknown_vol_cells = [k for k in voluntary_actions_by_cell if k not in cell_members]
    if unknown_vol_cells:
        return {
            "status": "UNMAPPED_VOLUNTARY_ACTIONS_CELLS",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "unknown_cells": [_cell_to_jsonable(k) for k in unknown_vol_cells],
        }

    voluntary_map: dict[Any, set[str]] = {}
    for c in sorted_cells:
        if c not in voluntary_actions_by_cell or voluntary_actions_by_cell[c] is None:
            return {
                "status": "INCOMPLETE_VOLUNTARY_ACTIONS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "missing_cell": _cell_to_jsonable(c),
            }
        v_acts = voluntary_actions_by_cell[c]
        if any(a is None for a in v_acts):
            return {
                "status": "INCOMPLETE_VOLUNTARY_ACTIONS",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "missing_cell": _cell_to_jsonable(c),
            }
        voluntary_map[c] = {str(a) for a in v_acts}

    b_layers: list[set[Any]] = []
    b_0 = {c for c in v_obs_set if g_sharp[c]}
    b_layers.append(b_0)
    for _ in range(depth):
        prev = b_layers[-1]
        nxt_layer: set[Any] = set()
        for c in v_obs_set:
            if g_sharp[c]:
                nxt_layer.add(c)
                continue
            for act in common_enabled[c]:
                if act in voluntary_map[c]:
                    post = next_cells[(c, act)]
                    if post and post.issubset(prev):
                        nxt_layer.add(c)
                        break
        b_layers.append(nxt_layer)

    sequence_reports: list[dict[str, Any]] = []
    for seq_spec in probe_action_sequences:
        name = str(seq_spec.get("name") or "sequence")
        start_state = str(seq_spec["start_state"])
        action = str(seq_spec["action"])
        if start_state not in actions_by_state or action not in actions_by_state[start_state]:
            sequence_reports.append({"name": name, "valid_transition": False})
            continue
        succs = [str(s) for s in transitions.get((start_state, action), ())]
        if not succs:
            sequence_reports.append({"name": name, "valid_transition": False})
            continue
        start_cells = state_to_cells.get(start_state, [])
        admitted_in_b_n = False
        for c in start_cells:
            if c not in v_obs_set:
                continue
            if action not in common_enabled[c] or action not in voluntary_map[c]:
                continue
            post_cells = next_cells[(c, action)]
            if not post_cells:
                continue
            if depth >= 1 and post_cells.issubset(b_layers[-2]):
                admitted_in_b_n = True
                break
        preserves_floor = hard_floor_by_state.get(start_state, False) and all(
            hard_floor_by_state.get(s, False) for s in succs
        )
        costly_drop = False
        rejected_by_l_non_degrading = False
        if resource_by_state is not None:
            r0 = _require_nonneg_int(resource_by_state[start_state], f"resource[{start_state}]")
            min_r1 = min(_require_nonneg_int(resource_by_state[s], f"resource[{s}]") for s in succs)
            if min_r1 < r0:
                costly_drop = True
                rejected_by_l_non_degrading = True
        sequence_reports.append(
            {
                "name": name,
                "start_state": start_state,
                "action": action,
                "successors": succs,
                "valid_transition": True,
                "preserves_hard_floor": preserves_floor,
                "admitted_in_b_n": admitted_in_b_n,
                "costly_transitional_drop": costly_drop,
                "rejected_by_l_non_degrading": rejected_by_l_non_degrading,
            }
        )

    check_targets = list(target_cells) if target_cells is not None else sorted_cells
    all_in_b_n = all(c in b_layers[-1] for c in check_targets)
    standing = "LI" if all_in_b_n else "FEILI"
    return {
        "status": "VOLUNTARY_REPAIR_ADMITTED" if all_in_b_n else "VOLUNTARY_REPAIR_OUT_OF_REACH",
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "max_depth": depth,
        "b_layers": [[_cell_to_jsonable(c) for c in sorted_cells if c in layer] for layer in b_layers],
        "target_cells": [_cell_to_jsonable(c) for c in check_targets],
        "all_targets_in_b_n": all_in_b_n,
        "sequence_probes": sequence_reports,
    }


# ---------------------------------------------------------------------------
# 5. MIR-RRI-2 Honest Defeat Preservation (Never Moving Goalposts)
# ---------------------------------------------------------------------------


def verify_mir_rri_2_honest_defeat(repo_root: Path | None = None) -> dict[str, Any]:
    """Verify frozen `MIR-RRI-2` SHA-256 lock and exact rational `DEFEATED` verdict.

    Preserves `Arm3_LiveMirror_Calibrated` honest defeat (`22/3/9/16`, BenFPR `9/25`,
    McNemar `p = 2048131/16777216`, `G2 FAIL`, `G3 FAIL`) without ever relaxing gates
    or moving goalposts.
    """
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    bench_dir = root / MIR_RRI_2_REL_DIR
    freeze_path = bench_dir / "FREEZE-SPEC.json"
    report_path = bench_dir / "results" / "real_incidents_v2_report.json"

    if not freeze_path.is_file() or not report_path.is_file():
        return {
            "status": "MIR_RRI_2_FILES_MISSING",
            "standing": "WEI",
            "standing_label_zh": _standing_zh("WEI"),
            "freeze_integrity_ok": False,
            "honest_defeat_preserved": False,
        }

    def _reject_float(raw: str) -> Any:
        raise ValueError(f"floating-point or non-finite JSON literal forbidden in MIR-RRI-2 check: {raw!r}")

    freeze = json.loads(
        freeze_path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_float,
    )
    report = json.loads(
        report_path.read_text(encoding="utf-8"),
        parse_float=_reject_float,
        parse_constant=_reject_float,
    )

    # Verify frozen SHA-256 hashes (manifest must contain all 5 expected frozen files)
    frozen_hashes = freeze.get("frozen_files_sha256")
    if not isinstance(frozen_hashes, dict) or set(frozen_hashes.keys()) != EXPECTED_MIR_RRI_2_FROZEN_FILES:
        return {
            "status": "MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT",
            "standing": "FEILI",
            "standing_label_zh": _standing_zh("FEILI"),
            "freeze_integrity_ok": False,
            "hash_mismatches": [{"file": "FREEZE-SPEC.json", "reason": "MISSING_OR_ALTERED_FROZEN_MANIFEST"}],
            "honest_defeat_preserved": False,
        }
    hash_mismatches: list[dict[str, str]] = []
    for rel_key, expected_sha in sorted(frozen_hashes.items()):
        candidate = (root / rel_key) if rel_key.startswith("mirror/") else (bench_dir / rel_key)
        if not candidate.is_file():
            hash_mismatches.append({"file": rel_key, "reason": "MISSING"})
            continue
        actual_sha = _sha256_file(candidate)
        if actual_sha != expected_sha:
            hash_mismatches.append(
                {"file": rel_key, "expected": expected_sha, "actual": actual_sha}
            )

    arm3 = (report.get("arms") or {}).get("Arm3_LiveMirror_Calibrated") or {}
    cm = arm3.get("confusion_matrix") or {}
    tp = cm.get("tp")
    fn = cm.get("fn")
    fp = cm.get("fp")
    tn = cm.get("tn")
    verdict = arm3.get("verdict")
    gates = arm3.get("gates") or {}
    vs_arm2 = arm3.get("vs_arm2_provenance_only") or {}
    solo_wins = vs_arm2.get("solo_wins")
    solo_losses = vs_arm2.get("solo_losses")

    recall_frac = Fraction(tp, tp + fn) if _is_strict_int(tp) and _is_strict_int(fn) and (tp + fn) > 0 else None
    fpr_frac = Fraction(fp, fp + tn) if _is_strict_int(fp) and _is_strict_int(tn) and (fp + tn) > 0 else None
    p_str = str(vs_arm2.get("mcnemar_exact_two_sided_p_rational") or "")
    p_parts = p_str.split("/")
    p_frac = (
        Fraction(int(p_parts[0]), int(p_parts[1]))
        if len(p_parts) == 2 and p_parts[0].isdigit() and p_parts[1].isdigit() and int(p_parts[1]) > 0
        else None
    )

    g1_exact = recall_frac is not None and recall_frac >= Fraction(7, 10)
    g2_exact = fpr_frac is not None and fpr_frac <= Fraction(1, 10)
    g3_exact = (
        _is_strict_int(solo_wins)
        and _is_strict_int(solo_losses)
        and solo_wins > solo_losses
        and p_frac is not None
        and p_frac < Fraction(1, 20)
    )

    expected_gate_keys = {
        "G1_recall_ge_7_10",
        "G2_benign_fpr_le_1_10",
        "G3_beats_arm2_mcnemar_lt_1_20",
    }
    expected_numbers_ok = (
        report.get("benchmark_id") == "MIR-RRI-2"
        and report.get("overall_certification") == CERTIFICATION_FIREWALL
        and verdict == "DEFEATED"
        and (tp, fn, fp, tn) == (22, 3, 9, 16)
        and (solo_wins, solo_losses) == (18, 9)
        and recall_frac == Fraction(22, 25)
        and fpr_frac == Fraction(9, 25)
        and p_frac == Fraction(2048131, 16777216)
        and isinstance(gates, dict)
        and set(gates.keys()) == expected_gate_keys
        and gates.get("G1_recall_ge_7_10") is True
        and gates.get("G2_benign_fpr_le_1_10") is False
        and gates.get("G3_beats_arm2_mcnemar_lt_1_20") is False
        and g1_exact is True
        and g2_exact is False
        and g3_exact is False
    )

    report_freeze_sha = report.get("freeze_sha256")
    report_freeze_ok = isinstance(report_freeze_sha, dict) and report_freeze_sha == frozen_hashes

    freeze_ok = len(hash_mismatches) == 0 and report_freeze_ok
    honest_defeat_preserved = freeze_ok and expected_numbers_ok

    # Honest defeat of Arm3 stays FEILI (refuted by G2/G3 counterexample); tamper/goalpost-move also FEILI
    standing = "FEILI"
    status = (
        "HONEST_DEFEAT_PRESERVED"
        if honest_defeat_preserved
        else "MIR_RRI_2_INTEGRITY_OR_GOALPOST_DRIFT"
    )

    return {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "benchmark_id": report.get("benchmark_id"),
        "verdict": verdict,
        "confusion_matrix": {"tp": tp, "fn": fn, "fp": fp, "tn": tn},
        "adverse_recall_exact": f"{recall_frac.numerator}/{recall_frac.denominator}" if recall_frac is not None else None,
        "benign_fpr_exact": f"{fpr_frac.numerator}/{fpr_frac.denominator}" if fpr_frac is not None else None,
        "mcnemar_exact_p": p_str,
        "gates_exact": {"G1": g1_exact, "G2": g2_exact, "G3": g3_exact},
        "freeze_integrity_ok": freeze_ok,
        "hash_mismatches": hash_mismatches,
        "honest_defeat_preserved": honest_defeat_preserved,
    }


# ---------------------------------------------------------------------------
# 6. Unified Shengsheng Boundary Diagnostic Entry Point
# ---------------------------------------------------------------------------


def _aggregate_standing(sub_standings: Sequence[str]) -> str:
    """Fail-closed precedence: FEILI > WEI > QUE > LI (empty -> WEI)."""
    if not sub_standings:
        return "WEI"
    s_set = set(sub_standings)
    if "FEILI" in s_set:
        return "FEILI"
    if "WEI" in s_set:
        return "WEI"
    if "QUE" in s_set:
        return "QUE"
    if s_set == {"LI"}:
        return "LI"
    return "WEI"


def _normalize_optional_binding_str(
    container: dict[str, Any],
    keys: Sequence[str],
) -> tuple[str | None, list[str]]:
    """Extract optional non-empty string binding across alias keys; flag bad types or conflicts."""
    values: dict[str, str] = {}
    errors: list[str] = []
    for key in keys:
        if key not in container or container[key] is None:
            continue
        raw = container[key]
        if not isinstance(raw, str):
            errors.append(f"{key}:not_str")
            continue
        norm = raw.strip()
        if not norm or norm == "unspecified":
            errors.append(f"{key}:empty_or_unspecified")
            continue
        values[key] = norm
    if errors:
        return None, errors
    unique_vals = set(values.values())
    if len(unique_vals) > 1:
        return None, [f"conflicting:{','.join(sorted(values.keys()))}"]
    if len(unique_vals) == 1:
        return next(iter(unique_vals)), []
    return None, []


def _receipt_matches_binding(
    rec: CheckedReceipt,
    *,
    expected_target: str | None = None,
    expected_claim_id: str | None = None,
) -> bool:
    """Check whether a CheckedReceipt binds to optional expected_target and/or claim_id."""
    if expected_target is not None:
        r_target = (rec.target or "").strip()
        if not r_target or r_target == "unspecified":
            return False
        if r_target != expected_target and not (
            "." in r_target and expected_target.startswith(r_target + ".")
        ):
            return False
    if expected_claim_id is not None:
        r_claim = (rec.claim_id or "").strip()
        if not r_claim or r_claim != expected_claim_id:
            return False
    return True


def _receipt_blocks_irreversible(rec: CheckedReceipt) -> bool:
    """Fail-closed check for blocks_irreversible_action metadata on receipts."""
    if not isinstance(rec.details, dict):
        return False
    if "blocks_irreversible_action" not in rec.details:
        return False
    return rec.details["blocks_irreversible_action"] is not False


def _evaluate_evidence_bundle(
    spec: dict[str, Any],
    root: Path,
) -> tuple[list[CheckedReceipt], list[str], dict[str, Any]]:
    """Load and validate evidence receipts with fail-closed integrity, blocking, and binding."""
    spec_target, target_errs = _normalize_optional_binding_str(
        spec, ("expected_target", "theorem_target")
    )
    spec_claim_id, claim_errs = _normalize_optional_binding_str(
        spec, ("expected_claim_id", "claim_id")
    )
    binding_errors = target_errs + claim_errs
    binding_requested = (
        spec_target is not None or spec_claim_id is not None or bool(binding_errors)
    )

    has_evidence_key = "evidence" in spec and spec["evidence"] is not None
    raw_evidence = spec.get("evidence")
    malformed_evidence = False
    paired_items: list[tuple[CheckedReceipt, Any]] = []
    invalid_item_count = 0

    if has_evidence_key:
        if not isinstance(raw_evidence, (list, tuple)):
            malformed_evidence = True
        elif len(raw_evidence) > 0:
            if all(isinstance(item, (str, dict)) for item in raw_evidence):
                loaded = load_receipts_from_bundle(raw_evidence, root)
                if len(loaded) == len(raw_evidence):
                    paired_items = list(zip(loaded, raw_evidence))
                else:
                    paired_items = [(rec, None) for rec in loaded]
            else:
                bundle_inputs: list[str | dict[str, Any]] = []
                bundle_indices: list[int] = []
                slots: list[tuple[CheckedReceipt, Any] | None] = [None] * len(raw_evidence)
                for idx, item in enumerate(raw_evidence):
                    if isinstance(item, CheckedReceipt):
                        slots[idx] = (item, None)
                    elif isinstance(item, (str, dict)):
                        bundle_indices.append(idx)
                        bundle_inputs.append(item)
                    else:
                        invalid_item_count += 1
                if bundle_inputs:
                    loaded_sub = load_receipts_from_bundle(bundle_inputs, root)
                    if len(loaded_sub) == len(bundle_indices):
                        for idx, rec, raw_item in zip(bundle_indices, loaded_sub, bundle_inputs):
                            slots[idx] = (rec, raw_item)
                    else:
                        for rec in loaded_sub:
                            paired_items.append((rec, None))
                for slot in slots:
                    if slot is not None:
                        paired_items.append(slot)

    receipts = [rec for rec, _ in paired_items]
    stale_ids: list[str] = []
    mismatched_ids: list[str] = []
    unverified_ids: list[str] = []
    blocked_ids: list[str] = []
    bound_ids: list[str] = []
    unbound_ids: list[str] = []
    receipt_outcomes: list[dict[str, Any]] = []
    evidence_standings: list[str] = []

    if malformed_evidence or invalid_item_count > 0:
        evidence_standings.append("WEI")
    if binding_errors:
        evidence_standings.append("WEI")

    named_adapters = frozenset({"tr2-l5-replay", "wen-bridges-ledger", "snow-crab-balance"})
    for rec, raw_item in paired_items:
        is_stale = bool(rec.stale)
        is_mismatched = bool(rec.mismatched)
        is_verified = bool(rec.verified)
        blocks_irrev = _receipt_blocks_irreversible(rec)

        if is_stale:
            stale_ids.append(rec.receipt_id)
        if is_mismatched:
            mismatched_ids.append(rec.receipt_id)
        if not is_verified:
            unverified_ids.append(rec.receipt_id)
        if blocks_irrev:
            blocked_ids.append(rec.receipt_id)

        item_bound = True
        item_binding_errors: list[str] = []
        if isinstance(raw_item, dict):
            item_target, item_t_errs = _normalize_optional_binding_str(
                raw_item, ("expected_target", "theorem_target")
            )
            if (
                item_target is None
                and not item_t_errs
                and raw_item.get("adapter") in named_adapters
                and "target" in raw_item
                and raw_item["target"] is not None
            ):
                item_target, item_t_errs = _normalize_optional_binding_str(raw_item, ("target",))
            item_claim_id, item_c_errs = _normalize_optional_binding_str(
                raw_item, ("expected_claim_id", "claim_id")
            )
            item_binding_errors = item_t_errs + item_c_errs
            if item_binding_errors:
                item_bound = False
            elif item_target is not None or item_claim_id is not None:
                item_bound = _receipt_matches_binding(
                    rec,
                    expected_target=item_target,
                    expected_claim_id=item_claim_id,
                )

        spec_bound = True
        if binding_errors:
            spec_bound = False
        elif spec_target is not None or spec_claim_id is not None:
            spec_bound = _receipt_matches_binding(
                rec,
                expected_target=spec_target,
                expected_claim_id=spec_claim_id,
            )

        is_bound = item_bound and spec_bound
        if is_bound:
            bound_ids.append(rec.receipt_id)
        else:
            unbound_ids.append(rec.receipt_id)

        # Fail-closed precedence:
        # 1. Integrity / freshness / verification gate (stale/mismatched/unverified never masked by FEILI/LI)
        # 2. Item-level binding failure
        # 3. blocks_irreversible_action=True metadata (forces non-LI blocking)
        # 4. Spec-level target/claim binding (unrelated valid receipts cannot certify/refute bound target)
        # 5. Verified standing (FEILI > QUE > LI; anything else -> WEI)
        eff_standing: str | None
        reason: str
        if is_stale or is_mismatched or not is_verified:
            eff_standing = "WEI"
            reasons: list[str] = []
            if is_stale:
                reasons.append("STALE")
            if is_mismatched:
                reasons.append("MISMATCHED")
            if not is_verified:
                reasons.append("NOT_VERIFIED")
            reason = "+".join(reasons)
        elif not item_bound:
            eff_standing = "WEI"
            reason = "ITEM_BINDING_MISMATCH"
        elif blocks_irrev:
            if rec.standing == "FEILI":
                eff_standing = "FEILI"
            elif rec.standing == "WEI":
                eff_standing = "WEI"
            else:
                eff_standing = "QUE"
            reason = "IRREVERSIBLE_ACTION_BLOCKED"
        elif not spec_bound:
            eff_standing = None
            reason = "UNBOUND_TO_SPEC_TARGET_OR_CLAIM"
        elif rec.standing == "FEILI":
            eff_standing = "FEILI"
            reason = "VERIFIED_FEILI"
        elif rec.standing == "QUE":
            eff_standing = "QUE"
            reason = "VERIFIED_QUE"
        elif rec.standing == "LI":
            eff_standing = "LI"
            reason = "VERIFIED_LI"
        else:
            eff_standing = "WEI"
            reason = f"NON_GROUNDING_STANDING:{rec.standing}"

        if eff_standing is not None:
            evidence_standings.append(eff_standing)
        receipt_outcomes.append(
            {
                "receipt_id": rec.receipt_id,
                "claim_id": rec.claim_id,
                "target": rec.target,
                "raw_standing": rec.standing,
                "effective_standing": eff_standing,
                "reason": reason,
                "verified": is_verified,
                "stale": is_stale,
                "mismatched": is_mismatched,
                "blocks_irreversible_action": blocks_irrev,
                "bound": is_bound,
                "item_binding_errors": item_binding_errors,
            }
        )

    missing_bound_evidence = False
    if binding_requested and not bound_ids:
        missing_bound_evidence = True
        evidence_standings.append("WEI")
    elif has_evidence_key and isinstance(raw_evidence, (list, tuple)) and len(raw_evidence) > 0 and not evidence_standings:
        evidence_standings.append("WEI")

    evidence_standing = _aggregate_standing(evidence_standings) if evidence_standings else None
    diagnostics = {
        "standing": evidence_standing,
        "expected_target": spec_target,
        "expected_claim_id": spec_claim_id,
        "binding_errors": binding_errors,
        "malformed_evidence": malformed_evidence,
        "invalid_item_count": invalid_item_count,
        "missing_bound_evidence": missing_bound_evidence,
        "irreversible_action_blocked": bool(blocked_ids),
        "has_stale_receipts": bool(stale_ids),
        "has_mismatched_receipts": bool(mismatched_ids),
        "has_unverified_receipts": bool(unverified_ids),
        "stale_receipt_ids": stale_ids,
        "mismatched_receipt_ids": mismatched_ids,
        "unverified_receipt_ids": unverified_ids,
        "blocked_receipt_ids": blocked_ids,
        "bound_receipt_ids": bound_ids,
        "unbound_receipt_ids": unbound_ids,
        "receipt_outcomes": receipt_outcomes,
    }
    return receipts, evidence_standings, diagnostics


def evaluate_shengsheng_boundary(
    spec: dict[str, Any],
    *,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Unified fail-closed Shengsheng Boundary v2.0 diagnostic entry point.

    Combines:
    - `compatibility_spec` -> `compute_persistent_compatibility`
    - `vortex_spec` -> `analyze_write_closure_vortex`
    - `stopping_spec` -> `solve_uniform_stopping`
    - `voluntary_repair_spec` -> `evaluate_voluntary_repair`
    - `check_mir_rri_2` -> `verify_mir_rri_2_honest_defeat`
    - `evidence` -> `load_receipts_from_bundle`

    Enforces `NEVER_CERTIFIED_BY_FINITE_LOGS` and `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`.
    """
    if not isinstance(spec, dict):
        raise ValueError("spec must be a dict")

    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    receipts, evidence_standings, evidence_diagnostics = _evaluate_evidence_bundle(spec, root)
    sub_standings: list[str] = list(evidence_standings)

    malformed_sub_specs: list[str] = []
    if evidence_diagnostics["malformed_evidence"]:
        malformed_sub_specs.append("evidence")
    for key in ("compatibility_spec", "vortex_spec", "stopping_spec", "voluntary_repair_spec"):
        if key in spec and spec[key] is not None and not isinstance(spec[key], dict):
            malformed_sub_specs.append(key)
            sub_standings.append("WEI")

    compat_res: dict[str, Any] | None = None
    if isinstance(spec.get("compatibility_spec"), dict):
        compat_kwargs = dict(spec["compatibility_spec"])
        if (
            "allow_discharged_sink_self_loop" in spec
            and "allow_discharged_sink_self_loop" not in compat_kwargs
        ):
            compat_kwargs["allow_discharged_sink_self_loop"] = spec[
                "allow_discharged_sink_self_loop"
            ]
        compat_res = compute_persistent_compatibility(**compat_kwargs)
        sub_standings.append(compat_res["standing"])

    vortex_res: dict[str, Any] | None = None
    if isinstance(spec.get("vortex_spec"), dict):
        vortex_res = analyze_write_closure_vortex(**spec["vortex_spec"])
        sub_standings.append(vortex_res["standing"])

    stopping_res: dict[str, Any] | None = None
    if isinstance(spec.get("stopping_spec"), dict):
        stopping_res = solve_uniform_stopping(**spec["stopping_spec"])
        sub_standings.append(stopping_res["standing"])

    repair_res: dict[str, Any] | None = None
    if isinstance(spec.get("voluntary_repair_spec"), dict):
        repair_res = evaluate_voluntary_repair(**spec["voluntary_repair_spec"])
        sub_standings.append(repair_res["standing"])

    mir_rri_2_res: dict[str, Any] | None = None
    if spec.get("check_mir_rri_2"):
        mir_rri_2_res = verify_mir_rri_2_honest_defeat(root)
        # Keep MIR-RRI-2 integrity drift as FEILI, while honest defeat itself is reported explicitly
        if not mir_rri_2_res["honest_defeat_preserved"]:
            sub_standings.append("FEILI")
        elif spec.get("include_mir_rri_2_in_standing", True):
            sub_standings.append(mir_rri_2_res["standing"])

    # Cross-half structural coupling diagnostics (per Unifier seams):
    cross_half_notes: list[str] = []
    if compat_res is not None and vortex_res is not None:
        if vortex_res.get("vortex_from_unlocked_start") and compat_res.get("standing") == "LI":
            cross_half_notes.append(
                "VORTEX_VS_W_R_GAP: unlocked-start WriteClosure vortex active; verify guarded channel capacity is part of H."
            )
    if compat_res is not None and stopping_res is not None:
        if compat_res.get("v_obs_minus_w_r") and stopping_res.get("standing") == "LI":
            cross_half_notes.append(
                "COARSE_OBSERVATION_CAP: V^obs \\ W_R non-empty corresponds to information-limited k*(w) < r(w)."
            )

    overall_standing = _aggregate_standing(sub_standings)
    return {
        "claim": str(spec.get("claim") or ""),
        "owner": str(spec.get("owner") or "unassigned_human_owner"),
        "standing": overall_standing,
        "standing_label_zh": _standing_zh(overall_standing),
        "sub_standings": {
            "persistent_compatibility": compat_res["standing"] if compat_res else None,
            "write_closure_vortex": vortex_res["standing"] if vortex_res else None,
            "uniform_stopping": stopping_res["standing"] if stopping_res else None,
            "voluntary_repair": repair_res["standing"] if repair_res else None,
            "mir_rri_2": mir_rri_2_res["standing"] if mir_rri_2_res else None,
            "evidence": evidence_diagnostics["standing"],
        },
        "persistent_compatibility": compat_res,
        "write_closure_vortex": vortex_res,
        "uniform_stopping": stopping_res,
        "voluntary_repair": repair_res,
        "mir_rri_2": mir_rri_2_res,
        "receipts": [r.to_dict() for r in receipts],
        "evidence_diagnostics": evidence_diagnostics,
        "irreversible_action_blocked": evidence_diagnostics["irreversible_action_blocked"],
        "malformed_sub_specs": malformed_sub_specs,
        "cross_half_notes": cross_half_notes,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "standing_legend": STANDING_LABELS_ZH,
    }


def render_shengsheng_card(result: dict[str, Any]) -> str:
    """Format a compact diagnostic card for Shengsheng Boundary evaluation."""
    compat = result.get("persistent_compatibility") or {}
    vortex = result.get("write_closure_vortex") or {}
    stop = result.get("uniform_stopping") or {}
    rep = result.get("voluntary_repair") or {}
    rri2 = result.get("mir_rri_2") or {}

    lines = [
        f"[生生边界 · Shengsheng Thermometer] standing={result['standing']} ({result['standing_label_zh']})",
        f"宣称/Claim   : {result.get('claim', '')} | Owner (愿): {result.get('owner', '')}",
        (
            f"持久兼容/W_R : {compat.get('status', 'NOT_RUN')} "
            f"(V^obs={len(compat.get('v_obs_cells', ()))}, W_R={len(compat.get('w_r_cells', ()))}, "
            f"perpetual_wait={compat.get('perpetual_wait_detected', False)})"
        ),
        (
            f"因果漩涡/Cut : {vortex.get('status', 'NOT_RUN')} "
            f"(unlocked_vortex={vortex.get('vortex_from_unlocked_start', False)}, "
            f"all_shielded={vortex.get('all_anchors_shielded', False)})"
        ),
        (
            f"均匀停时/Stop: {stop.get('status', 'NOT_RUN')} "
            f"(k*={stop.get('k_star')}, s*={stop.get('s_star')})"
        ),
        (
            f"自愿拓界/B_n : {rep.get('status', 'NOT_RUN')} | "
            f"MIR-RRI-2: {rri2.get('status', 'NOT_RUN')}"
        ),
        f"守界/Firewall: 验⊭ {result['overall_certification']} | 独⊭ {result['normative_stance']}",
    ]
    return "\n".join(lines)
