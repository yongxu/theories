"""Persistent compatibility W_R, V^obs, freedom tower F_k^obs, and H_b^due deadlines.

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math
"""

from __future__ import annotations

from collections import deque
from typing import Any, Callable, Sequence

from ._shengsheng_common import (
    _cell_key_str,
    _cell_sort_key,
    _cell_to_jsonable,
    _check_obligation_edges,
    _collect_state_obligations,
    _evaluate_h_due_for_state,
    _require_nonneg_int,
    _require_strict_bool,
    _resolve_facade_attr,
    _standing_zh,
)


def _compat_fail(status: str, standing: str = "WEI", **extra: Any) -> dict[str, Any]:
    out: dict[str, Any] = {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
        "v_obs_cells": [],
        "w_r_cells": [],
        "v_obs_minus_w_r": [],
        "h_due_violations": [],
        "perpetual_wait_detected": False,
    }
    out.update(extra)
    return out


def _parse_cells_mapping(
    cells: dict[Any, Sequence[str]] | Sequence[dict[str, Any]] | None,
    rows: Sequence[dict[str, Any]] | None,
    observe_keys: Sequence[str] | str | None,
    state_key: str,
) -> tuple[dict[Any, set[str]], dict[str, Any] | None]:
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
            items = cells.items()
        else:
            incomplete_rows += sum(
                1
                for item in cells
                if not isinstance(item, dict)
                or item.get("cell_id") is None
                or item.get("states") is None
            )
            items = (
                (item.get("cell_id"), item.get("states"))
                for item in cells
                if isinstance(item, dict)
            )
        for c_key, st_seq in items:
            if c_key is None or st_seq is None:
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
        return {}, _compat_fail("UNMAPPED_YET", incomplete_rows=0)

    if incomplete_rows > 0:
        return {}, _compat_fail("INCOMPLETE_OBSERVATION_OR_STATE", incomplete_rows=incomplete_rows)
    if not cell_states:
        return {}, _compat_fail("UNMAPPED_YET", incomplete_rows=0)
    return cell_states, None


def _validate_transition_system(
    all_states: set[str],
    state_to_cells: dict[str, list[Any]],
    hard_floor_by_state: dict[str, bool],
    actions_by_state: dict[str, Sequence[str]],
    transitions: dict[tuple[str, str], Sequence[str]],
) -> dict[str, Any] | None:
    for st in sorted(all_states):
        if st not in hard_floor_by_state or hard_floor_by_state[st] is None:
            return _compat_fail("INCOMPLETE_HARD_FLOOR", missing_state=st)
        _require_strict_bool(hard_floor_by_state[st], f"hard_floor_by_state[{st}]")
        if st not in actions_by_state or actions_by_state[st] is None:
            return _compat_fail("INCOMPLETE_ACTIONS", missing_state=st)
        for act in actions_by_state[st]:
            if (st, act) not in transitions or transitions[(st, act)] is None:
                return _compat_fail("INCOMPLETE_TRANSITIONS", missing_edge=[st, act])
            succs = list(transitions[(st, act)])
            if not succs:
                return _compat_fail("EMPTY_TRANSITION_SUCCESSORS", edge=[st, act])
            for nxt in succs:
                if nxt is None or str(nxt) not in state_to_cells:
                    return _compat_fail(
                        "UNMAPPED_TRANSITION_SUCCESSOR", edge=[st, act], successor=nxt
                    )
    return None


def _trace_candidate_reachable_state_checks(
    *,
    all_states: set[str],
    sorted_cells: list[Any],
    cell_states: dict[Any, set[str]],
    cell_members: dict[Any, list[str]],
    state_to_cells: dict[str, list[Any]],
    initial_cells_list: list[Any] | None,
    candidate_policy_by_cell: dict[Any, str] | None,
    actions_by_state: dict[str, Sequence[str]],
    transitions: dict[tuple[str, str], Sequence[str]],
    h_eff_by_state: dict[str, bool],
    perpetual_wait_edges: set[tuple[str, str]],
    invalid_obligation_edges: set[tuple[str, str]],
) -> tuple[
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
            st_m for c in target_c_list if c in cell_states for st_m in cell_members[c]
        }
        h_eff_all = [
            {"state": st_m, "reason": "CANDIDATE_POLICY_REACHES_H_OR_DUE_FAILURE"}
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
                    {
                        "state": st_m,
                        "action": chosen_a,
                        "reason": "INVALID_OBLIGATION_TRANSITION",
                    }
                )
            for nxt_m in transitions[(st_m, chosen_a)]:
                for nxt_c in state_to_cells[str(nxt_m)]:
                    if nxt_c not in vis:
                        vis.add(nxt_c)
                        q.append(nxt_c)
    return r_states, disabled_viols, perp_viols, reset_viols, h_eff_viols


def _collect_required_rights(
    *,
    sorted_cells: list[Any],
    cell_members: dict[Any, list[str]],
    required_rights_by_cell: dict[Any, Sequence[str]] | None,
    required_rights_by_state: dict[str, Sequence[str]] | None,
    v_obs_cells_json: list[Any],
    h_due_violations: list[dict[str, Any]],
    discharged_sink_self_loops: list[dict[str, Any]],
    established_feili_fn: Callable[[], dict[str, Any] | None],
) -> tuple[dict[Any, set[str]] | None, dict[str, Any] | None]:
    required_rights: dict[Any, set[str]] = {}

    def _check_vals(vals: Sequence[str] | None, **where: Any) -> dict[str, Any] | None:
        if vals is None or any(v is None for v in vals):
            return established_feili_fn() or _compat_fail(
                "INCOMPLETE_REQUIRED_RIGHTS",
                v_obs_cells=v_obs_cells_json,
                h_due_violations=h_due_violations,
                discharged_sink_self_loops=discharged_sink_self_loops,
                **where,
            )
        if any(not isinstance(v, str) for v in vals):
            return established_feili_fn() or _compat_fail(
                "INVALID_RIGHT_TYPE",
                v_obs_cells=v_obs_cells_json,
                h_due_violations=h_due_violations,
                discharged_sink_self_loops=discharged_sink_self_loops,
                **where,
            )
        return None

    for c in sorted_cells:
        r_set: set[str] = set()
        if required_rights_by_cell is not None and c in required_rights_by_cell:
            vals = required_rights_by_cell[c]
            err = _check_vals(vals, cell=_cell_to_jsonable(c))
            if err is not None:
                return None, err
            r_set.update(vals)
        if required_rights_by_state is not None:
            for st in cell_members[c]:
                if st in required_rights_by_state:
                    vals_s = required_rights_by_state[st]
                    err = _check_vals(vals_s, state=st)
                    if err is not None:
                        return None, err
                    r_set.update(vals_s)
        required_rights[c] = r_set
    return required_rights, None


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
    """Compute monotone greatest fixed points `V^obs` and `W_R` over finite cells."""
    _require_strict_bool(allow_discharged_sink_self_loop, "allow_discharged_sink_self_loop")
    if rights_source == "F_obs":
        return _compat_fail(
            "CIRCULAR_RIGHTS_ANCHOR",
            standing="FEILI",
            reason=(
                "Required rights R must come from an independent reference, "
                "not F_obs (circular anchor)."
            ),
        )

    cell_states, parse_err = _parse_cells_mapping(cells, rows, observe_keys, state_key)
    if parse_err is not None:
        return parse_err
    if hard_floor_by_state is None or actions_by_state is None or transitions is None:
        return _compat_fail("INCOMPLETE_TRANSITION_SPEC", incomplete_rows=0)

    sorted_cells = sorted(cell_states.keys(), key=_cell_sort_key)
    cell_members: dict[Any, list[str]] = {c: sorted(cell_states[c]) for c in sorted_cells}
    state_to_cells: dict[str, list[Any]] = {}
    all_states: set[str] = set()
    for c in sorted_cells:
        for st in cell_members[c]:
            all_states.add(st)
            state_to_cells.setdefault(st, []).append(c)

    trans_err = _validate_transition_system(
        all_states, state_to_cells, hard_floor_by_state, actions_by_state, transitions
    )
    if trans_err is not None:
        return trans_err

    initial_cells_list = list(initial_cells) if initial_cells is not None else None
    if initial_cells_list is not None and len(initial_cells_list) == 0:
        return _compat_fail("EMPTY_TARGET_CELLS")

    h_eff_by_state: dict[str, bool] = {st: bool(hard_floor_by_state[st]) for st in all_states}
    h_due_violations: list[dict[str, Any]] = []
    deadline_reset_violations: list[dict[str, Any]] = []
    discharged_sink_self_loops: list[dict[str, Any]] = []
    perpetual_wait_edges: set[tuple[str, str]] = set()
    invalid_obligation_edges: set[tuple[str, str]] = set()
    perpetual_wait_details: list[dict[str, Any]] = []
    naive_can_restore_trapped_states: list[str] = []

    phase2_incomplete_result: dict[str, Any] | None = None
    if obligations_by_state is not None:
        ob_info = _collect_state_obligations(
            all_states=all_states,
            obligations_by_state=obligations_by_state,
            clock_by_state=clock_by_state,
            h_eff_by_state=h_eff_by_state,
            h_due_violations=h_due_violations,
        )
        _check_obligation_edges(
            all_states=all_states,
            actions_by_state=actions_by_state,
            transitions=transitions,
            allow_discharged_sink_self_loop=allow_discharged_sink_self_loop,
            ob_info=ob_info,
            deadline_reset_violations=deadline_reset_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_edges=perpetual_wait_edges,
            invalid_obligation_edges=invalid_obligation_edges,
            perpetual_wait_details=perpetual_wait_details,
            naive_can_restore_trapped_states=naive_can_restore_trapped_states,
        )
        miss_clk = ob_info["missing_clock_state"]
        inc_ob = ob_info["incomplete_obligation_state"]
        ob_key_err = ob_info["ob_key_err"]
        if miss_clk is not None or inc_ob is not None or ob_key_err is not None:
            cand_reach, dis_v, perp_v, reset_v, h_eff_v = (
                _trace_candidate_reachable_state_checks(
                    all_states=all_states,
                    sorted_cells=sorted_cells,
                    cell_states=cell_states,
                    cell_members=cell_members,
                    state_to_cells=state_to_cells,
                    initial_cells_list=initial_cells_list,
                    candidate_policy_by_cell=candidate_policy_by_cell,
                    actions_by_state=actions_by_state,
                    transitions=transitions,
                    h_eff_by_state=h_eff_by_state,
                    perpetual_wait_edges=perpetual_wait_edges,
                    invalid_obligation_edges=invalid_obligation_edges,
                )
            )
            reachable_h_due = [v for v in h_due_violations if v.get("state") in cand_reach]
            eff_perp = bool(perp_v) or (
                candidate_policy_by_cell is None and bool(perpetual_wait_edges)
            )
            eff_reset = (
                reset_v if candidate_policy_by_cell is not None else deadline_reset_violations
            )
            eff_cand_viols = dis_v + perp_v + h_eff_v
            if eff_perp:
                return _compat_fail(
                    "PERPETUAL_WAIT_DEPRIVATION",
                    standing="FEILI",
                    h_due_violations=h_due_violations,
                    deadline_reset_violations=deadline_reset_violations,
                    discharged_sink_self_loops=discharged_sink_self_loops,
                    perpetual_wait_detected=True,
                    perpetual_wait_details=perpetual_wait_details,
                    candidate_policy_violations=eff_cand_viols,
                )
            if reachable_h_due or eff_reset:
                return _compat_fail(
                    "OBLIGATION_DEADLINE_VIOLATED",
                    standing="FEILI",
                    state=miss_clk or inc_ob,
                    missing_clock_state=miss_clk,
                    incomplete_obligation_state=inc_ob,
                    h_due_violations=h_due_violations,
                    deadline_reset_violations=deadline_reset_violations,
                    discharged_sink_self_loops=discharged_sink_self_loops,
                )
            if eff_cand_viols:
                return _compat_fail(
                    (
                        "NOT_IN_VIABILITY_KERNEL_V_OBS"
                        if candidate_policy_by_cell is None
                        else "CANDIDATE_POLICY_VIOLATION"
                    ),
                    standing="FEILI",
                    h_due_violations=h_due_violations,
                    deadline_reset_violations=deadline_reset_violations,
                    candidate_policy_violations=(
                        [] if candidate_policy_by_cell is None else eff_cand_viols
                    ),
                    discharged_sink_self_loops=discharged_sink_self_loops,
                )
            if miss_clk is not None:
                phase2_incomplete_result = _compat_fail(
                    "INCOMPLETE_CLOCK_FOR_OBLIGATIONS",
                    missing_state=miss_clk,
                    h_due_violations=h_due_violations,
                    discharged_sink_self_loops=discharged_sink_self_loops,
                )
            elif inc_ob is not None:
                phase2_incomplete_result = _compat_fail(
                    "INCOMPLETE_OBLIGATION_RECORD",
                    state=inc_ob,
                    h_due_violations=h_due_violations,
                    discharged_sink_self_loops=discharged_sink_self_loops,
                )
            else:
                ob_key_err.setdefault("v_obs_cells", [])
                ob_key_err.setdefault("w_r_cells", [])
                ob_key_err.setdefault("v_obs_minus_w_r", [])
                ob_key_err.setdefault("h_due_violations", h_due_violations)
                ob_key_err.setdefault("discharged_sink_self_loops", discharged_sink_self_loops)
                ob_key_err.setdefault("perpetual_wait_detected", False)
                phase2_incomplete_result = ob_key_err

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

    candidate_policy_violations: list[dict[str, Any]] = []
    candidate_traversed_reset_edges: list[dict[str, Any]] = []
    missing_candidate_cells: list[Any] = []
    reachable_candidate_choices: list[tuple[Any, str]] = []
    reachable_candidate_states: set[str] = set()
    if candidate_policy_by_cell is not None:
        unknown_cand = [k for k in candidate_policy_by_cell if k not in cell_states]
        seed_cells = (
            list(initial_cells_list) if initial_cells_list is not None else list(sorted_cells)
        )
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
                        {
                            "state": st,
                            "action": chosen,
                            "reason": "INVALID_OBLIGATION_TRANSITION",
                        }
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
    target_cells_pre = (
        list(initial_cells_list) if initial_cells_list is not None else sorted_cells
    )
    no_cand_target_h_eff_fail = candidate_policy_by_cell is None and any(
        not h_eff_by_state[st]
        for c in target_cells_pre
        if c in cell_states
        for st in cell_members[c]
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
        return _compat_fail(
            feili_status,
            standing="FEILI",
            h_due_violations=h_due_violations,
            deadline_reset_violations=deadline_reset_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_detected=pre_gfp_perpetual_wait,
            perpetual_wait_details=perpetual_wait_details,
            candidate_policy_violations=candidate_policy_violations,
        )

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

    v_obs_cells_json = [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set]

    def _established_feili_with_v_obs(
        w_cells_list: list[Any] | None = None,
    ) -> dict[str, Any] | None:
        v_minus_w_list = (
            [_cell_to_jsonable(c) for c in sorted_cells if c in v_obs_set and c not in w_r_set]
            if w_cells_list is not None
            else []
        )
        feili_early = _established_feili_before_gfp()
        if feili_early is not None:
            feili_early["v_obs_cells"] = v_obs_cells_json
            if w_cells_list is not None:
                feili_early["w_r_cells"] = w_cells_list
                feili_early["v_obs_minus_w_r"] = v_minus_w_list
            return feili_early
        targets_in_v_post = all(
            c in v_obs_set for c in target_cells_pre if c in cell_states
        )
        if candidate_policy_violations or not targets_in_v_post:
            return _compat_fail(
                (
                    "CANDIDATE_POLICY_VIOLATION"
                    if candidate_policy_violations
                    else "NOT_IN_VIABILITY_KERNEL_V_OBS"
                ),
                standing="FEILI",
                v_obs_cells=v_obs_cells_json,
                w_r_cells=w_cells_list if w_cells_list is not None else [],
                v_obs_minus_w_r=v_minus_w_list,
                h_due_violations=h_due_violations,
                deadline_reset_violations=deadline_reset_violations,
                discharged_sink_self_loops=discharged_sink_self_loops,
                perpetual_wait_detected=pre_gfp_perpetual_wait,
                perpetual_wait_details=perpetual_wait_details,
                candidate_policy_violations=candidate_policy_violations,
            )
        return None

    if phase2_incomplete_result is not None:
        feili_v = _established_feili_with_v_obs()
        if feili_v is not None:
            return feili_v
        phase2_incomplete_result["v_obs_cells"] = v_obs_cells_json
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
    required_rights, rights_err = _collect_required_rights(
        sorted_cells=sorted_cells,
        cell_members=cell_members,
        required_rights_by_cell=required_rights_by_cell,
        required_rights_by_state=required_rights_by_state,
        v_obs_cells_json=v_obs_cells_json,
        h_due_violations=h_due_violations,
        discharged_sink_self_loops=discharged_sink_self_loops,
        established_feili_fn=_established_feili_with_v_obs,
    )
    if rights_err is not None or required_rights is None:
        return rights_err or _compat_fail("INCOMPLETE_REQUIRED_RIGHTS")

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
        for c, chosen in sorted(
            seen_cand_pairs, key=lambda item: (_cell_sort_key(item[0]), item[1])
        ):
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

    w_r_cells_json = [_cell_to_jsonable(c) for c in sorted_cells if c in w_r_set]

    def _established_feili_after_gfp() -> dict[str, Any] | None:
        return _established_feili_with_v_obs(w_r_cells_json)

    freedom_tower: dict[str, Any] | None = None
    if ordinary_actions_by_state is not None or freedom_depth is not None:
        if ordinary_actions_by_state is not None:
            for st in sorted(all_states):
                if st not in ordinary_actions_by_state or ordinary_actions_by_state[st] is None:
                    feili_post = _established_feili_after_gfp()
                    if feili_post is not None:
                        return feili_post
                    return _compat_fail(
                        "INCOMPLETE_ORDINARY_ACTIONS",
                        missing_state=st,
                        v_obs_cells=v_obs_cells_json,
                        w_r_cells=w_r_cells_json,
                        h_due_violations=h_due_violations,
                        discharged_sink_self_loops=discharged_sink_self_loops,
                        perpetual_wait_detected=pre_gfp_perpetual_wait,
                    )
        depth = (
            0 if freedom_depth is None else _require_nonneg_int(freedom_depth, "freedom_depth")
        )
        ordinary_menu: dict[Any, set[str]] = {}
        for c in sorted_cells:
            o_c: set[str] = set()
            for st in cell_members[c]:
                src = (
                    ordinary_actions_by_state
                    if ordinary_actions_by_state is not None
                    else actions_by_state
                )
                o_c.update(src[st])
            ordinary_menu[c] = o_c
        layers: list[list[Any]] = []
        f_curr: set[Any] = set(v_obs_set)
        layers.append([_cell_to_jsonable(c) for c in sorted_cells if c in f_curr])
        for _ in range(depth):
            f_curr = {
                c for c in v_obs_set if ordinary_menu[c].issubset(set(k_operator(f_curr, c)))
            }
            layers.append([_cell_to_jsonable(c) for c in sorted_cells if c in f_curr])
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
        return _compat_fail(
            "UNMAPPED_INITIAL_CELLS",
            unknown_cells=[_cell_to_jsonable(c) for c in unknown_targets],
            v_obs_cells=v_obs_cells_json,
            w_r_cells=w_r_cells_json,
            v_obs_minus_w_r=v_obs_minus_w_r,
            h_due_violations=h_due_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_detected=perpetual_wait_detected,
        )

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
        return _compat_fail(
            "UNMAPPED_REQUIRED_RIGHTS_CELLS",
            unknown_cells=[_cell_to_jsonable(k) for k in unknown_r_cells],
            v_obs_cells=v_obs_cells_json,
            w_r_cells=w_r_cells_json,
            v_obs_minus_w_r=v_obs_minus_w_r,
            h_due_violations=h_due_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_detected=perpetual_wait_detected,
        )
    elif unknown_r_states:
        return _compat_fail(
            "UNMAPPED_REQUIRED_RIGHTS_STATES",
            unknown_states=sorted(unknown_r_states),
            v_obs_cells=v_obs_cells_json,
            w_r_cells=w_r_cells_json,
            v_obs_minus_w_r=v_obs_minus_w_r,
            h_due_violations=h_due_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_detected=perpetual_wait_detected,
        )
    elif unknown_cand:
        return _compat_fail(
            "UNMAPPED_CANDIDATE_POLICY_CELLS",
            unknown_cells=[_cell_to_jsonable(c) for c in unknown_cand],
            v_obs_cells=v_obs_cells_json,
            w_r_cells=w_r_cells_json,
            v_obs_minus_w_r=v_obs_minus_w_r,
            h_due_violations=h_due_violations,
            discharged_sink_self_loops=discharged_sink_self_loops,
            perpetual_wait_detected=perpetual_wait_detected,
        )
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
        "v_obs_cells": v_obs_cells_json,
        "w_r_cells": w_r_cells_json,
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


def _compute_persistent_compatibility_patch_safe(**kwargs: Any) -> dict[str, Any]:
    fn = _resolve_facade_attr("compute_persistent_compatibility", compute_persistent_compatibility)
    return fn(**kwargs)
