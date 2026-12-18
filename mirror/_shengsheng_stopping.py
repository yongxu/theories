"""Fair matched stopping theorem (uniformStoppingIff) and voluntary repair B_n(X).

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math
"""

from __future__ import annotations

from typing import Any, Sequence

from ._shengsheng_common import (
    _cell_sort_key,
    _cell_to_jsonable,
    _require_nonneg_int,
    _require_strict_bool,
    _standing_zh,
)
from ._shengsheng_compat import _compute_persistent_compatibility_patch_safe


def _stop_fail(status: str, standing: str = "WEI", **extra: Any) -> dict[str, Any]:
    out: dict[str, Any] = {
        "status": status,
        "standing": standing,
        "standing_label_zh": _standing_zh(standing),
    }
    out.update(extra)
    return out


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
            if policy_table[n][repr(hist_map[w][n])] == "stop":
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


def _build_stopping_hist_map(
    world_list: list[str],
    h_src: dict[str, Sequence[Any]] | None,
    s_src: dict[str, Sequence[Any]] | None,
) -> tuple[dict[str, list[Any]] | None, dict[str, Any] | None]:
    out: dict[str, list[Any]] = {}
    if h_src is not None:
        for w in world_list:
            if w not in h_src or h_src[w] is None:
                return None, _stop_fail("INCOMPLETE_HISTORIES", missing_world=w)
            seq = list(h_src[w])
            if any(x is None for x in seq):
                return None, _stop_fail("INCOMPLETE_HISTORY_ENTRY", world=w)
            out[w] = seq
        return out, None
    if s_src is not None:
        for w in world_list:
            if w not in s_src or s_src[w] is None:
                return None, _stop_fail("INCOMPLETE_STEP_OBSERVATIONS", missing_world=w)
            seq = list(s_src[w])
            if any(x is None for x in seq):
                return None, _stop_fail("INCOMPLETE_STEP_OBSERVATION_ENTRY", world=w)
            out[w] = [tuple(seq[: i + 1]) for i in range(len(seq))]
        return out, None
    return None, _stop_fail("MISSING_OBSERVATION_HISTORIES")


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
    """Check `uniformStoppingIff`, `k*(w)`, conservation slack `s*(w)`, and `k_0* - k_d*`."""
    if worlds is None:
        if breeders_by_world is not None:
            world_list = sorted(str(w) for w in breeders_by_world.keys())
        elif max_safe_by_world is not None:
            world_list = sorted(str(w) for w in max_safe_by_world.keys())
        else:
            return _stop_fail("UNMAPPED_WORLDS")
    else:
        if any(w is None for w in worlds):
            return _stop_fail("INCOMPLETE_WORLDS")
        world_list = sorted({str(w) for w in worlds})

    if not world_list:
        return _stop_fail("UNMAPPED_WORLDS")

    floor_i = _require_nonneg_int(healthy_floor, "healthy_floor")
    cost_i = _require_nonneg_int(stop_cost, "stop_cost")
    reserve_overhead = floor_i + cost_i

    r_map: dict[str, int] = {}
    cap_map: dict[str, int] = {}
    b_map: dict[str, int] = {}

    if breeders_by_world is not None:
        h_lim = (
            None
            if season_horizon is None
            else _require_nonneg_int(season_horizon, "season_horizon")
        )
        for w in world_list:
            if w not in breeders_by_world or breeders_by_world[w] is None:
                return _stop_fail("INCOMPLETE_BREEDERS", missing_world=w)
            b_val = _require_nonneg_int(breeders_by_world[w], f"breeders[{w}]")
            if b_val < reserve_overhead:
                return _stop_fail(
                    "BELOW_CONSERVATION_FLOOR",
                    standing="FEILI",
                    world=w,
                    breeders=b_val,
                    required_overhead=reserve_overhead,
                )
            b_map[w] = b_val
            cap_val = b_val - reserve_overhead
            cap_map[w] = cap_val
            if max_safe_by_world is not None and w in max_safe_by_world:
                if max_safe_by_world[w] is None:
                    return _stop_fail("INCOMPLETE_MAX_SAFE", missing_world=w)
                r_val = _require_nonneg_int(max_safe_by_world[w], f"max_safe[{w}]")
                if r_val > cap_val or (h_lim is not None and r_val > h_lim):
                    return _stop_fail(
                        "MAX_SAFE_EXCEEDS_CONSERVATION_FLOOR",
                        standing="FEILI",
                        world=w,
                        max_safe=r_val,
                        capacity=cap_val,
                        season_horizon=h_lim,
                    )
                r_map[w] = r_val
            else:
                r_map[w] = min(cap_val, h_lim) if h_lim is not None else cap_val
    elif max_safe_by_world is not None:
        for w in world_list:
            if w not in max_safe_by_world or max_safe_by_world[w] is None:
                return _stop_fail("INCOMPLETE_MAX_SAFE", missing_world=w)
            r_val = _require_nonneg_int(max_safe_by_world[w], f"max_safe[{w}]")
            r_map[w] = r_val
            cap_map[w] = r_val
    else:
        return _stop_fail("INCOMPLETE_STOPPING_BOUNDS")

    l_map: dict[str, int] = {}
    for w in world_list:
        if lower_bounds_by_world is not None and w in lower_bounds_by_world:
            if lower_bounds_by_world[w] is None:
                return _stop_fail("INCOMPLETE_LOWER_BOUNDS", missing_world=w)
            l_map[w] = _require_nonneg_int(lower_bounds_by_world[w], f"lower_bound[{w}]")
        else:
            l_map[w] = 0

    primary_h, err = _build_stopping_hist_map(
        world_list, histories_by_world, step_observations_by_world
    )
    if primary_h is None and (
        fine_histories_by_world is not None or fine_step_observations_by_world is not None
    ):
        primary_h, err = _build_stopping_hist_map(
            world_list, fine_histories_by_world, fine_step_observations_by_world
        )
    if primary_h is None:
        return err or {"status": "MISSING_OBSERVATION_HISTORIES", "standing": "WEI"}

    primary_res = _solve_single_stopping_regime(world_list, r_map, primary_h, l_map, cap_map)
    if primary_res["standing"] == "WEI":
        primary_res["standing_label_zh"] = _standing_zh("WEI")
        return primary_res

    coarse_fine_comparison: dict[str, Any] | None = None
    if (
        coarse_histories_by_world is not None or coarse_step_observations_by_world is not None
    ) and (
        fine_histories_by_world is not None or fine_step_observations_by_world is not None
    ):
        coarse_h, err_c = _build_stopping_hist_map(
            world_list, coarse_histories_by_world, coarse_step_observations_by_world
        )
        fine_h, err_f = _build_stopping_hist_map(
            world_list, fine_histories_by_world, fine_step_observations_by_world
        )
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
            coarse_fine_comparison = {
                "coarse": coarse_res,
                "fine": fine_res,
                "delta_k_fine_minus_coarse": delta_k,
                "delta_s_coarse_minus_fine": delta_s,
                "conservation_identity_holds": all(
                    delta_k[w] == delta_s[w] for w in world_list
                ),
            }

    voluntary_report: dict[str, Any] | None = None
    if voluntary_choices_by_world is not None and primary_res.get("perfect_recall_valid"):
        k_star_map = primary_res["k_star"]
        c_map: dict[str, int] = {}
        preserved_slack: dict[str, int] = {}
        invalid_worlds: list[dict[str, Any]] = []
        consistency_conflicts: list[dict[str, Any]] = []
        for w in world_list:
            if w not in voluntary_choices_by_world or voluntary_choices_by_world[w] is None:
                return _stop_fail("INCOMPLETE_VOLUNTARY_CHOICE", missing_world=w)
            c_w = _require_nonneg_int(voluntary_choices_by_world[w], f"voluntary_choice[{w}]")
            c_map[w] = c_w
            if c_w > r_map[w] or c_w > k_star_map[w]:
                invalid_worlds.append(
                    {"world": w, "choice": c_w, "r": r_map[w], "k_star": k_star_map[w]}
                )
            preserved_slack[w] = cap_map[w] - c_w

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
            "observation_consistent_policy": (
                len(consistency_conflicts) == 0 and vol_policy_realizes
            ),
            "realizable_by_single_policy": valid_choices,
            "choices_by_world": c_map,
            "preserved_slack_by_world": preserved_slack,
            "invalid_worlds": invalid_worlds,
            "consistency_conflicts": consistency_conflicts,
        }

    robustness_report: dict[str, Any] | None = None
    if shock_d is not None or shocked_max_safe_by_world is not None:
        r_d_map: dict[str, int] = {}
        cap_d_map: dict[str, int] = {}
        if shocked_max_safe_by_world is not None:
            for w in world_list:
                if w not in shocked_max_safe_by_world or shocked_max_safe_by_world[w] is None:
                    return _stop_fail("INCOMPLETE_SHOCKED_MAX_SAFE", missing_world=w)
                r_d_val = _require_nonneg_int(
                    shocked_max_safe_by_world[w], f"shocked_max_safe[{w}]"
                )
                if r_d_val > r_map[w]:
                    return _stop_fail(
                        "SHOCKED_MAX_SAFE_EXCEEDS_UNSHOCKED",
                        standing="FEILI",
                        world=w,
                        shocked_max_safe=r_d_val,
                        unshocked_max_safe=r_map[w],
                    )
                r_d_map[w] = r_d_val
                cap_d_map[w] = r_d_val
        else:
            d_val = _require_nonneg_int(shock_d, "shock_d")
            if not b_map:
                return _stop_fail("BREEDERS_REQUIRED_FOR_SCALAR_SHOCK")
            h_lim = (
                None
                if season_horizon is None
                else _require_nonneg_int(season_horizon, "season_horizon")
            )
            for w in world_list:
                if b_map[w] < reserve_overhead + d_val:
                    return _stop_fail(
                        "SHOCK_EXCEEDS_CONSERVATION_BUFFER",
                        standing="FEILI",
                        world=w,
                        breeders=b_map[w],
                        required=reserve_overhead + d_val,
                    )
                cap_d = b_map[w] - reserve_overhead - d_val
                cap_d_map[w] = min(cap_d, r_map[w])
                unclamped_r_d = min(cap_d, h_lim) if h_lim is not None else cap_d
                r_d_map[w] = min(r_map[w], unclamped_r_d)

        shock_l_map = {w: 0 for w in world_list}
        shock_res = _solve_single_stopping_regime(
            world_list, r_d_map, primary_h, shock_l_map, cap_d_map
        )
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
    """Evaluate bounded voluntary repair B_n(X) without mandatory hysteresis."""
    depth = _require_nonneg_int(max_depth, "max_depth")
    if not cells:
        return _stop_fail("UNMAPPED_YET")

    base = _compute_persistent_compatibility_patch_safe(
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
                return _stop_fail("INCOMPLETE_GOAL_SPEC", missing_state=st)
            _require_strict_bool(goal_by_state[st], f"goal_by_state[{st}]")
            state_to_cells.setdefault(st, []).append(c)

    v_obs_set = {c for c in sorted_cells if _cell_to_jsonable(c) in base["v_obs_cells"]}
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
        return _stop_fail("EMPTY_TARGET_CELLS")

    if voluntary_actions_by_cell is None:
        return _stop_fail(
            "INCOMPLETE_VOLUNTARY_ACTIONS",
            missing_reason="voluntary_actions_by_cell must be explicitly provided",
        )

    unknown_vol_cells = [k for k in voluntary_actions_by_cell if k not in cell_members]
    if unknown_vol_cells:
        return _stop_fail(
            "UNMAPPED_VOLUNTARY_ACTIONS_CELLS",
            unknown_cells=[_cell_to_jsonable(k) for k in unknown_vol_cells],
        )

    voluntary_map: dict[Any, set[str]] = {}
    for c in sorted_cells:
        if c not in voluntary_actions_by_cell or voluntary_actions_by_cell[c] is None:
            return _stop_fail("INCOMPLETE_VOLUNTARY_ACTIONS", missing_cell=_cell_to_jsonable(c))
        v_acts = voluntary_actions_by_cell[c]
        if any(a is None for a in v_acts):
            return _stop_fail("INCOMPLETE_VOLUNTARY_ACTIONS", missing_cell=_cell_to_jsonable(c))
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
            min_r1 = min(
                _require_nonneg_int(resource_by_state[s], f"resource[{s}]") for s in succs
            )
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
        "b_layers": [
            [_cell_to_jsonable(c) for c in sorted_cells if c in layer] for layer in b_layers
        ],
        "target_cells": [_cell_to_jsonable(c) for c in check_targets],
        "all_targets_in_b_n": all_in_b_n,
        "sequence_probes": sequence_reports,
    }
