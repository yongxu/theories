"""WriteClosure vortex formation and minimal AirGapCut analysis.

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math
"""

from __future__ import annotations

from collections import deque
from typing import Any, Sequence

from ._shengsheng_common import _require_nonneg_int, _standing_zh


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
    on `E` and infinite capacity from a super-source to `seeds`.
    """
    src = "__SUPER_SOURCE__"
    ch_set_local = set(channels)
    while src in ch_set_local:
        src = "_" + src
    nodes = [src] + list(channels)
    inf_cap = len(edges) + len(channels) + 5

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

    reach: set[str] = {src}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in sorted_adj[u]:
            if v not in reach and cap.get((u, v), 0) > 0:
                reach.add(v)
                q.append(v)

    return sorted({(u, v) for (u, v) in edges if u in reach and v not in reach})


def _vortex_fail(
    status: str,
    *,
    closure_d: set[str] | None = None,
    closure_s: set[str] | None = None,
    unlocked_vortex: list[str] | None = None,
    include_closures: bool = True,
    **extra: Any,
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "status": status,
        "standing": "WEI",
        "standing_label_zh": _standing_zh("WEI"),
    }
    if include_closures:
        out["write_closure_d"] = sorted(closure_d) if closure_d is not None else []
        out["write_closure_s"] = sorted(closure_s) if closure_s is not None else []
        out["unlocked_start_vortex_channels"] = unlocked_vortex or []
        out["vortex_from_unlocked_start"] = bool(unlocked_vortex)
    out.update(extra)
    return out


def _check_burden_dynamics(
    *,
    ch_list: list[str],
    norm_edges: list[tuple[str, str]],
    d_set: set[str],
    l0_set: set[str],
    closure_d: set[str],
    closure_s: set[str],
    unlocked_vortex: list[str],
    capacities: dict[str, int] | None,
    burden_trace: Sequence[dict[str, int]] | None,
) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    """Validate optional capacities & burden_trace; return `(dynamics_check, err)`."""
    if capacities is None and burden_trace is None:
        return None, None
    if capacities is None or burden_trace is None or not burden_trace:
        return None, _vortex_fail(
            "INCOMPLETE_BURDEN_TRACE",
            closure_d=closure_d,
            closure_s=closure_s,
            unlocked_vortex=unlocked_vortex,
        )
    cap_map: dict[str, int] = {}
    for c in ch_list:
        if c not in capacities or capacities[c] is None:
            return None, _vortex_fail(
                "INCOMPLETE_CAPACITY",
                include_closures=False,
                missing_channel=c,
            )
        cap_map[c] = _require_nonneg_int(capacities[c], f"capacities[{c}]")
    for t_idx, row in enumerate(burden_trace):
        for c in ch_list:
            if c not in row or row[c] is None:
                return None, _vortex_fail(
                    "INCOMPLETE_BURDEN_ROW",
                    include_closures=False,
                    time_step=t_idx,
                    missing_channel=c,
                )
            _require_nonneg_int(row[c], f"burden_trace[{t_idx}][{c}]")

    edge_set = set(norm_edges)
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
                    (i in lost_t and (i, c) in edge_set) for i in ch_list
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
    return {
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
    }, None


def _evaluate_repair_proposals(
    *,
    ch_list: list[str],
    ch_set: set[str],
    norm_edges: list[tuple[str, str]],
    d_set: set[str],
    l0_set: set[str],
    target_anchors: list[str],
    repair_proposals: Sequence[dict[str, Any]],
) -> tuple[list[dict[str, Any]], bool, dict[str, Any] | None]:
    """Evaluate temporary reset vs durable AirGapCut repair proposals."""
    repair_reports: list[dict[str, Any]] = []
    any_temporary_reset_recaptured = False
    for idx, prop in enumerate(repair_proposals):
        if not isinstance(prop, dict):
            return [], False, _vortex_fail(
                "MALFORMED_REPAIR_PROPOSAL",
                include_closures=False,
                proposal_index=idx,
            )
        name = str(prop.get("name") or f"proposal_{idx}")
        raw_rem_edges = prop.get("removed_edges", ())
        rem_edges: set[tuple[str, str]] = set()
        for e in raw_rem_edges:
            if (
                not isinstance(e, (tuple, list))
                or len(e) != 2
                or e[0] is None
                or e[1] is None
            ):
                return [], False, _vortex_fail(
                    "UNMAPPED_REPAIR_EDGE",
                    include_closures=False,
                    proposal=name,
                )
            eu, ev = str(e[0]), str(e[1])
            if eu not in ch_set or ev not in ch_set:
                return [], False, _vortex_fail(
                    "UNMAPPED_REPAIR_EDGE",
                    include_closures=False,
                    proposal=name,
                    edge=[eu, ev],
                )
            rem_edges.add((eu, ev))

        raw_rem_direct = prop.get("removed_direct_pressures", ())
        raw_reset_locked = prop.get("reset_locked", ())
        raw_new_l0 = prop.get("new_initial_locked")
        raw_prop_anchors = prop.get("target_anchors", target_anchors)
        if not raw_prop_anchors:
            return [], False, _vortex_fail(
                "EMPTY_REPAIR_TARGET_ANCHORS",
                include_closures=False,
                proposal=name,
            )
        for seq_check in (raw_rem_direct, raw_reset_locked, raw_new_l0 or (), raw_prop_anchors):
            for x in seq_check:
                if x is None or str(x) not in ch_set:
                    return [], False, _vortex_fail(
                        "UNMAPPED_REPAIR_CHANNEL",
                        include_closures=False,
                        proposal=name,
                        channel=x,
                    )

        rem_direct = {str(x) for x in raw_rem_direct}
        reset_locked = {str(x) for x in raw_reset_locked}
        new_l0 = (
            {str(x) for x in raw_new_l0}
            if raw_new_l0 is not None
            else (l0_set - reset_locked)
        )
        new_edges = [e for e in norm_edges if e not in rem_edges]
        new_s = (d_set - rem_direct) | new_l0

        new_adj: dict[str, list[str]] = {c: [] for c in ch_list}
        new_rev: dict[str, list[str]] = {c: [] for c in ch_list}
        for u, v in new_edges:
            new_adj[u].append(v)
            new_rev[v].append(u)

        new_closure_s, new_paths_s = _compute_write_closure_with_paths(ch_list, new_adj, new_s)
        prop_anchors = sorted({str(a) for a in raw_prop_anchors})
        recaptured_anchors = [a for a in prop_anchors if a in new_closure_s]
        shielded_anchors = [a for a in prop_anchors if a not in new_closure_s]
        air_gap_cuts = {a: sorted(_backward_cone(new_rev, a)) for a in shielded_anchors}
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
    return repair_reports, any_temporary_reset_recaptured, None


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
        return _vortex_fail("INCOMPLETE_CHANNELS")

    ch_list = sorted({str(c) for c in channels})
    ch_set = set(ch_list)

    for item in list(direct_pressures) + list(initial_locked) + list(anchors or ()):
        if item is None or str(item) not in ch_set:
            return _vortex_fail("UNMAPPED_CHANNEL_REFERENCE", unknown_channel=item)

    norm_edges: list[tuple[str, str]] = []
    for edge in edges:
        if (
            not isinstance(edge, (tuple, list))
            or len(edge) != 2
            or edge[0] is None
            or edge[1] is None
        ):
            return _vortex_fail("INCOMPLETE_EDGE_SPEC", bad_edge=edge)
        u, v = str(edge[0]), str(edge[1])
        if u not in ch_set or v not in ch_set:
            return _vortex_fail("UNMAPPED_EDGE_ENDPOINT", bad_edge=[u, v])
        norm_edges.append((u, v))
    norm_edges = sorted(set(norm_edges))

    if anchors is not None and len(list(anchors)) == 0:
        return _vortex_fail("EMPTY_TARGET_ANCHORS")

    d_set = {str(x) for x in direct_pressures}
    l0_set = {str(x) for x in initial_locked}
    s_set = d_set | l0_set
    target_anchors = (
        sorted({str(a) for a in anchors}) if anchors is not None else list(ch_list)
    )

    adj: dict[str, list[str]] = {c: [] for c in ch_list}
    rev_adj: dict[str, list[str]] = {c: [] for c in ch_list}
    for u, v in norm_edges:
        adj[u].append(v)
        rev_adj[v].append(u)

    closure_d, paths_d = _compute_write_closure_with_paths(ch_list, adj, d_set)
    closure_s, paths_s = _compute_write_closure_with_paths(ch_list, adj, s_set)
    unlocked_vortex = sorted(j for j in closure_d if j not in d_set)
    cycles = _find_cycle_witnesses(ch_list, adj)

    feedback_free_closure_d = sorted(d_set)
    feedback_free_closure_s = sorted(s_set)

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

    dynamics_check, dyn_err = _check_burden_dynamics(
        ch_list=ch_list,
        norm_edges=norm_edges,
        d_set=d_set,
        l0_set=l0_set,
        closure_d=closure_d,
        closure_s=closure_s,
        unlocked_vortex=unlocked_vortex,
        capacities=capacities,
        burden_trace=burden_trace,
    )
    if dyn_err is not None:
        return dyn_err

    repair_reports, any_temporary_reset_recaptured, rep_err = _evaluate_repair_proposals(
        ch_list=ch_list,
        ch_set=ch_set,
        norm_edges=norm_edges,
        d_set=d_set,
        l0_set=l0_set,
        target_anchors=target_anchors,
        repair_proposals=repair_proposals,
    )
    if rep_err is not None:
        return rep_err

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
