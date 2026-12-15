"""Synthetic exhaustive unit tests for RobustControl, FirstResponse, and OneRecovery.

Coverage:
- For 1..3 events, enumerates transitive predecessor masks in topological order
  (edges i < j) and all downward-closed cut subfamilies containing the empty cut
  and all principal ideals (without deduplicating by isomorphism). For each system,
  exhaustively checks every non-empty repair mask and every target subset G under
  fixed immediate anonymous and shared reception.
- Additionally checks a single target on one explicit 4-event non-exclusive
  multi-step recovery system.

Semantics note:
- Checking that every actually reachable non-G state has an enabled repair (and no
  reachable G state has an enabled repair) suffices here because every transition
  strictly increases the event set (so the finite state graph is acyclic), external
  non-repair causes can stop, and pre-repair at G is forbidden.
- Here `lag` only models readings stale by at most one total event (dropping one
  present event from the current cut when the resulting cut is in the system and
  still offers that repair).

Finite falsification check, not a general proof.
"""

from __future__ import annotations

from collections import deque
from itertools import product

Obs = tuple[frozenset, frozenset]
Offer = tuple[int, int, int, int]  # (src_idx, src_mask, event, dst_idx)


def posets(n: int) -> list[tuple[int, ...]]:
    """Distinct transitive closures of edge subsets (i < j) on n events."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen: set[tuple[int, ...]] = set()
    for mask in range(1 << len(pairs)):
        pred = [0] * n
        for k, (i, j) in enumerate(pairs):
            if (mask >> k) & 1:
                pred[j] |= 1 << i
        for j in range(n):
            for i in range(j):
                if (pred[j] >> i) & 1:
                    pred[j] |= pred[i]
        seen.add(tuple(pred))
    return sorted(seen)


def immediate_preds(pred: tuple[int, ...]) -> tuple[int, ...]:
    """Immediate causal predecessors from transitive predecessor masks."""
    n = len(pred)
    return tuple(
        sum(
            1 << d
            for d in range(n)
            if ((pm >> d) & 1)
            and not any(((pm >> f) & 1) and ((pred[f] >> d) & 1) for f in range(n))
        )
        for pm in pred
    )


def all_cuts(pred: tuple[int, ...]) -> list[int]:
    n = len(pred)
    return [
        x
        for x in range(1 << n)
        if all((x & pred[e]) == pred[e] for e in range(n) if (x >> e) & 1)
    ]


def systems_for_poset(pred: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Downward-closed cut families containing empty and all principal ideals."""
    cuts = all_cuts(pred)
    req = {0} | {pred[e] | (1 << e) for e in range(len(pred))}
    opt = [c for c in cuts if c not in req]
    out: list[tuple[int, ...]] = []
    for mask in range(1 << len(opt)):
        fam = req | {opt[k] for k in range(len(opt)) if (mask >> k) & 1}
        if all(c in fam for y in fam for c in cuts if (y & c) == c):
            out.append(tuple(sorted(fam)))
    return out


def build_readings(
    states: tuple[int, ...],
    idx: dict[int, int],
    imm: tuple[int, ...],
    repair_mask: int,
    lag: bool,
) -> tuple[list[Offer], list[frozenset[Obs]], dict[tuple[int, int], Obs]]:
    """Build repair offers, exact observations, and exact/lag admissible reading sets."""
    n = len(imm)
    v: list[frozenset] = []
    for e, mask in enumerate(imm):
        v.append(frozenset(v[d] for d in range(e) if (mask >> d) & 1))
    offers: list[Offer] = []
    exact_obs: dict[tuple[int, int], Obs] = {}
    for i, x in enumerate(states):
        for d in range(n):
            if (
                ((repair_mask >> d) & 1)
                and not ((x >> d) & 1)
                and (x | (1 << d)) in idx
            ):
                offers.append((i, x, d, idx[x | (1 << d)]))
                shared = frozenset(
                    v[e] for e in range(n) if ((x >> e) & 1) and (imm[e] & imm[d])
                )
                exact_obs[(i, d)] = (v[d], shared)
    obs_sets: list[frozenset[Obs]] = []
    for i, x, d, _j in offers:
        readings = {exact_obs[(i, d)]}
        if lag:
            for q in range(n):
                if (x >> q) & 1:
                    pi = idx.get(x ^ (1 << q))
                    if pi is not None and (pi, d) in exact_obs:
                        readings.add(exact_obs[(pi, d)])
        obs_sets.append(frozenset(readings))
    return offers, obs_sets, exact_obs


def semantics_reqs(
    states: tuple[int, ...],
    idx: dict[int, int],
    n: int,
    repair_mask: int,
    offers: list[Offer],
    obs_sets: list[frozenset[Obs]],
) -> list[tuple[int, int]]:
    """Independent semantics: enumerate every fixed rule and every pointwise selector."""
    m = len(states)
    free_adj = [
        [
            idx[x | (1 << e)]
            for e in range(n)
            if not ((repair_mask >> e) & 1)
            and not ((x >> e) & 1)
            and (x | (1 << e)) in idx
        ]
        for x in states
    ]
    pool = list({o for rs in obs_sets for o in rs})
    oid = {o: k for k, o in enumerate(pool)}
    selectors = list(product(*(tuple(oid[o] for o in rs) for rs in obs_sets)))
    reqs: list[tuple[int, int]] = []
    for rmask in range(1 << len(pool)):
        bad_req = good_req = 0
        for sel in selectors:
            rep_adj: list[list[int]] = [[] for _ in range(m)]
            for k, (i, _x, _d, j) in enumerate(offers):
                if (rmask >> sel[k]) & 1:
                    rep_adj[i].append(j)
            reach = 1
            q = deque([0])
            while q:
                u = q.popleft()
                for nxt in (*free_adj[u], *rep_adj[u]):
                    if not ((reach >> nxt) & 1):
                        reach |= 1 << nxt
                        q.append(nxt)
            for i in range(m):
                if (reach >> i) & 1:
                    if rep_adj[i]:
                        bad_req |= 1 << i
                    else:
                        good_req |= 1 << i
            if bad_req & good_req:
                break
        if (bad_req & good_req) == 0:
            reqs.append((bad_req, good_req))
    return reqs


def cert_candidates(
    states: tuple[int, ...],
    idx: dict[int, int],
    n: int,
    repair_mask: int,
) -> list[int]:
    """All state subsets Z containing root 0 and closed under non-repair steps."""
    free_edges = [
        (i, idx[x | (1 << e)])
        for i, x in enumerate(states)
        for e in range(n)
        if not ((repair_mask >> e) & 1)
        and not ((x >> e) & 1)
        and (x | (1 << e)) in idx
    ]
    return [
        z
        for z in range(1, 1 << len(states), 2)
        if all((z >> j) & 1 for i, j in free_edges if (z >> i) & 1)
    ]


def cert_ok(
    z_cands: list[int],
    m: int,
    offers: list[Offer],
    offers_from: list[list[int]],
    obs_sets: list[frozenset[Obs]],
    g_mask: int,
) -> bool:
    """Certificate side: existence of RobustViable Z (remaining events as descent)."""
    for z in z_cands:
        bad_obs: set[Obs] = set()
        for k, (i, _x, _d, j) in enumerate(offers):
            if ((z >> i) & 1) and (((g_mask >> i) & 1) or not ((z >> j) & 1)):
                bad_obs.update(obs_sets[k])
        if all(
            any(obs_sets[k].isdisjoint(bad_obs) for k in offers_from[i])
            for i in range(m)
            if ((z >> i) & 1) and not ((g_mask >> i) & 1)
        ):
            return True
    return False


def one_recovery_ok(
    states: tuple[int, ...],
    repair_mask: int,
    offers: list[Offer],
    offers_from: list[list[int]],
    exact_obs: dict[tuple[int, int], Obs],
    future_masks: list[int],
    g_mask: int,
) -> bool:
    """OneRecovery closed-form criterion under Exclusive repair and exact readings."""
    bad_obs = {
        exact_obs[(i, d)]
        for i, _x, d, j in offers
        if ((g_mask >> i) & 1) or (future_masks[j] & ~g_mask) != 0
    }
    return all(
        any(exact_obs[(i, offers[k][2])] not in bad_obs for k in offers_from[i])
        for i, x in enumerate(states)
        if (x & repair_mask) == 0 and not ((g_mask >> i) & 1)
    )


def check_first_response(
    states: tuple[int, ...],
    idx: dict[int, int],
    imm: tuple[int, ...],
    repair_mask: int,
    g_mask: int,
) -> int:
    """FirstResponse necessary condition under lag: free flip from unspent good state."""
    n = len(imm)
    checked = 0
    for i, x in enumerate(states):
        if (x & repair_mask) != 0 or not ((g_mask >> i) & 1):
            continue
        for q in range(n):
            if ((repair_mask >> q) & 1) or ((x >> q) & 1):
                continue
            y = x | (1 << q)
            j = idx.get(y)
            if j is None or ((g_mask >> j) & 1):
                continue
            checked += 1
            has_resp = any(
                ((repair_mask >> d) & 1)
                and not ((y >> d) & 1)
                and (y | (1 << d)) in idx
                and ((imm[d] >> q) & 1)
                for d in range(n)
            )
            if not has_resp:
                raise AssertionError(
                    f"FirstResponse failed: x={x:#b} q={q} y={y:#b} "
                    f"repair={repair_mask:#b}"
                )
    return checked


def test_case(
    states: tuple[int, ...],
    pred: tuple[int, ...],
    repair_mask: int,
    g_masks: list[int],
    stats: dict[str, int],
) -> tuple[bool, bool]:
    n, m = len(pred), len(states)
    idx = {x: i for i, x in enumerate(states)}
    imm = immediate_preds(pred)
    exclusive = all((x & repair_mask).bit_count() <= 1 for x in states)
    future_masks = [
        sum(1 << k for k, z in enumerate(states) if (z & y) == y) for y in states
    ]
    z_cands = cert_candidates(states, idx, n, repair_mask)
    mode_data = {}
    for lag in (False, True):
        offers, obs_sets, exact_obs = build_readings(states, idx, imm, repair_mask, lag)
        offers_from: list[list[int]] = [[] for _ in range(m)]
        for k, (i, _x, _d, _j) in enumerate(offers):
            offers_from[i].append(k)
        reqs = semantics_reqs(states, idx, n, repair_mask, offers, obs_sets)
        mode_data[lag] = (offers, offers_from, obs_sets, exact_obs, reqs)
    last_exact = last_lag = False
    for g_mask in g_masks:
        stats["targets"] += 1
        res = {}
        for lag in (False, True):
            offers, offers_from, obs_sets, exact_obs, reqs = mode_data[lag]
            sem = any((g_mask & b) == 0 and (g & ~g_mask) == 0 for b, g in reqs)
            crt = cert_ok(z_cands, m, offers, offers_from, obs_sets, g_mask)
            stats["comparisons"] += 1
            if sem != crt:
                raise AssertionError(
                    f"RobustControl mismatch (lag={lag}): sem={sem} crt={crt} "
                    f"pred={pred} states={states} repair={repair_mask:#b} G={g_mask:#b}"
                )
            if (not lag) and exclusive:
                one = one_recovery_ok(
                    states, repair_mask, offers, offers_from, exact_obs, future_masks, g_mask
                )
                stats["one_recovery"] += 1
                if sem != one:
                    raise AssertionError(
                        f"OneRecovery mismatch: sem={sem} one={one} "
                        f"pred={pred} states={states} repair={repair_mask:#b} G={g_mask:#b}"
                    )
            res[lag] = sem
        if res[False] and not res[True]:
            stats["exact_only"] += 1
        if res[True]:
            stats["first_response"] += check_first_response(
                states, idx, imm, repair_mask, g_mask
            )
        last_exact, last_lag = res[False], res[True]
    return last_exact, last_lag


def main() -> None:
    stats = {
        "systems": 0,
        "targets": 0,
        "comparisons": 0,
        "one_recovery": 0,
        "first_response": 0,
        "exact_only": 0,
    }
    for n in (1, 2, 3):
        for pred in posets(n):
            for states in systems_for_poset(pred):
                stats["systems"] += 1
                g_masks = list(range(1 << len(states)))
                for rmask in range(1, 1 << n):
                    test_case(states, pred, rmask, g_masks, stats)
    if stats["exact_only"] == 0:
        raise AssertionError(
            "Expected at least one case solvable in exact but not lag mode"
        )
    # Explicit 4-event non-exclusive multi-step recovery: q1->r1 (0->1), q2->r2 (2->3).
    pred4 = (0, 1, 0, 4)
    states4 = tuple(all_cuts(pred4))
    repair4 = (1 << 1) | (1 << 3)
    if all((x & repair4).bit_count() <= 1 for x in states4):
        raise AssertionError("Expected non-exclusive multi-step system")
    g4 = sum(
        1 << i
        for i, x in enumerate(states4)
        if (not ((x >> 0) & 1) or ((x >> 1) & 1))
        and (not ((x >> 2) & 1) or ((x >> 3) & 1))
    )
    ex_ok, lag_ok = test_case(states4, pred4, repair4, [g4], stats)
    if not (ex_ok and lag_ok):
        raise AssertionError(
            f"Multi-step recovery expected solvable in both modes: {ex_ok}, {lag_ok}"
        )
    print(
        f"OK: systems={stats['systems']}+1 targets={stats['targets']} "
        f"comparisons={stats['comparisons']} one_recovery={stats['one_recovery']} "
        f"first_response={stats['first_response']} exact_only={stats['exact_only']}"
    )


if __name__ == "__main__":
    main()
