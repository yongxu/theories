"""Independent finite-model checker for first-receipt, takeover visibility, and source switching.

Synthetically verifies over the four concrete finite backgrounds in `check_mechanism.py`
and all 2^6 x 2^6 3-state directed transition laws without calling Lean. Uses explicit
runtime checks (`cm.require` / `raise`, no `assert`), safe under `python3 -B -O`.

Note: Synthetic finite check only — NOT an empirical measurement or a general proof.
"""

from __future__ import annotations

from collections import deque

import check_mechanism as cm
from check_stream import convey

ENDPOINTS = ("a", "b", "q", "s", "k")
EDGES_3 = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))


def set_partitions(items: tuple[str, ...]) -> list[dict[str, int]]:
    """Enumerate all set partitions (Bell(n)) via restricted-growth recursion."""
    out: list[dict[str, int]] = []

    def rec(idx: int, next_id: int, cur: list[int]) -> None:
        if idx == len(items):
            out.append(dict(zip(items, cur)))
            return
        for cid in range(next_id):
            cur.append(cid)
            rec(idx + 1, next_id, cur)
            cur.pop()
        cur.append(next_id)
        rec(idx + 1, next_id + 1, cur)
        cur.pop()

    rec(0, 0, [])
    return out


def canonical_partition(out_map: dict[str, object]) -> tuple[int, ...]:
    """Map an endpoint output assignment to its canonical restricted-growth key."""
    ids: dict[object, int] = {}
    return tuple(ids.setdefault(out_map[e], len(ids)) for e in ENDPOINTS)


def build_gated_graph(
    mech: cm.Mechanism,
) -> tuple[list[frozenset[str]], list[list[int]], list[list[tuple[str, int]]]]:
    """BFS all spec-admitted physically reachable cuts and build silent/fresh edges."""
    start: frozenset[str] = frozenset()
    idx_of: dict[frozenset[str], int] = {start: 0}
    cuts: list[frozenset[str]] = [start]
    silent: list[list[int]] = [[]]
    fresh: list[list[tuple[str, int]]] = [[]]
    queue: deque[int] = deque([0])

    while queue:
        u = queue.popleft()
        cut = cuts[u]
        avail = cm.available_events(mech, cut)
        for e in sorted(avail):
            if not cm.spec_admit(cut, e, avail):
                continue
            nxt = cut | {e}
            v = idx_of.get(nxt)
            if v is None:
                v = len(cuts)
                idx_of[nxt] = v
                cuts.append(nxt)
                silent.append([])
                fresh.append([])
                queue.append(v)
            if e in mech.senders:
                fresh[u].append((e, v))
            else:
                silent[u].append(v)

    return cuts, silent, fresh


def confusable_pairs_product(
    silent: list[list[int]],
    fresh: list[list[tuple[str, int]]],
    sent_in_cut: list[tuple[str, ...]],
    cls: dict[str, int],
) -> set[tuple[int, int]]:
    """Algorithm A: independent 2-copy BFS with silent steps, fresh sends, and replays."""
    n = len(silent)
    fresh_by_msg: list[dict[int, list[int]]] = [{} for _ in range(n)]
    for u, edges in enumerate(fresh):
        bucket = fresh_by_msg[u]
        for e, v in edges:
            bucket.setdefault(cls[e], []).append(v)
    replay_msgs = [frozenset(cls[e] for e in s) for s in sent_in_cut]

    visited: set[tuple[int, int]] = {(0, 0)}
    queue: deque[tuple[int, int]] = deque([(0, 0)])

    while queue:
        u, v = queue.popleft()
        for u2 in silent[u]:
            pair = (u2, v) if u2 <= v else (v, u2)
            if pair not in visited:
                visited.add(pair)
                queue.append(pair)
        for v2 in silent[v]:
            pair = (u, v2) if u <= v2 else (v2, u)
            if pair not in visited:
                visited.add(pair)
                queue.append(pair)

        fu, fv = fresh_by_msg[u], fresh_by_msg[v]
        ru, rv = replay_msgs[u], replay_msgs[v]
        for m, u_nexts in fu.items():
            v_nexts = fv.get(m)
            if v_nexts:
                for u2 in u_nexts:
                    for v2 in v_nexts:
                        pair = (u2, v2) if u2 <= v2 else (v2, u2)
                        if pair not in visited:
                            visited.add(pair)
                            queue.append(pair)
            if m in rv:
                for u2 in u_nexts:
                    pair = (u2, v) if u2 <= v else (v, u2)
                    if pair not in visited:
                        visited.add(pair)
                        queue.append(pair)
        for m, v_nexts in fv.items():
            if m in ru:
                for v2 in v_nexts:
                    pair = (u, v2) if u <= v2 else (v2, u)
                    if pair not in visited:
                        visited.add(pair)
                        queue.append(pair)

    return visited


def confusable_pairs_first_word(
    silent: list[list[int]],
    fresh: list[list[tuple[str, int]]],
    cls: dict[str, int],
) -> set[tuple[int, int]]:
    """Algorithm B: physical BFS collecting deduplicated first-appearance words per cut."""
    start: tuple[int, tuple[int, ...]] = (0, ())
    seen: set[tuple[int, tuple[int, ...]]] = {start}
    queue: deque[tuple[int, tuple[int, ...]]] = deque([start])
    by_word: dict[tuple[int, ...], set[int]] = {}

    while queue:
        u, word = queue.popleft()
        by_word.setdefault(word, set()).add(u)
        for u2 in silent[u]:
            st = (u2, word)
            if st not in seen:
                seen.add(st)
                queue.append(st)
        for e, u2 in fresh[u]:
            m = cls[e]
            w2 = word if m in word else word + (m,)
            st = (u2, w2)
            if st not in seen:
                seen.add(st)
                queue.append(st)

    pairs: set[tuple[int, int]] = set()
    for group in by_word.values():
        ordered = sorted(group)
        for idx, i in enumerate(ordered):
            for j in ordered[idx:]:
                pairs.add((i, j))
    return pairs


def check_latch(
    mech_name: str,
    silent: list[list[int]],
    fresh: list[list[tuple[str, int]]],
    sent_in_cut: list[tuple[str, ...]],
    has_k: list[bool],
    bit_of: dict[str, bool],
) -> int:
    """Verify a 1-bit memory latch tracks 'k' across all gated cuts under replays."""
    start = (0, False)
    seen: set[tuple[int, bool]] = {start}
    queue: deque[tuple[int, bool]] = deque([start])
    visited_cuts: set[int] = set()

    while queue:
        u, latch = queue.popleft()
        visited_cuts.add(u)
        cm.require(
            latch == has_k[u],
            f"{mech_name}: 1-bit latch mismatch at cut_idx={u}: latch={latch}, has_k={has_k[u]}",
        )
        for u2 in silent[u]:
            st = (u2, latch)
            if st not in seen:
                seen.add(st)
                queue.append(st)
        for e, u2 in fresh[u]:
            st = (u2, latch or bit_of[e])
            if st not in seen:
                seen.add(st)
                queue.append(st)
        for e in sent_in_cut[u]:
            st = (u, latch or bit_of[e])
            if st not in seen:
                seen.add(st)
                queue.append(st)

    cm.require(len(visited_cuts) == len(silent), f"{mech_name}: latch did not cover all cuts")
    return len(seen)


def check_convey_counts(
    mech_name: str,
    silent: list[list[int]],
    fresh: list[list[tuple[str, int]]],
    sent_in_cut: list[tuple[str, ...]],
    has_k: list[bool],
    is_receipt: dict[str, bool],
) -> tuple[int, tuple[int, int]]:
    """Verify no-replay receipt count (2nd receipt iff k) and find replay counterexample."""
    seen: set[tuple[int, int]] = {(0, 0)}
    queue: deque[tuple[int, int]] = deque([(0, 0)])
    visited_cuts: set[int] = set()

    while queue:
        u, rc = queue.popleft()
        visited_cuts.add(u)
        cm.require(rc in (0, 1, 2), f"{mech_name}: unexpected receipt count {rc}")
        cm.require(
            (rc >= 2) == has_k[u],
            f"{mech_name}: no-replay 2nd receipt mismatch at cut_idx={u}: rc={rc}, has_k={has_k[u]}",
        )
        for u2 in silent[u]:
            st = (u2, rc)
            if st not in seen:
                seen.add(st)
                queue.append(st)
        for e, u2 in fresh[u]:
            st = (u2, rc + (1 if is_receipt[e] else 0))
            if st not in seen:
                seen.add(st)
                queue.append(st)

    cm.require(len(visited_cuts) == len(silent), f"{mech_name}: count BFS missed cuts")

    # Replay counterexample: capped at 2 receipts.
    r_seen: set[tuple[int, int]] = {(0, 0)}
    r_queue: deque[tuple[int, int]] = deque([(0, 0)])
    while r_queue:
        u, rc = r_queue.popleft()
        if (rc >= 2) != has_k[u]:
            return len(seen), (u, rc)
        for u2 in silent[u]:
            st = (u2, rc)
            if st not in r_seen:
                r_seen.add(st)
                r_queue.append(st)
        for e, u2 in fresh[u]:
            st = (u2, min(2, rc + (1 if is_receipt[e] else 0)))
            if st not in r_seen:
                r_seen.add(st)
                r_queue.append(st)
        for e in sent_in_cut[u]:
            st = (u, min(2, rc + (1 if is_receipt[e] else 0)))
            if st not in r_seen:
                r_seen.add(st)
                r_queue.append(st)

    raise RuntimeError(f"{mech_name}: expected replay counterexample for convey receipt count")


def check_part1(partitions: list[dict[str, int]]) -> list[dict[str, object]]:
    """Run first-receipt, k-visibility, wiring, latch, and convey-count checks on all backgrounds."""
    cm.require(len(partitions) == 52, f"expected 52 set partitions, got {len(partitions)}")
    results: list[dict[str, object]] = []

    for mech in cm.build_backgrounds():
        cm.require(
            mech.senders == frozenset(ENDPOINTS),
            f"{mech.name}: expected senders {ENDPOINTS}, got {sorted(mech.senders)}",
        )
        cuts, silent, fresh = build_gated_graph(mech)
        sent_in_cut = [tuple(sorted(c & mech.senders)) for c in cuts]
        has_k = ["k" in c for c in cuts]

        part_k_ok: dict[tuple[int, ...], bool] = {}
        k_ok_count = 0
        for cls in partitions:
            pairs_a = confusable_pairs_product(silent, fresh, sent_in_cut, cls)
            pairs_b = confusable_pairs_first_word(silent, fresh, cls)
            cm.require(
                pairs_a == pairs_b,
                f"{mech.name}: A/B mismatch on partition {cls}: |A|={len(pairs_a)}, |B|={len(pairs_b)}",
            )
            k_ok = all(has_k[i] == has_k[j] for i, j in pairs_a)
            k_unique = cls["k"] not in (cls["a"], cls["b"], cls["q"], cls["s"])
            cm.require(
                k_ok == k_unique,
                f"{mech.name}: k-visibility mismatch on {cls}: k_ok={k_ok}, k_unique={k_unique}",
            )
            key = tuple(cls[e] for e in ENDPOINTS)
            part_k_ok[key] = k_ok
            if k_ok:
                k_ok_count += 1

        cm.require(k_ok_count == 15, f"{mech.name}: expected 15 k-distinguishable partitions")

        sig5 = cm.compute_signals5(mech)
        raw5_map: dict[str, object] = {e: sig5[e] for e in ENDPOINTS}
        convey_map: dict[str, object] = {e: convey(sig5[e]) for e in ENDPOINTS}
        bit_of = {e: (sig5[e] == "low" and len(mech.parents[e]) >= 2) for e in ENDPOINTS}
        wired_map: dict[str, object] = {e: (convey(sig5[e]), bit_of[e]) for e in ENDPOINTS}

        cm.require(not part_k_ok[canonical_partition(raw5_map)], f"{mech.name}: raw5 must not see k")
        cm.require(not part_k_ok[canonical_partition(convey_map)], f"{mech.name}: convey must not see k")
        cm.require(part_k_ok[canonical_partition(wired_map)], f"{mech.name}: wired must see k")

        latch_pairs = check_latch(mech.name, silent, fresh, sent_in_cut, has_k, bit_of)
        is_receipt = {e: convey(sig5[e]) == "receipt" for e in ENDPOINTS}
        no_replay_pairs, (ce_idx, ce_rc) = check_convey_counts(
            mech.name, silent, fresh, sent_in_cut, has_k, is_receipt
        )

        results.append(
            {
                "name": mech.name,
                "cuts": len(cuts),
                "k_ok_parts": k_ok_count,
                "latch_pairs": latch_pairs,
                "no_replay_pairs": no_replay_pairs,
                "replay_ce_cut": sorted(cuts[ce_idx]),
                "replay_ce_rc": ce_rc,
            }
        )
    return results


def bfs_reachable_3(law: tuple[int, int, int]) -> int:
    """Return 3-bit mask of states reachable from root 0 under a 3-state law."""
    seen = 1
    queue = [0]
    while queue:
        p = queue.pop(0)
        nxt = law[p]
        for q in (0, 1, 2):
            if (nxt >> q) & 1 and not ((seen >> q) & 1):
                seen |= 1 << q
                queue.append(q)
    return seen


def permit_succeeds(old_s: tuple[int, int, int], new_s: tuple[int, int, int], permit: int) -> bool:
    """BFS from root 0 under permit-gated new_s; require every reachable state to match old_s."""
    seen = 1
    queue = [0]
    while queue:
        p = queue.pop(0)
        got = new_s[p] if ((permit >> p) & 1) else 0
        if got != old_s[p]:
            return False
        for q in (0, 1, 2):
            if (got >> q) & 1 and not ((seen >> q) & 1):
                seen |= 1 << q
                queue.append(q)
    return True


def check_part2() -> dict[str, int]:
    """Exhaustively check all 2^6 x 2^6 3-state source-switching pairs against 2^3 permit tables."""
    succ: list[tuple[int, int, int]] = []
    for g in range(64):
        s0 = sum(1 << v for bit, (u, v) in enumerate(EDGES_3) if u == 0 and (g >> bit) & 1)
        s1 = sum(1 << v for bit, (u, v) in enumerate(EDGES_3) if u == 1 and (g >> bit) & 1)
        s2 = sum(1 << v for bit, (u, v) in enumerate(EDGES_3) if u == 2 and (g >> bit) & 1)
        succ.append((s0, s1, s2))

    reach = [bfs_reachable_3(s) for s in succ]
    total = root_active = 0
    ok_all = ok_root = 0
    first_ok_later_fail = 0
    switch_diff_all = switch_diff_root = 0

    for old_g in range(64):
        old_s = succ[old_g]
        old_r = reach[old_g]
        active = old_s[0] != 0
        for new_g in range(64):
            total += 1
            new_s = succ[new_g]
            exists_permit = any(permit_succeeds(old_s, new_s, pm) for pm in range(8))
            pred = all(
                new_s[p] == old_s[p]
                for p in (0, 1, 2)
                if ((old_r >> p) & 1) and old_s[p] != 0
            )
            cm.require(
                exists_permit == pred,
                f"source-switch mismatch for old={old_g}, new={new_g}: bfs={exists_permit}, pred={pred}",
            )
            if exists_permit:
                ok_all += 1
                if old_g != new_g:
                    switch_diff_all += 1
            if active:
                root_active += 1
                if exists_permit:
                    ok_root += 1
                    if old_g != new_g:
                        switch_diff_root += 1
                elif new_s[0] == old_s[0]:
                    first_ok_later_fail += 1

    cm.require(total == 4096 and root_active == 3072, "unexpected 3-state pair totals")
    return {
        "total": total,
        "root_active": root_active,
        "ok_all": ok_all,
        "ok_root": ok_root,
        "first_ok_later_fail": first_ok_later_fail,
        "switch_diff_all": switch_diff_all,
        "switch_diff_root": switch_diff_root,
    }


def main() -> None:
    """Run all finite release checks and print a concise summary."""
    partitions = set_partitions(ENDPOINTS)
    p1 = check_part1(partitions)
    p2 = check_part2()

    print("=== PART 1: First-Receipt (A==B on 52 partitions), k-Visibility, Latch & Convey Counts ===")
    for r in p1:
        print(
            f"[{r['name']}] cuts={r['cuts']} parts_AB_eq=52/52 k_vis={r['k_ok_parts']}/52 "
            f"wirings=(raw5:no, convey:no, wired:yes) latch_pairs={r['latch_pairs']} "
            f"convey_noreplay_pairs={r['no_replay_pairs']} "
            f"replay_ce=(rc={r['replay_ce_rc']}, cut={r['replay_ce_cut']})"
        )

    print("=== PART 2: 3-State Synthetic Source Switching (2^6 x 2^6 laws, 2^3 permit tables) ===")
    print(
        f"all_pairs={p2['total']} success={p2['ok_all']} switch_with_diff_law={p2['switch_diff_all']} | "
        f"root_active={p2['root_active']} success={p2['ok_root']} "
        f"first_step_ok_later_fail={p2['first_ok_later_fail']} "
        f"switch_with_diff_law={p2['switch_diff_root']}"
    )
    print(
        "NOTE: Synthetic finite check over 4 concrete backgrounds and 3-state laws; "
        "not an empirical measurement or a general proof."
    )


if __name__ == "__main__":
    main()
