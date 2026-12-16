"""Independent finite-scope refutation checker for the Mark stopping criterion.

Enumerates all 4^3 = 64 3-step delivery wires w in {None, 'L', 'A', 'B'}^3 and all
2^(3*4) = 4096 boolean acceptance tables P(n, k) for n in 0..2, k in 0..3.
For each wire, solves an active belief-space control game (without referencing Mark,
without assuming a uniform stopping index, and without pre-intersecting over n)
simultaneously across all 4096 tables via a 4096-bit parallel bitset greatest fixed
point, then compares every (w, P) pair against the independent Mark hypothesis H.

Uses only the Python standard library and explicit runtime checks (`require` / `raise`,
no `assert`), safe under `python3 -B -O`. No external files, no network, no randomness.

Note: This script is an exhaustive check on a reduced finite domain (n <= 2, k <= 3,
3-step wire over {None, 'L', 'A', 'B'}). It can refute false conjectures on this domain,
but CANNOT replace a general formal proof (see SettlementTree.lean, StoppingCriterion.lean,
and LiveService.lean).
"""

from __future__ import annotations

from collections import deque
from itertools import product
from typing import Optional, Union

NUM_N = 3
MAX_K = 3
NUM_K = MAX_K + 1
NUM_CELLS = NUM_N * NUM_K
NUM_TABLES = 1 << NUM_CELLS
ALL_TABLES = (1 << NUM_TABLES) - 1
ALPHABET: tuple[Optional[str], ...] = (None, "L", "A", "B")

State = Union[tuple[str, int], tuple[str, int, int]]
Wire = tuple[Optional[str], Optional[str], Optional[str]]


def require(cond: bool, msg: str) -> None:
    """Explicit runtime check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


def build_cell_masks() -> tuple[tuple[int, ...], ...]:
    """Precompute 4096-bit masks where bit t is 1 iff table t has P(n, k) = True."""
    masks: list[tuple[int, ...]] = []
    for n in range(NUM_N):
        row: list[int] = []
        for k in range(NUM_K):
            cell_bit = 1 << (NUM_K * n + k)
            mask = 0
            for t in range(NUM_TABLES):
                if t & cell_bit:
                    mask |= 1 << t
            row.append(mask)
        masks.append(tuple(row))
    return tuple(masks)


def silent_closure(
    belief: frozenset[State],
    wire: Wire,
    pick: str,
) -> frozenset[State]:
    """Close a belief under silent moves with fixed `pick`, keeping `belief` and intermediates."""
    closed: set[State] = set(belief)
    queue: deque[State] = deque(belief)
    while queue:
        state = queue.popleft()
        if state[0] == "P":
            nxt: State = ("A", state[1], 0)
            if nxt not in closed:
                closed.add(nxt)
                queue.append(nxt)
        elif pick == "work":
            _, n, k = state
            if k < MAX_K and wire[k] is None:
                nxt = ("A", n, k + 1)
                if nxt not in closed:
                    closed.add(nxt)
                    queue.append(nxt)
    return frozenset(closed)


def action_transition(
    belief: frozenset[State],
    wire: Wire,
    pick: str,
    cell_masks: tuple[tuple[int, ...], ...],
) -> tuple[int, tuple[frozenset[State], ...]]:
    """Compute (local P-table bitmask, observable successor beliefs) for (belief, pick)."""
    closed = silent_closure(belief, wire, pick)

    if pick == "stop":
        local_mask = ALL_TABLES
        for state in closed:
            if state[0] == "A":
                _, n, k = state
                local_mask &= cell_masks[n][k]
    elif pick == "work":
        for state in closed:
            if state[0] == "A" and state[2] == MAX_K:
                return 0, ()
        local_mask = ALL_TABLES
    else:
        raise ValueError(f"unknown pick: {pick}")

    obs_next: dict[str, set[State]] = {}
    for state in closed:
        if state[0] == "P":
            n = state[1]
            bucket = obs_next.setdefault("L", set())
            bucket.add(state)
            if n + 1 < NUM_N:
                bucket.add(("P", n + 1))
        else:
            _, n, k = state
            obs_next.setdefault("L", set()).add(state)
            for i in range(k):
                past_msg = wire[i]
                if past_msg is not None:
                    obs_next.setdefault(past_msg, set()).add(state)
            if pick == "work" and k < MAX_K:
                step_msg = wire[k]
                if step_msg is not None:
                    obs_next.setdefault(step_msg, set()).add(("A", n, k + 1))

    succs = tuple(frozenset(states) for states in obs_next.values())
    return local_mask, succs


def solve_game(
    wire: Wire,
    cell_masks: tuple[tuple[int, ...], ...],
) -> tuple[int, int, int]:
    """Explore all reachable beliefs via BFS (independent of P) and compute GFP over all 4096 tables."""
    init_belief: frozenset[State] = frozenset({("P", 0)})
    node_index: dict[frozenset[State], int] = {init_belief: 0}
    queue: deque[frozenset[State]] = deque([init_belief])
    node_actions: list[list[tuple[int, tuple[int, ...]]]] = []

    while queue:
        belief = queue.popleft()
        actions: list[tuple[int, tuple[int, ...]]] = []
        for pick in ("stop", "work"):
            local_mask, succ_beliefs = action_transition(belief, wire, pick, cell_masks)
            if local_mask == 0:
                continue
            succ_ids: set[int] = set()
            for nxt in succ_beliefs:
                nxt_id = node_index.get(nxt)
                if nxt_id is None:
                    nxt_id = len(node_index)
                    node_index[nxt] = nxt_id
                    queue.append(nxt)
                succ_ids.add(nxt_id)
            actions.append((local_mask, tuple(succ_ids)))
        node_actions.append(actions)

    num_nodes = len(node_actions)
    win = [ALL_TABLES] * num_nodes
    iterations = 0

    while True:
        iterations += 1
        changed = False
        for u in range(num_nodes):
            best = 0
            for local_mask, succ_ids in node_actions[u]:
                avail = local_mask
                for v in succ_ids:
                    avail &= win[v]
                    if avail == 0:
                        break
                best |= avail
            if best != win[u]:
                win[u] = best
                changed = True
        if not changed:
            break

    return win[0], num_nodes, iterations


def wire_marks(wire: Wire) -> tuple[int, ...]:
    """Independent Mark set: 0 plus each j = i + 1 where wire[i] is a first-seen non-None value."""
    marks = [0]
    seen: set[str] = {"L"}
    for i, msg in enumerate(wire):
        if msg is not None and msg not in seen:
            marks.append(i + 1)
            seen.add(msg)
    return tuple(marks)


def hypothesis_holds(marks: tuple[int, ...], table_id: int) -> bool:
    """Independent Mark hypothesis H: some marked j has P(n, j) = True for all n in 0..2."""
    for j in marks:
        if all((table_id >> (NUM_K * n + j)) & 1 for n in range(NUM_N)):
            return True
    return False


def classify_wire(wire: Wire) -> str:
    """Group wires by syntactic message pattern for summary reporting."""
    non_none = [m for m in wire if m is not None]
    if not non_none:
        return "all_silent"
    fresh_msgs = [m for m in non_none if m != "L"]
    if not fresh_msgs:
        return "load_echo_only"
    if len(fresh_msgs) == len(non_none) and len(set(fresh_msgs)) == len(fresh_msgs):
        return "fresh_no_echo"
    return "fresh_with_echo"


def format_table(table_id: int) -> str:
    """Format a 3x4 boolean table P(n, k) concisely."""
    rows = [
        "".join(str((table_id >> (NUM_K * n + k)) & 1) for k in range(NUM_K))
        for n in range(NUM_N)
    ]
    return f"table={table_id} [" + "/".join(rows) + "]"


def main() -> None:
    """Run exhaustive finite-scope game vs. Mark hypothesis comparison over all 64 x 4096 cases."""
    cell_masks = build_cell_masks()

    total_wires = 0
    total_pairs = 0
    total_wins = 0
    max_beliefs = 0
    max_iters = 0
    win_counts_seen: set[int] = set()

    cat_stats: dict[str, dict[str, int]] = {
        name: {"wires": 0, "wins": 0, "max_beliefs": 0}
        for name in ("all_silent", "load_echo_only", "fresh_no_echo", "fresh_with_echo")
    }

    for wire in product(ALPHABET, repeat=MAX_K):
        total_wires += 1
        win_bitset, num_nodes, iterations = solve_game(wire, cell_masks)
        marks = wire_marks(wire)

        wire_wins = 0
        for table_id in range(NUM_TABLES):
            total_pairs += 1
            game_ok = bool((win_bitset >> table_id) & 1)
            hyp_ok = hypothesis_holds(marks, table_id)
            if game_ok != hyp_ok:
                raise RuntimeError(
                    f"Mismatch for wire={wire} marks={marks} {format_table(table_id)}: "
                    f"game={game_ok}, hypothesis={hyp_ok}"
                )
            if game_ok:
                wire_wins += 1

        require(
            0 < wire_wins < NUM_TABLES,
            f"Degenerate win count for wire={wire}: wins={wire_wins}/{NUM_TABLES}",
        )
        require(
            not bool(win_bitset & 1),
            f"All-False table unexpectedly won for wire={wire}",
        )
        require(
            bool((win_bitset >> (NUM_TABLES - 1)) & 1),
            f"All-True table unexpectedly lost for wire={wire}",
        )

        total_wins += wire_wins
        win_counts_seen.add(wire_wins)
        if num_nodes > max_beliefs:
            max_beliefs = num_nodes
        if iterations > max_iters:
            max_iters = iterations

        cat = classify_wire(wire)
        stats = cat_stats[cat]
        stats["wires"] += 1
        stats["wins"] += wire_wins
        if num_nodes > stats["max_beliefs"]:
            stats["max_beliefs"] = num_nodes

    require(total_wires == 64, f"Expected 64 wires, checked {total_wires}")
    require(total_pairs == 64 * NUM_TABLES, f"Expected 262144 pairs, checked {total_pairs}")
    require(0 < total_wins < total_pairs, f"Degenerate total wins: {total_wins}/{total_pairs}")
    require(
        len(win_counts_seen) >= 3,
        f"Expected non-degenerate variation across wires, saw win counts {sorted(win_counts_seen)}",
    )
    for cat, stats in cat_stats.items():
        require(stats["wires"] > 0, f"Empty wire category: {cat}")

    print("=== PASS: Finite-Scope Active Control Game vs. Mark Stopping Hypothesis ===")
    print(
        f"checked: wires={total_wires}, tables_per_wire={NUM_TABLES}, "
        f"total_pairs={total_pairs}, mismatches=0"
    )
    print(
        f"summary: total_wins={total_wins}/{total_pairs}, "
        f"distinct_wire_win_counts={sorted(win_counts_seen)}, "
        f"max_belief_nodes={max_beliefs}, max_gfp_iters={max_iters}"
    )
    for cat in ("all_silent", "load_echo_only", "fresh_no_echo", "fresh_with_echo"):
        stats = cat_stats[cat]
        pairs = stats["wires"] * NUM_TABLES
        print(
            f"  [{cat}] wires={stats['wires']} wins={stats['wins']}/{pairs} "
            f"max_belief_nodes={stats['max_beliefs']}"
        )
    print(
        "NOTE: Exhaustive check on reduced finite domain (n <= 2, k <= 3, 3-step wire over "
        "{None, 'L', 'A', 'B'}); cannot replace a general proof."
    )


if __name__ == "__main__":
    main()
