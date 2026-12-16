"""Independent finite-model checker for online streaming panels and 3-output handoff.

Reuses the four anchored finite backgrounds and oracle/gate definitions from
`check_mechanism.py`. Uses explicit runtime checks (`require` / `raise`, no `assert`),
safe under `python3 -B -O`.

Note: This script is a synthetic finite-model check and counterexample finder over four
concrete backgrounds and finite value maps; it is NOT a formal proof or theoretical ground.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable
from itertools import combinations, product
from typing import TypeVar

import check_mechanism as cm

S = TypeVar("S")
T = TypeVar("T")


def cyclic_push(letter: str, state: int) -> int:
    """4-state mod-4 online update (matches CyclicPanel.cyclicPush)."""
    if letter in ("low", "mixed"):
        return (state + 1) % 4
    if letter == "two":
        return (state + 2) % 4
    if letter == "plain":
        return (state - 1) % 4
    if letter == "root":
        return state
    raise ValueError(f"unknown letter: {letter}")


def cyclic_ask(own: str, state: int) -> bool:
    """4-state mod-4 online readout (matches CyclicPanel.cyclicAsk)."""
    if own == "low":
        return state in (0, 3)
    if own == "two":
        return state == 1
    if own == "root":
        return state == 2
    return False


def replay_push(letter: str, state: str) -> str:
    """7-state idempotent replay update (matches ReplayPanel.replay.push)."""
    if letter == "low":
        if state == "none":
            return "a"
        if state == "q":
            return "aq"
        return state
    if letter == "two":
        return "bs" if state in ("s", "bs") else "b"
    if letter == "mixed":
        if state == "none":
            return "q"
        if state == "a":
            return "aq"
        return state
    if letter == "plain":
        return "bs" if state in ("b", "bs") else "s"
    if letter == "root":
        return state
    raise ValueError(f"unknown letter: {letter}")


def replay_ask(own: str, state: str) -> bool:
    """7-state idempotent replay readout (matches ReplayPanel.replay.ask)."""
    if own == "low":
        return state in ("none", "s")
    if own == "two":
        return state == "q"
    if own == "root":
        return state in ("aq", "bs")
    return False


def select_mode(state: str) -> str:
    """Map the 7-state replay register to one of 3 fixed modes (matches ThreeModes.select/admits)."""
    if state == "q":
        return "two"
    if state in ("aq", "bs"):
        return "root"
    return "low"


def tuned_ask(own: str, state: str) -> bool:
    """3-mode factored readout over replay states (matches ThreeModes.tuned.ask)."""
    return own == select_mode(state)


def convey(letter: str) -> str:
    """Public 3-output projection (matches ThreeOutputs.convey)."""
    if letter == "mixed":
        return "left"
    if letter == "plain":
        return "right"
    return "receipt"


def explore_receiver(
    mech: cm.Mechanism,
    sig5: dict[str, str],
    init_state: S,
    push: Callable[[str, S], S],
    ask: Callable[[str, S], bool],
    allow_replay: bool,
) -> dict[str, object]:
    """BFS all reachable (cut, state) pairs and verify every physically available proposal."""
    start: tuple[frozenset[str], S] = (frozenset(), init_state)
    visited: set[tuple[frozenset[str], S]] = {start}
    queue: deque[tuple[frozenset[str], S]] = deque([start])

    cuts: set[frozenset[str]] = set()
    states: set[S] = set()
    total_queries = 0
    controlled_queries = 0
    replay_checks = 0

    while queue:
        cut, state = queue.popleft()
        cuts.add(cut)
        states.add(state)

        avail = cm.available_events(mech, cut)
        for event in sorted(avail):
            total_queries += 1
            is_ctrl = event in cm.CONTROLLED
            if is_ctrl:
                controlled_queries += 1

            admitted = ask(sig5[event], state) if is_ctrl else True
            expected_spec = cm.spec_admit(cut, event, avail)
            expected_gate = cm.gate5(mech, cut, event, sig5)
            cm.require(
                admitted == expected_spec,
                f"{mech.name}: spec mismatch at cut={sorted(cut)}, state={state}, "
                f"event={event}: got={admitted}, spec={expected_spec}",
            )
            cm.require(
                admitted == expected_gate,
                f"{mech.name}: gate5 mismatch at cut={sorted(cut)}, state={state}, "
                f"event={event}: got={admitted}, gate5={expected_gate}",
            )

            if admitted:
                next_cut = cut | {event}
                next_state = push(sig5[event], state) if event in mech.senders else state
                nxt = (next_cut, next_state)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)

        if allow_replay:
            for past in sorted(cut & mech.senders):
                replay_checks += 1
                next_state = push(sig5[past], state)
                nxt = (cut, next_state)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)

    return {
        "pairs": len(visited),
        "cuts": cuts,
        "states": states,
        "total_queries": total_queries,
        "controlled_queries": controlled_queries,
        "replay_checks": replay_checks,
    }


def find_cyclic_replay_mismatch(
    mech: cm.Mechanism,
    sig5: dict[str, str],
) -> dict[str, object]:
    """BFS for a shortest mismatch trace when cyclic receives arbitrary past-sender replays."""
    start: tuple[frozenset[str], int] = (frozenset(), 0)
    visited: set[tuple[frozenset[str], int]] = {start}
    queue: deque[tuple[frozenset[str], int, tuple[str, ...]]] = deque([(frozenset(), 0, ())])

    while queue:
        cut, state, trace = queue.popleft()
        avail = cm.available_events(mech, cut)

        for event in sorted(avail):
            admitted = cyclic_ask(sig5[event], state) if event in cm.CONTROLLED else True
            expected_spec = cm.spec_admit(cut, event, avail)
            expected_gate = cm.gate5(mech, cut, event, sig5)
            if admitted != expected_spec or admitted != expected_gate:
                return {
                    "trace": trace,
                    "cut": sorted(cut),
                    "state": state,
                    "event": event,
                    "cyclic": admitted,
                    "spec": expected_spec,
                    "gate5": expected_gate,
                }

        for event in sorted(avail):
            admitted = cyclic_ask(sig5[event], state) if event in cm.CONTROLLED else True
            if admitted:
                next_cut = cut | {event}
                next_state = cyclic_push(sig5[event], state) if event in mech.senders else state
                nxt = (next_cut, next_state)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append((next_cut, next_state, trace + (f"step:{event}",)))

        for past in sorted(cut & mech.senders):
            next_state = cyclic_push(sig5[past], state)
            nxt = (cut, next_state)
            if nxt not in visited:
                visited.add(nxt)
                queue.append((cut, next_state, trace + (f"replay:{past}",)))

    raise RuntimeError(f"{mech.name}: expected a cyclic replay mismatch but none was found")


def trace_cuts(
    mech: cm.Mechanism,
    sig5: dict[str, str],
    start: frozenset[str],
    steps: tuple[str, ...],
) -> tuple[frozenset[str], ...]:
    """Execute a physically enabled, gate5-admitted step sequence and return all visited cuts."""
    cut = start
    cuts = [cut]
    for step in steps:
        avail = cm.available_events(mech, cut)
        cm.require(step in avail, f"{mech.name}: step {step} unavailable at {sorted(cut)}")
        cm.require(
            cm.gate5(mech, cut, step, sig5),
            f"{mech.name}: step {step} rejected by gate5 at {sorted(cut)}",
        )
        cut = cut | {step}
        cuts.append(cut)
    return tuple(cuts)


def pub_snapshots(
    mech: cm.Mechanism,
    cuts: tuple[frozenset[str], ...],
    out_map: dict[str, T],
) -> tuple[frozenset[T], ...]:
    """Compute anonymous public archive snapshots along a cut sequence."""
    return tuple(frozenset(out_map[node] for node in cut if node in mech.senders) for cut in cuts)


def stutter_collapse(snaps: tuple[frozenset[T], ...]) -> tuple[frozenset[T], ...]:
    """Merge consecutive identical archive snapshots."""
    collapsed: list[frozenset[T]] = []
    for snap in snaps:
        if not collapsed or collapsed[-1] != snap:
            collapsed.append(snap)
    return tuple(collapsed)


def one_bit_a_without_s(snaps: tuple[frozenset[T], ...], val_a: T, val_s: T) -> bool:
    """1-bit online detector: remembers whether a's value was ever seen while s's was absent."""
    seen = False
    for snap in snaps:
        if (val_a in snap) and (val_s not in snap):
            seen = True
    return seen


def check_three_outputs(mech: cm.Mechanism, sig5: dict[str, str]) -> dict[str, object]:
    """Verify convey projection, 3^4=81 value maps (with a=b), stale-read collapse, and 1-bit check."""
    cm.require(
        mech.senders.issubset({"a", "b", "q", "s", "k"}),
        f"{mech.name}: unexpected sender outside a,b,q,s,k: {sorted(mech.senders)}",
    )
    cm.require(sig5["a"] == sig5["k"], f"{mech.name}: expected sig5[a] == sig5[k]")

    bg_order = tuple(node for node in mech.topo if node in mech.bg_nodes)
    bg_cut = trace_cuts(mech, sig5, frozenset(), bg_order)[-1]
    pre_cut = trace_cuts(mech, sig5, bg_cut, ("q",))[-1]
    branch_direct = trace_cuts(mech, sig5, pre_cut, ("s", "a"))
    branch_repair = trace_cuts(mech, sig5, pre_cut, ("b", "s", "r", "k"))

    # Concrete convey projection check.
    convey_map = {node: convey(letter) for node, letter in sig5.items()}
    cm.require(
        convey_map["a"] == convey_map["b"] == convey_map["k"] == "receipt"
        and convey_map["q"] == "left"
        and convey_map["s"] == "right",
        f"{mech.name}: unexpected convey projection values",
    )
    conv_d = pub_snapshots(mech, branch_direct, convey_map)
    conv_r = pub_snapshots(mech, branch_repair, convey_map)
    cm.require(conv_d[-1] == conv_r[-1], f"{mech.name}: convey final archives must coincide")
    cm.require(
        stutter_collapse(conv_d) != stutter_collapse(conv_r),
        f"{mech.name}: convey ordered snapshots must separate branches",
    )
    cm.require(
        (not one_bit_a_without_s(conv_d, "receipt", "right"))
        and one_bit_a_without_s(conv_r, "receipt", "right"),
        f"{mech.name}: 1-bit detector failed on convey",
    )
    conv_stale_d = (conv_d[0], conv_d[0]) + conv_d[2:]
    conv_stale_r = (conv_r[0], conv_r[0]) + conv_r[2:]
    cm.require(
        stutter_collapse(conv_stale_d) == stutter_collapse(conv_stale_r),
        f"{mech.name}: convey must become indistinguishable under first-update stale reads",
    )

    # Exhaustive 3^4 = 81 mappings for (a, b, q, s), restricted to a = b (with k = a).
    total_maps = 0
    ab_equal_maps = 0
    separating_maps = 0
    non_separating_maps = 0
    stale_indistinguishable = 0
    one_bit_passed = 0

    for va, vb, vq, vs in product(range(3), repeat=4):
        total_maps += 1
        if va != vb:
            continue
        ab_equal_maps += 1

        out_map = {"a": va, "b": vb, "q": vq, "s": vs, "k": va}
        snaps_d = pub_snapshots(mech, branch_direct, out_map)
        snaps_r = pub_snapshots(mech, branch_repair, out_map)

        cm.require(
            snaps_d[-1] == snaps_r[-1],
            f"{mech.name}: final archives differ for {(va, vb, vq, vs)}",
        )

        separated = stutter_collapse(snaps_d) != stutter_collapse(snaps_r)
        distinct_qas = len({vq, va, vs}) == 3
        cm.require(
            separated == distinct_qas,
            f"{mech.name}: separation iff distinct(q,a,s) failed for {(va, vb, vq, vs)}: "
            f"separated={separated}, distinct={distinct_qas}",
        )

        if separated:
            separating_maps += 1
            bit_d = one_bit_a_without_s(snaps_d, va, vs)
            bit_r = one_bit_a_without_s(snaps_r, va, vs)
            cm.require(
                (not bit_d) and bit_r,
                f"{mech.name}: 1-bit detector failed for separating map {(va, vb, vq, vs)}",
            )
            one_bit_passed += 1
        else:
            non_separating_maps += 1

        stale_d = (snaps_d[0], snaps_d[0]) + snaps_d[2:]
        stale_r = (snaps_r[0], snaps_r[0]) + snaps_r[2:]
        cm.require(
            stutter_collapse(stale_d) == stutter_collapse(stale_r),
            f"{mech.name}: stale first-update read did not collapse branches for {(va, vb, vq, vs)}",
        )
        stale_indistinguishable += 1

    cm.require(total_maps == 81, f"{mech.name}: expected 81 maps, got {total_maps}")
    cm.require(ab_equal_maps == 27, f"{mech.name}: expected 27 a=b maps, got {ab_equal_maps}")
    cm.require(separating_maps == 6, f"{mech.name}: expected 6 separating maps, got {separating_maps}")
    cm.require(
        non_separating_maps == 21,
        f"{mech.name}: expected 21 non-separating maps, got {non_separating_maps}",
    )
    cm.require(
        one_bit_passed == 6 and stale_indistinguishable == 27,
        f"{mech.name}: unexpected 1-bit or stale-read summary counts",
    )

    return {
        "total_maps": total_maps,
        "ab_equal_maps": ab_equal_maps,
        "separating_maps": separating_maps,
        "non_separating_maps": non_separating_maps,
        "one_bit_passed": one_bit_passed,
        "stale_indistinguishable": stale_indistinguishable,
        "convey_direct": [sorted(s) for s in stutter_collapse(conv_d)],
        "convey_repair": [sorted(s) for s in stutter_collapse(conv_r)],
        "convey_stale": [sorted(s) for s in stutter_collapse(conv_stale_d)],
    }


def find_min_fixed_menus(mech: cm.Mechanism, cuts: set[frozenset[str]]) -> int:
    """Independently compute the minimum number of fixed menus over {a, b, r} covering all cuts.

    Checks only necessary static menu coverage against `cm.spec_admit` on physically available
    controlled proposals; online realizability with replay is verified separately by BFS.
    """
    ctrl_items = ("a", "b", "r")
    cm.require(
        set(cm.CONTROLLED) == set(ctrl_items),
        f"{mech.name}: expected controlled items {ctrl_items}, got {sorted(cm.CONTROLLED)}",
    )

    all_menus: tuple[frozenset[str], ...] = tuple(
        frozenset(subset)
        for size in range(len(ctrl_items) + 1)
        for subset in combinations(ctrl_items, size)
    )
    cm.require(len(all_menus) == 8, f"{mech.name}: expected 8 menus, got {len(all_menus)}")

    compatible_per_cut: list[frozenset[frozenset[str]]] = []
    for cut in cuts:
        avail = cm.available_events(mech, cut)
        expected = tuple(
            (event, cm.spec_admit(cut, event, avail))
            for event in sorted(avail)
            if event in cm.CONTROLLED
        )
        compat = frozenset(
            menu
            for menu in all_menus
            if all((event in menu) == admit for event, admit in expected)
        )
        compatible_per_cut.append(compat)

    min_menus: int | None = None
    for size in (1, 2, 3):
        if any(
            all(any(menu in compat for menu in family) for compat in compatible_per_cut)
            for family in combinations(all_menus, size)
        ):
            min_menus = size
            break

    cm.require(
        min_menus == 3,
        f"{mech.name}: expected minimum fixed menu count 3, got {min_menus}",
    )
    return 3


def check_mechanism_stream(mech: cm.Mechanism) -> dict[str, object]:
    """Run both online-panel and 3-output checks on one anchored finite background."""
    sig5 = cm.compute_signals5(mech)

    cyc = explore_receiver(mech, sig5, 0, cyclic_push, cyclic_ask, allow_replay=False)
    rep = explore_receiver(mech, sig5, "none", replay_push, replay_ask, allow_replay=True)
    tuned = explore_receiver(mech, sig5, "none", replay_push, tuned_ask, allow_replay=True)

    cm.require(
        len(cyc["states"]) == 4,
        f"{mech.name}: cyclic must reach all 4 states, got {sorted(cyc['states'])}",
    )
    cm.require(
        len(rep["states"]) == 7,
        f"{mech.name}: replay must reach all 7 states, got {sorted(rep['states'])}",
    )
    cm.require(
        cyc["cuts"] == rep["cuts"],
        f"{mech.name}: controlled reachable cuts differ between cyclic and replay",
    )
    cm.require(
        tuned["cuts"] == rep["cuts"],
        f"{mech.name}: controlled reachable cuts differ between tuned and replay",
    )
    cm.require(
        tuned["pairs"] == rep["pairs"],
        f"{mech.name}: reachable (cut, state) pair count differs between tuned ({tuned['pairs']}) and replay ({rep['pairs']})",
    )
    cm.require(
        tuned["replay_checks"] == rep["replay_checks"],
        f"{mech.name}: replay check count differs between tuned ({tuned['replay_checks']}) and replay ({rep['replay_checks']})",
    )
    tuned_modes = {select_mode(state) for state in tuned["states"]}
    cm.require(
        tuned_modes == {"low", "two", "root"},
        f"{mech.name}: tuned must use all 3 modes across reachable states, got {sorted(tuned_modes)}",
    )

    min_menus = find_min_fixed_menus(mech, rep["cuts"])

    mismatch = find_cyclic_replay_mismatch(mech, sig5)
    outputs = check_three_outputs(mech, sig5)

    return {
        "name": mech.name,
        "cuts": len(cyc["cuts"]),
        "cyclic_pairs": cyc["pairs"],
        "cyclic_states": len(cyc["states"]),
        "cyclic_queries": cyc["total_queries"],
        "cyclic_ctrl_queries": cyc["controlled_queries"],
        "replay_pairs": rep["pairs"],
        "replay_states": len(rep["states"]),
        "replay_queries": rep["total_queries"],
        "replay_ctrl_queries": rep["controlled_queries"],
        "replay_checks": rep["replay_checks"],
        "min_menus": min_menus,
        "mismatch": mismatch,
        "outputs": outputs,
    }


def main() -> None:
    """Run all streaming-panel and 3-output finite checks and print PASS / COUNTEREXAMPLE report."""
    mechanisms = cm.build_backgrounds()
    results = [check_mechanism_stream(mech) for mech in mechanisms]

    print("=== PASS: Online Streaming Panels (cyclic 4-state once; replay 7-state with replays) ===")
    for res in results:
        print(
            f"[{res['name']}] cuts={res['cuts']} (cyclic==replay) | "
            f"cyclic: states={res['cyclic_states']}/4 pairs={res['cyclic_pairs']} "
            f"queries={res['cyclic_queries']} (ctrl={res['cyclic_ctrl_queries']}) | "
            f"replay: states={res['replay_states']}/7 pairs={res['replay_pairs']} "
            f"queries={res['replay_queries']} (ctrl={res['replay_ctrl_queries']}) "
            f"replay_edges={res['replay_checks']} | "
            f"min_menus={res['min_menus']}"
        )

    print("=== COUNTEREXAMPLE: Cyclic 4-State Under Past-Sender Replay ===")
    for res in results:
        mm = res["mismatch"]
        print(
            f"[{res['name']}] trace={' -> '.join(mm['trace'])} | "
            f"cut={mm['cut']} state={mm['state']} event={mm['event']} "
            f"cyclic={mm['cyclic']} vs spec={mm['spec']}, gate5={mm['gate5']}"
        )

    print("=== PASS / COUNTEREXAMPLE: Public 3-Output Projection & 3^4=81 Enumeration (a=b) ===")
    for res in results:
        out = res["outputs"]
        print(
            f"[{res['name']}] PASS convey: direct={out['convey_direct']} != "
            f"repair={out['convey_repair']} | "
            f"maps: {out['separating_maps']}/{out['ab_equal_maps']} (of {out['total_maps']}) "
            f"separate iff distinct(q,a,s), 1-bit={out['one_bit_passed']}/6 | "
            f"COUNTEREXAMPLE: {out['non_separating_maps']}/27 non-distinct fail; "
            f"stale first-update collapses {out['stale_indistinguishable']}/27 "
            f"(convey->{out['convey_stale']})"
        )

    print(
        "NOTE: Synthetic finite-model check over 4 concrete backgrounds and artificial 3^4 maps; "
        "not a formal proof or theoretical basis (see Lean proofs in CyclicPanel, ReplayPanel, ThreeOutputs)."
    )


if __name__ == "__main__":
    main()
