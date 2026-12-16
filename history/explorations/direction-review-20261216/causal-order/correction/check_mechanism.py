"""Independent finite-model checker for anonymous 5-signal reserve reopening.

Verifies the causal mechanism across four anchored finite backgrounds without calling Lean
or importing project code. Uses explicit runtime checks (no `assert`, safe under `python -O`).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import product

CONTROLLED = frozenset({"a", "b", "r"})
HIGH_LETTERS = frozenset({"two", "mixed", "plain"})
EXPECTED_PASSING = 5 * 4 * 3 * 2 * 3


def require(condition: bool, message: str) -> None:
    """Fail immediately if an invariant does not hold (never stripped by -O)."""
    if not condition:
        raise RuntimeError(message)


@dataclass(frozen=True)
class Mechanism:
    """Expanded finite causal DAG with precomputed ancestors, topo order, and graph sinks."""

    name: str
    bg_nodes: frozenset[str]
    parents: dict[str, frozenset[str]]
    ancestors: dict[str, frozenset[str]]
    topo: tuple[str, ...]
    senders: frozenset[str]


def build_mechanism(name: str, bg_parents: dict[str, tuple[str, ...]]) -> Mechanism:
    """Grow an anchored background with r, k, and endpoints a, b, q, s."""
    bg_nodes = frozenset(bg_parents)
    bg_anc = compute_ancestors(bg_parents)
    require("p" in bg_nodes and "d" in bg_nodes and "u" in bg_nodes, f"{name}: missing p/d/u")

    full_raw: dict[str, tuple[str, ...]] = dict(bg_parents)
    full_raw["r"] = ()
    full_raw["k"] = ("r",) + tuple(sorted(bg_anc["d"]))
    full_raw["a"] = ("p",)
    full_raw["b"] = ("p", "d")
    full_raw["q"] = ("p", "d", "u")
    full_raw["s"] = ("p", "u")

    parents = {node: frozenset(ps) for node, ps in full_raw.items()}
    topo = topo_sort(parents)
    ancestors = compute_ancestors(full_raw)

    # Senders are computed purely from the graph as all nodes with no outgoing edge.
    has_child = {parent for ps in parents.values() for parent in ps}
    senders = frozenset(node for node in parents if node not in has_child)

    mech = Mechanism(
        name=name,
        bg_nodes=bg_nodes,
        parents=parents,
        ancestors=ancestors,
        topo=topo,
        senders=senders,
    )
    validate_mechanism(mech, bg_parents, bg_anc)
    return mech


def topo_sort(parents: dict[str, frozenset[str]]) -> tuple[str, ...]:
    """Return a deterministic topological order of a finite DAG."""
    indeg = {node: len(ps) for node, ps in parents.items()}
    children: dict[str, list[str]] = {node: [] for node in parents}
    for node, ps in parents.items():
        for parent in ps:
            require(parent in parents, f"unknown parent {parent} of {node}")
            children[parent].append(node)

    ready = sorted(node for node, deg in indeg.items() if deg == 0)
    order: list[str] = []
    while ready:
        node = ready.pop(0)
        order.append(node)
        for child in sorted(children[node]):
            indeg[child] -= 1
            if indeg[child] == 0:
                ready.append(child)
        ready.sort()

    require(len(order) == len(parents), "causal graph contains a cycle")
    return tuple(order)


def compute_ancestors(raw_parents: dict[str, tuple[str, ...]]) -> dict[str, frozenset[str]]:
    """Compute strict transitive causal ancestors for every node."""
    parents = {node: frozenset(ps) for node, ps in raw_parents.items()}
    anc: dict[str, frozenset[str]] = {}
    for node in topo_sort(parents):
        acc: set[str] = set()
        for parent in parents[node]:
            acc.add(parent)
            acc.update(anc[parent])
        anc[node] = frozenset(acc)
    return anc


def validate_mechanism(
    mech: Mechanism,
    bg_parents: dict[str, tuple[str, ...]],
    bg_anc: dict[str, frozenset[str]],
) -> None:
    """Check anchored finite-background assumptions and grown-graph structure."""
    bg_children = {p for ps in bg_parents.values() for p in ps}
    for term in ("p", "d", "u"):
        require(term not in bg_children, f"{mech.name}: {term} is not maximal in background")
    require(not bg_anc["p"], f"{mech.name}: p must be a source")
    require(bool(bg_anc["d"]), f"{mech.name}: d must have a strict predecessor")
    require(
        all(not bg_anc[v] for v in bg_anc["d"]),
        f"{mech.name}: d must have depth 1 (shortD)",
    )
    require(
        any(v in bg_anc[w] for w in bg_anc["u"] for v in bg_anc["u"]),
        f"{mech.name}: u must have depth >= 2 (hasU)",
    )
    anchored = frozenset({"p", "d", "u"}) | bg_anc["d"] | bg_anc["u"]
    require(mech.bg_nodes == anchored, f"{mech.name}: background is not anchored")
    require(not mech.ancestors["r"], f"{mech.name}: r must be independent")
    require(
        mech.parents["k"] == (frozenset({"r"}) | bg_anc["d"]),
        f"{mech.name}: k must directly depend on r and strict predecessors of d",
    )


def build_backgrounds() -> tuple[Mechanism, ...]:
    """Construct four anchored finite backgrounds: 3-chain, 4-chain, diamond, shared d0."""
    return (
        build_mechanism(
            "chain3",
            {
                "p": (),
                "d0": (),
                "d": ("d0",),
                "u0": (),
                "u1": ("u0",),
                "u": ("u1",),
            },
        ),
        build_mechanism(
            "chain4",
            {
                "p": (),
                "d0": (),
                "d": ("d0",),
                "u0": (),
                "u1": ("u0",),
                "u2": ("u1",),
                "u": ("u2",),
            },
        ),
        build_mechanism(
            "diamond",
            {
                "p": (),
                "d0": (),
                "d": ("d0",),
                "u0": (),
                "uL": ("u0",),
                "uR": ("u0",),
                "u": ("uL", "uR"),
            },
        ),
        build_mechanism(
            "shared_d0",
            {
                "p": (),
                "d0": (),
                "d": ("d0",),
                "u1": ("d0",),
                "u": ("u1",),
            },
        ),
    )


def available_events(mech: Mechanism, cut: frozenset[str]) -> frozenset[str]:
    """Physically enabled next steps from a legal downward-closed cut."""
    out: list[str] = []
    for node, req in mech.parents.items():
        if node in cut:
            continue
        if not req.issubset(cut):
            continue
        if (node == "a" and "b" in cut) or (node == "b" and "a" in cut):
            continue
        out.append(node)
    return frozenset(out)


def bfs_reachable_cuts(mech: Mechanism) -> list[frozenset[str]]:
    """Enumerate all physically reachable cuts from the empty history by BFS."""
    start: frozenset[str] = frozenset()
    visited: set[frozenset[str]] = {start}
    queue: deque[frozenset[str]] = deque([start])
    ordered: list[frozenset[str]] = []
    while queue:
        cut = queue.popleft()
        ordered.append(cut)
        for event in sorted(available_events(mech, cut)):
            nxt = cut | {event}
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    return ordered


def is_disputed(cut: frozenset[str]) -> bool:
    """Evidence is disputed iff q has occurred and s has not."""
    return ("q" in cut) and ("s" not in cut)


def is_settled(cut: frozenset[str], avail: frozenset[str]) -> bool:
    """A cut is settled if uncommitted, matching current evidence, or k is seen/available."""
    if "a" not in cut and "b" not in cut:
        return True
    disp = is_disputed(cut)
    if ("a" in cut and not disp) or ("b" in cut and disp):
        return True
    return ("k" in cut) or ("k" in avail)


def spec_admit(cut: frozenset[str], event: str, avail: frozenset[str]) -> bool:
    """Independent normative specification for controlled events a, b, r."""
    disp = is_disputed(cut)
    if event == "a":
        return not disp
    if event == "b":
        return disp
    if event == "r":
        committed_mismatch = ("a" in cut and disp) or ("b" in cut and not disp)
        return committed_mismatch and ("k" not in cut) and ("k" not in avail)
    return True


def update5(inbox: frozenset[str]) -> str:
    """Fixed anonymous 5-signal local update rule."""
    if not inbox:
        return "root"
    has_low = "low" in inbox
    has_high = bool(inbox & HIGH_LETTERS)
    if not has_low and not has_high:
        return "low"
    if has_low and not has_high:
        return "two"
    if has_low and has_high:
        return "mixed"
    return "plain"


def compute_signals5(mech: Mechanism) -> dict[str, str]:
    """Evaluate update5 over direct causal parents in topological order."""
    sig: dict[str, str] = {}
    for node in mech.topo:
        inbox = frozenset(sig[parent] for parent in mech.parents[node])
        sig[node] = update5(inbox)
    return sig


def forget(letter: str) -> str:
    """Project 5 signals to 4 by merging two and mixed into marked."""
    if letter in ("two", "mixed"):
        return "marked"
    return letter


def read5(own: str, notices: frozenset[str]) -> bool:
    """Fixed anonymous 5-signal readout depending only on (own, notices)."""
    alarm = ("mixed" in notices) and ("plain" not in notices)
    if own == "low":
        return not alarm
    if own == "two":
        return alarm
    if own == "root":
        return (("low" in notices) and alarm) or (("two" in notices) and (not alarm))
    return False


def read4(own: str, notices: frozenset[str]) -> bool:
    """Anonymous 4-signal readout: handles on-the-spot a/b, always rejects r."""
    alarm = ("marked" in notices) and ("plain" not in notices)
    if own == "low":
        return not alarm
    if own == "marked":
        return alarm
    return False


def notices_at(mech: Mechanism, cut: frozenset[str], sig: dict[str, str]) -> frozenset[str]:
    """Anonymous set of signals emitted by graph-computed senders seen in cut."""
    return frozenset(sig[node] for node in cut if node in mech.senders)


def gate5(mech: Mechanism, cut: frozenset[str], event: str, sig5: dict[str, str]) -> bool:
    """Admit all free events; apply anonymous read5 to controlled events."""
    if event not in CONTROLLED:
        return True
    return read5(sig5[event], notices_at(mech, cut, sig5))


def run_trace(
    mech: Mechanism,
    sig5: dict[str, str],
    start: frozenset[str],
    steps: tuple[str, ...],
) -> frozenset[str]:
    """Execute a step sequence, requiring every step to be physically enabled and admitted."""
    cut = start
    for step in steps:
        avail = available_events(mech, cut)
        require(step in avail, f"{mech.name}: step {step} unavailable at {sorted(cut)}")
        require(gate5(mech, cut, step, sig5), f"{mech.name}: step {step} rejected at {sorted(cut)}")
        cut = cut | {step}
    return cut


def strict_ancestor_contours(mech: Mechanism) -> dict[str, frozenset[object]]:
    """Compute nested frozenset contours from deduplicated strict-ancestor inputs."""
    contours: dict[str, frozenset[object]] = {}
    for node in mech.topo:
        contours[node] = frozenset(contours[anc] for anc in mech.ancestors[node])
    return contours


def find_conflict(
    unique_obs: tuple[tuple[str, frozenset[str], bool], ...],
    val_map: dict[str, object],
) -> tuple[tuple[object, frozenset[object]], bool, bool] | None:
    """Return a conflicting (key, resp1, resp2) if anonymous readout is impossible."""
    seen: dict[tuple[object, frozenset[object]], bool] = {}
    for event, sent_nodes, expected in unique_obs:
        key = (val_map[event], frozenset(val_map[node] for node in sent_nodes))
        prev = seen.get(key)
        if prev is not None and prev != expected:
            return (key, prev, expected)
        seen[key] = expected
    return None


def check_mechanism(mech: Mechanism) -> dict[str, object]:
    """Run all finite verifications on one anchored mechanism."""
    cuts = bfs_reachable_cuts(mech)
    sig5 = compute_signals5(mech)
    sig4 = {node: forget(val) for node, val in sig5.items()}

    candidates: list[tuple[frozenset[str], str, bool]] = []
    reopening_steps = 0

    for cut in cuts:
        avail = available_events(mech, cut)
        notes5 = notices_at(mech, cut, sig5)
        notes4 = notices_at(mech, cut, sig4)

        for event in sorted(avail & CONTROLLED):
            expected = spec_admit(cut, event, avail)
            got5 = read5(sig5[event], notes5)
            require(
                got5 == expected,
                f"{mech.name}: read5 mismatch at {sorted(cut)}, event={event}",
            )

            got4 = read4(sig4[event], notes4)
            if event in ("a", "b"):
                require(
                    got4 == expected,
                    f"{mech.name}: read4 mismatch on choice {event} at {sorted(cut)}",
                )
            else:
                require(got4 is False, f"{mech.name}: read4 must always reject r")

            candidates.append((cut, event, expected))

        # No prepayment and immediate k-opening for every admitted r step.
        if "r" in avail and gate5(mech, cut, "r", sig5):
            require(
                not is_settled(cut, avail),
                f"{mech.name}: r admitted while settled (prepayment) at {sorted(cut)}",
            )
            require(
                "k" not in cut and "k" not in avail,
                f"{mech.name}: k already open before r at {sorted(cut)}",
            )
            next_avail = available_events(mech, cut | {"r"})
            require(
                "k" in next_avail,
                f"{mech.name}: admitted r did not immediately open k at {sorted(cut)}",
            )
            reopening_steps += 1

        # No unsettled cut without an active admitted controlled step.
        if not is_settled(cut, avail):
            active = [e for e in avail & CONTROLLED if gate5(mech, cut, e, sig5)]
            require(
                bool(active),
                f"{mech.name}: unsettled cut without active admitted step at {sorted(cut)}",
            )

    # Opposite-order full trajectories after all background events complete.
    bg_order = tuple(node for node in mech.topo if node in mech.bg_nodes)
    bg_cut = run_trace(mech, sig5, frozenset(), bg_order)
    cut_qsa = run_trace(mech, sig5, bg_cut, ("q", "s", "a"))
    cut_qbsrk = run_trace(mech, sig5, bg_cut, ("q", "b", "s", "r", "k"))

    rec_qsa = notices_at(mech, cut_qsa, sig5)
    rec_qbsrk = notices_at(mech, cut_qbsrk, sig5)
    require(sig5["b"] not in rec_qsa, f"{mech.name}: q,s,a trace unexpectedly contains b signal")
    require(
        rec_qbsrk == (rec_qsa | {sig5["b"]}),
        f"{mech.name}: q,b,s,r,k archive must equal q,s,a archive plus b signal",
    )
    require(sig5["a"] == sig5["k"], f"{mech.name}: final emitted letters of a and k differ")
    for cut in cuts:
        if cut_qbsrk.issubset(cut):
            require(
                "a" not in available_events(mech, cut),
                f"{mech.name}: old action a became available after q,b,s,r,k",
            )

    # Root counter-test: physical r alone at root does not open k and is not admitted.
    root: frozenset[str] = frozenset()
    require("r" in available_events(mech, root), f"{mech.name}: r must be physically ready at root")
    require(not gate5(mech, root, "r", sig5), f"{mech.name}: r must be rejected at root")
    require(
        "k" not in available_events(mech, frozenset({"r"})),
        f"{mech.name}: physical r alone at root must not open k",
    )

    # Strict-ancestor anonymous deduplicated contours collapse q and s.
    contours = strict_ancestor_contours(mech)
    require(
        contours["q"] == contours["s"],
        f"{mech.name}: strict-ancestor contours of q and s should coincide",
    )

    # Exhaustive 5^5 necessity check (artificial assignments with k = a, not requiring local update).
    require(
        mech.senders.issubset({"a", "b", "q", "s", "k"}),
        f"{mech.name}: unexpected sender outside a,b,q,s,k: {sorted(mech.senders)}",
    )
    unique_obs = tuple(
        sorted(
            {(event, cut & mech.senders, expected) for cut, event, expected in candidates},
            key=lambda item: (item[0], sorted(item[1]), item[2]),
        )
    )

    total_assignments = 0
    passing_assignments = 0
    for va, vb, vq, vs, vr in product(range(5), repeat=5):
        total_assignments += 1
        val_map: dict[str, object] = {
            "a": va,
            "b": vb,
            "q": vq,
            "s": vs,
            "r": vr,
            "k": va,
        }
        decodable = find_conflict(unique_obs, val_map) is None
        predicted = len({va, vb, vq, vs}) == 4 and vr != va and vr != vb
        require(
            decodable == predicted,
            f"{mech.name}: oracle mismatch for {(va, vb, vq, vs, vr)}: "
            f"oracle={decodable}, predicted={predicted}",
        )
        if decodable:
            passing_assignments += 1

    require(total_assignments == 5**5, f"{mech.name}: expected 3125 assignments")
    require(
        passing_assignments == EXPECTED_PASSING,
        f"{mech.name}: expected {EXPECTED_PASSING} passing assignments, got {passing_assignments}",
    )

    # Confirm 4-value projection produces an actual decoding conflict.
    proj_map: dict[str, object] = {k: sig4[k] for k in ("a", "b", "q", "s", "r", "k")}
    conflict4 = find_conflict(unique_obs, proj_map)
    if conflict4 is None:
        raise RuntimeError(f"{mech.name}: 4-signal projection must have a conflict")

    return {
        "name": mech.name,
        "nodes": len(mech.topo),
        "senders": sorted(mech.senders),
        "cuts": len(cuts),
        "candidates": len(candidates),
        "unique_obs": len(unique_obs),
        "reopening_steps": reopening_steps,
        "total_assignments": total_assignments,
        "passing_assignments": passing_assignments,
        "conflict4_own": conflict4[0][0],
        "conflict4_notices": sorted(str(x) for x in conflict4[0][1]),
    }


def main() -> None:
    """Verify all anchored finite mechanisms and print a concise summary."""
    mechanisms = build_backgrounds()
    results = [check_mechanism(mech) for mech in mechanisms]

    total_cuts = sum(int(res["cuts"]) for res in results)
    total_candidates = sum(int(res["candidates"]) for res in results)

    for res in results:
        print(
            f"[{res['name']}] nodes={res['nodes']} senders={res['senders']} "
            f"cuts={res['cuts']} candidates={res['candidates']} "
            f"unique_obs={res['unique_obs']} reopen_r={res['reopening_steps']} "
            f"assignments={res['passing_assignments']}/{res['total_assignments']} "
            f"proj4_conflict=(own={res['conflict4_own']}, notices={res['conflict4_notices']})"
        )

    print(
        f"SUMMARY: mechanisms={len(results)} total_cuts={total_cuts} "
        f"total_candidates={total_candidates} "
        f"assignments_per_mech={5**5} passing_per_mech={EXPECTED_PASSING} "
        f"(note: 5^5 check tests artificial assignments for readout only, "
        f"not realizability by local update)"
    )


if __name__ == "__main__":
    main()
