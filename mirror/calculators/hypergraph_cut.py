"""Rebuild cuts in conjunctive dependency hypergraphs.

Python reference calculator for the semantics of
``formal/Dao/Alignment/Theory/HypergraphRegen.lean``. A node ``y`` is
rebuilt once every prerequisite of at least one of its rules is present.
``closure`` is the least fixed point of ``present | rebuild_step``.
``withstands`` checks persistence under repeated correlated fault masks.

This file has not been proved equivalent to the Lean module. It only gives
exact answers for the finite graphs it is handed, and it cannot invent rules
that the graph does not already contain. A missing alternative route stays
missing.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Mapping
from itertools import combinations

Node = Hashable
Rules = Mapping[Node, Iterable[Iterable[Node]]]


def _normalize(rules: Rules) -> dict[Node, list[frozenset]]:
    out: dict[Node, list[frozenset]] = {}
    for node, edges in rules.items():
        out[node] = [frozenset(e) for e in edges]
    return out


def closure(rules: Rules, present: Iterable[Node]) -> frozenset:
    """Least fixed point of ``S | {y : some rule of y has all prerequisites in S}``.

    A rule with no prerequisites rebuilds its node from nothing. Nodes that
    have no rule can only come from ``present``.
    """
    rules = _normalize(rules)
    have = set(present)
    # Each rule counts its prerequisites that are still absent. A node is
    # decremented once per rule, when it first becomes available.
    waiting: dict[Node, list[tuple[Node, int]]] = {}
    missing: dict[tuple[Node, int], int] = {}
    queue: list[Node] = []
    for node, edges in rules.items():
        for i, edge in enumerate(edges):
            need = [x for x in edge if x not in have]
            missing[node, i] = len(need)
            for x in need:
                waiting.setdefault(x, []).append((node, i))
    for (node, i), n in missing.items():
        if n == 0 and node not in have:
            have.add(node)
            queue.append(node)
    while queue:
        x = queue.pop()
        for node, i in waiting.get(x, ()):
            missing[node, i] -= 1
            if missing[node, i] == 0 and node not in have:
                have.add(node)
                queue.append(node)
    return frozenset(have)


_closure = closure


def rebuildable(rules: Rules, present: Iterable[Node], target: Node) -> bool:
    return target in _closure(rules, present)


def essential_cut(rules: Rules, present: Iterable[Node], target: Node) -> frozenset:
    """Other nodes whose single loss means ``target`` cannot be rebuilt.

    The question is about rebuilding, so ``target`` itself is first removed
    from the sources. A lost node can still come back if some rule rebuilds
    it from what remains.
    """
    present = frozenset(present) - {target}
    if not rebuildable(rules, present, target):
        return frozenset()
    return frozenset(v for v in present if not rebuildable(rules, present - {v}, target))


def shared_cut(rules: Rules, present: Iterable[Node], targets: Iterable[Node]) -> frozenset:
    """Nodes whose single loss collapses every listed target together."""
    present = frozenset(present)
    cuts = [essential_cut(rules, present, t) for t in targets]
    if not cuts:
        return frozenset()
    out = cuts[0]
    for c in cuts[1:]:
        out &= c
    return out


def min_cut(rules: Rules, present: Iterable[Node], target: Node, max_size: int = 4) -> frozenset | None:
    """A smallest set of present nodes whose joint loss blocks ``target``.

    Exhaustive up to ``max_size``. Returns ``None`` when no cut of that size
    exists. Intended for small audit graphs only.
    """
    present = frozenset(present) - {target}
    if not rebuildable(rules, present, target):
        return frozenset()
    pool = sorted(present, key=repr)
    for k in range(1, max_size + 1):
        for cut in combinations(pool, k):
            if not rebuildable(rules, present - set(cut), target):
                return frozenset(cut)
    return None


def rebuild_depth(rules: Rules, present: Iterable[Node], target: Node) -> int | None:
    """Kleene round in which ``target`` first enters the closure (0 if present)."""
    rules = _normalize(rules)
    have = set(present)
    if target in have:
        return 0
    rounds = 0
    while True:
        rounds += 1
        new = {y for y, edges in rules.items() if y not in have and any(e <= have for e in edges)}
        if not new:
            return None
        have |= new
        if target in have:
            return rounds


def withstands(rules: Rules, initial: Iterable[Node], faults: Mapping[str, Iterable[Node]],
               target: Node | None = None, limit: int = 4096) -> dict:
    """Does every finite word of faults leave ``target`` (or a nonempty set)?

    Each fault removes its listed nodes, then the survivors regenerate to
    their closure. Returns the shortest failing word, ``None`` if there is
    none, or ``unknown`` if more than ``limit`` states would be explored.
    """
    masks = {name: frozenset(nodes) for name, nodes in faults.items()}

    def alive(state: frozenset) -> bool:
        return bool(state) if target is None else target in state

    start = _closure(rules, initial)
    if not alive(start):
        return {"kind": "exact", "failure": []}
    queue = [start]
    link: dict[frozenset, tuple[str, frozenset] | None] = {start: None}
    for state in queue:
        for name in sorted(masks):
            child = _closure(rules, state - masks[name])
            if child in link:
                continue
            if len(link) >= limit:
                return {"kind": "unknown", "limit": limit}
            link[child] = (name, state)
            if not alive(child):
                word = []
                cur = child
                while link[cur] is not None:
                    fault, cur = link[cur]
                    word.append(fault)
                return {"kind": "exact", "failure": word[::-1]}
            queue.append(child)
    return {"kind": "exact", "failure": None}


def capped_step(rules: Rules, state: Iterable[Node], cap: int, priority: Mapping[Node, int]) -> frozenset:
    """One regeneration round under a carrying capacity.

    Survivors and their immediate rebuilds compete for ``cap`` slots. Lower
    ``priority`` values win and ties break by ``repr``. This drops the free
    spawning assumption, so adding a node can crowd out a rebuild route.
    """
    rules = _normalize(rules)
    have = frozenset(state)
    born = {y for y, edges in rules.items() if any(e <= have for e in edges)}
    pool = sorted(have | born, key=lambda v: (priority.get(v, 0), repr(v)))
    return frozenset(pool[:cap])


def withstands_capped(rules: Rules, initial: Iterable[Node], faults: Mapping[str, Iterable[Node]],
                      cap: int, priority: Mapping[Node, int], target: Node | None = None,
                      limit: int = 4096) -> dict:
    """Like ``withstands`` with one capped regeneration round after each fault."""
    masks = {name: frozenset(nodes) for name, nodes in faults.items()}

    def alive(state: frozenset) -> bool:
        return bool(state) if target is None else target in state

    start = frozenset(sorted(initial, key=lambda v: (priority.get(v, 0), repr(v)))[:cap])
    if not alive(start):
        return {"kind": "exact", "failure": []}
    queue = [start]
    link: dict[frozenset, tuple[str, frozenset] | None] = {start: None}
    for state in queue:
        for name in sorted(masks):
            child = capped_step(rules, state - masks[name], cap, priority)
            if child in link:
                continue
            if len(link) >= limit:
                return {"kind": "unknown", "limit": limit}
            link[child] = (name, state)
            if not alive(child):
                word = []
                cur = child
                while link[cur] is not None:
                    fault, cur = link[cur]
                    word.append(fault)
                return {"kind": "exact", "failure": word[::-1]}
            queue.append(child)
    return {"kind": "exact", "failure": None}


def regeneration_cut(packages: Mapping[Node, Iterable[Node]], root: Node,
                     regenerable: Mapping[Node, bool]) -> dict:
    """Single-fault regeneration cut of a resolved dependency graph.

    ``packages[p]`` lists the packages that the resolved version of ``p``
    needs, all of them together (one conjunctive rule). A fault on ``q``
    removes its resolved version. ``q`` can come back only if
    ``regenerable[q]`` is true, meaning every parent's requirement admits a
    replacement release with the same prerequisites. Returns the packages
    whose single fault blocks ``root`` and the rebuild depth of ``root``.
    """
    # ("cur", p) is the resolved release and ("alt", p) an admitted
    # replacement. Both are sources with no rule, so a removed release stays
    # removed. Building p needs one release together with every dependency.
    rules: dict[Node, list[list[Node]]] = {}
    present: set[Node] = set()
    for p, deps in packages.items():
        needs = [("pkg", d) for d in deps]
        present.add(("cur", p))
        rules[("pkg", p)] = [[("cur", p), *needs]]
        if regenerable.get(p, False):
            present.add(("alt", p))
            rules[("pkg", p)].append([("alt", p), *needs])
    target = ("pkg", root)
    blocked = []
    for p in packages:
        if p == root:
            continue
        if not rebuildable(rules, present - {("cur", p)}, target):
            blocked.append(p)
    return {"cut": sorted(blocked, key=repr), "size": len(blocked),
            "depth": rebuild_depth(rules, present, target)}
