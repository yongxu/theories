"""Finite exhaustive check of ProcessOrder and word-vs-state separation.

Directly enumerates locally ordered strict partial orders on the possible event
domain (size <= 3, since max depth is 3 and every finite poset has a full
linearization) for 4-state {a, b} DAGs (4^6 = 4096) and prefix-closed <=1-each
{a, b, c} word sets (1000). Mathematical check only, no empirical inference.
"""
from functools import lru_cache
from itertools import product

DAG_EDGES = tuple((i, j) for i in range(4) for j in range(i + 1, 4))
ACTION_SUBSETS = ((), ("a",), ("b",), ("a", "b"))
ACTIONS_A, ACTIONS_B = ("a", "b"), ("a", "b", "c")


def le_vec(u, v):
    return all(x <= y for x, y in zip(u, v))


def frontier_events(word, dom, preds):
    ready = []
    for event in dom:
        action, idx = event
        if idx >= word.count(action) and all(k < word.count(p) for p, k in preds[event]):
            ready.append(event)
    return frozenset(ready)


def accepted_words(dom, preds):
    seen, stack = {()}, [()]
    while stack:
        word = stack.pop()
        for a, k in frontier_events(word, dom, preds):
            if k != word.count(a):
                raise RuntimeError(("local order violated", dom, word, (a, k)))
            nxt = word + (a,)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return frozenset(seen)


@lru_cache(maxsize=None)
def local_posets(dom):
    """All locally ordered strict partial orders on `dom`, cached by domain."""
    n = len(dom)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    same_action = [
        (i, j)
        for i in range(n)
        for j in range(n)
        if dom[i][0] == dom[j][0] and dom[i][1] < dom[j][1]
    ]
    out = []
    for mask in range(1 << len(pairs)):
        edges = {pairs[k] for k in range(len(pairs)) if mask & (1 << k)}
        if any(i == j for i, j in edges) or not all(p in edges for p in same_action):
            continue
        transitive = all(
            (i, k) in edges
            for i, j in edges
            for j2, k in edges
            if j == j2
        )
        if not transitive:
            continue
        preds = {
            dom[j]: frozenset(dom[i] for i in range(n) if (i, j) in edges)
            for j in range(n)
        }
        out.append((preds, accepted_words(dom, preds)))
    return tuple(out)


def check_process(label, actions, reachable, enabled):
    words = frozenset(w for w, _ in reachable)
    word_en = {w: frozenset(a for a in actions if w + (a,) in words) for w in words}
    dom = tuple(sorted({
        (a, k)
        for w in words
        for a in actions
        for k in range(w.count(a))
    }))

    required = {}
    for a, k in dom:
        enabling = [w for w in words if w.count(a) == k and a in word_en[w]]
        if not enabling:
            raise RuntimeError(("missing enabling prefix", label, (a, k)))
        required[(a, k)] = frozenset(
            (p, m) for p, m in dom if all(m < w.count(p) for w in enabling)
        )

    # Independent existence and canonical uniqueness check over locally ordered strict posets.
    word_poset = False
    state_poset = False
    candidates = local_posets(dom) if len(dom) <= 3 else ()
    for preds, acc in candidates:
        word_ok = acc == words
        if word_ok and preds != required:
            raise RuntimeError(("non-canonical transitive poset", label, preds, required))
        state_ok = all(
            frozenset((a, w.count(a)) for a in enabled[t])
            == frontier_events(w, dom, preds)
            for w, t in reachable
        )
        if state_ok and not word_ok:
            raise RuntimeError(("state frontier missed word set", label))
        word_poset = word_poset or word_ok
        state_poset = state_poset or state_ok

    vecs = {w: tuple(w.count(a) for a in actions) for w in words}
    vec_set = set(vecs.values())
    meet_closed = all(
        tuple(min(x, y) for x, y in zip(u, v)) in vec_set
        for u in vec_set
        for v in vec_set
    )
    persistent = all(
        a in enabled[u]
        for w, t in reachable
        for v, u in reachable
        if le_vec(vecs[w], vecs[v])
        for a in enabled[t]
        if w.count(a) == v.count(a)
    )
    word_persistent = all(
        a in word_en[v]
        for w in words
        for v in words
        if le_vec(vecs[w], vecs[v])
        for a in word_en[w]
        if w.count(a) == v.count(a)
    )
    uniform = all(enabled[t] == word_en[w] for w, t in reachable)

    # Minimal enabling histories: disjunctive frontier <-> Persistent, uniqueness <-> MeetClosed.
    mins = {}
    for a, k in dom:
        cands = {
            vecs[w]
            for w, t in reachable
            if w.count(a) == k and a in enabled[t]
        }
        mins[(a, k)] = frozenset(
            c for c in cands if not any(d != c and le_vec(d, c) for d in cands)
        )
    disjunctive = all(
        (a in enabled[t]) == any(le_vec(m, vecs[w]) for m in mins.get((a, w.count(a)), ()))
        for w, t in reachable
        for a in actions
    )
    unique_min = all(len(ms) <= 1 for ms in mins.values())

    checks = [
        ("state_poset == persistent & meet_closed", state_poset, persistent and meet_closed),
        ("word_poset == word_persistent & meet_closed", word_poset, word_persistent and meet_closed),
        ("state_poset == word_poset & uniform", state_poset, word_poset and uniform),
        ("persistent == word_persistent & uniform", persistent, word_persistent and uniform),
        ("disjunctive == persistent", disjunctive, persistent),
    ]
    if persistent:
        checks.append(("unique_min == meet_closed (under persistent)", unique_min, meet_closed))
    for name, lhs, rhs in checks:
        if lhs != rhs:
            raise RuntimeError((name, label, lhs, rhs))
    return word_poset, state_poset


def family_a_cases():
    for edge_labels in product(ACTION_SUBSETS, repeat=len(DAG_EDGES)):
        adj = {s: [] for s in range(4)}
        for (i, j), acts in zip(DAG_EDGES, edge_labels):
            for a in acts:
                adj[i].append((a, j))
        enabled = {s: frozenset(a for a, _ in adj[s]) for s in range(4)}
        reachable, stack = {((), 0)}, [((), 0)]
        while stack:
            word, state = stack.pop()
            for a, nxt in adj[state]:
                pair = (word + (a,), nxt)
                if pair not in reachable:
                    reachable.add(pair)
                    stack.append(pair)
        yield ("A", edge_labels), reachable, enabled


def prefix_closed_sets(prefix, remaining):
    branches = []
    for a in remaining:
        rest = tuple(b for b in remaining if b != a)
        branches.append([frozenset()] + prefix_closed_sets(prefix + (a,), rest))
    return [frozenset((prefix,)).union(*parts) for parts in product(*branches)]


def main():
    a_res = [check_process(lbl, ACTIONS_A, r, e) for lbl, r, e in family_a_cases()]
    b_res = []
    for ws in prefix_closed_sets((), ACTIONS_B):
        reachable = tuple((w, w) for w in ws)
        enabled = {w: frozenset(a for a in ACTIONS_B if w + (a,) in ws) for w in ws}
        b_res.append(check_process(("B", ws), ACTIONS_B, reachable, enabled))

    a_word = sum(w for w, _ in a_res)
    a_state = sum(s for _, s in a_res)
    b_word = sum(w for w, _ in b_res)
    b_state = sum(s for _, s in b_res)
    print(
        f"Family A (4-state DAG, 2 actions): {len(a_res)} processes, "
        f"{a_word} word-poset, {a_state} state-poset."
    )
    print(
        f"Family B (3 actions, <=1 each): {len(b_res)} word sets, "
        f"{b_word} word-poset, {b_state} state-poset."
    )
    print(
        "All ProcessOrder, canonical-poset uniqueness, word-vs-state separation, "
        "disjunctive-frontier, and unique-minimal checks passed."
    )


if __name__ == "__main__":
    main()
