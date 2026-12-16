"""Finite search on truncated prefix families for common-order criteria.

Threshold two, no self-loops, at most two releases per site in the search.
Rows list recipients, with repetitions. Unsent grains leave the system.
Checks apply to the truncated prefix family (target counts < 2) and do not
replace unbounded proofs.
"""
from itertools import combinations_with_replacement, product


def add(xs, p, amount=1):
    return xs[:p] + (xs[p] + amount,) + xs[p+1:]


def explore(rows, initial):
    sites = range(len(rows))
    zero = (0,) * len(rows)
    states = {zero: initial}
    todo = [zero]
    incoming = {}
    while todo:
        counts = todo.pop()
        x = states[counts]
        for p in sites:
            if counts[p] == 2 or x[p] < 2:
                continue
            y = add(x, p, -2)
            for q in rows[p]:
                y = add(y, q)
            nxt = add(counts, p)
            if nxt not in states:
                states[nxt] = y
                todo.append(nxt)
            elif states[nxt] != y:
                raise AssertionError(("same counts, different states", rows, initial, nxt))
            for q in sites:
                if q != p and counts[q] < 2 and x[q] < 2 <= y[q]:
                    incoming.setdefault((q, counts[q]), set()).add((p, counts[p]))

    # Check the stronger, direct-input version of sufficiency, even for cycles.
    seen = {}
    for counts, x in states.items():
        for q in sites:
            if counts[q] == 2:
                continue
            event = q, counts[q]
            visible = frozenset((p, k) for p, k in incoming.get(event, ()) if counts[p] > k)
            key = event, visible
            if key in seen and (states[seen[key]][q] >= 2) != (x[q] >= 2):
                raise AssertionError(("different readiness", rows, initial, key, seen[key], counts))
            seen[key] = counts
    return states, incoming


def distributions(p):
    others = [q for q in range(3) if p != q]
    return [r for n in range(3) for r in combinations_with_replacement(others, n)]


def check_truncated_family(rows, initial, states, incoming):
    n_sites = len(rows)
    vectors = list(states)

    # 1. Pointwise maximum is always reachable; record pointwise-minimum closure.
    meet_closed = True
    for i, a in enumerate(vectors):
        for b in vectors[i + 1:]:
            join = tuple(max(x, y) for x, y in zip(a, b))
            if join not in states:
                raise AssertionError(("pointwise max not reachable", rows, initial, a, b, join))
            if meet_closed:
                meet = tuple(min(x, y) for x, y in zip(a, b))
                if meet not in states:
                    meet_closed = False

    # Feasible target events and their permitting prefixes (target count < 2 only).
    permitting = {}
    for counts, x in states.items():
        for q in range(n_sites):
            if counts[q] < 2 and x[q] >= 2:
                permitting.setdefault((q, counts[q]), []).append(counts)

    # 2. Meet-closure iff every flipping edge in incoming is necessary for its target.
    for target in incoming:
        if target not in permitting:
            raise AssertionError(("trigger target not possible", rows, initial, target))
    triggers_necessary = all(
        counts[p] > k
        for target, sources in incoming.items()
        for p, k in sources
        for counts in permitting[target]
    )
    if meet_closed != triggers_necessary:
        raise AssertionError((
            "meet-closure / trigger-necessity mismatch",
            rows, initial, meet_closed, triggers_necessary,
        ))

    # 3. Necessary-event strict partial order from intersecting permitting prefixes,
    #    exact readiness on feasible events (target count < 2), and direct generation.
    necessary = {}
    for event, prefixes in permitting.items():
        req = tuple(min(counts[p] for counts in prefixes) for p in range(n_sites))
        necessary[event] = frozenset(
            (p, k) for p in range(n_sites) for k in range(req[p])
        )
    for event, preds in necessary.items():
        if event in preds:
            raise AssertionError(("necessary not irreflexive", rows, initial, event))
        for pred in preds:
            if pred not in necessary or not (necessary[pred] <= preds):
                raise AssertionError(("necessary not a strict partial order", rows, initial, pred, event))

    exact_read = all(
        (x[q] >= 2) == all(counts[p] > k for p, k in necessary[(q, counts[q])])
        for counts, x in states.items()
        for q in range(n_sites)
        if counts[q] < 2 and (q, counts[q]) in necessary
    )
    zero = (0,) * n_sites
    generated = {zero}
    todo = [zero]
    while todo:
        counts = todo.pop()
        for q in range(n_sites):
            event = (q, counts[q])
            if event not in necessary:
                continue
            if all(counts[p] > k for p, k in necessary[event]):
                nxt = add(counts, q)
                if nxt not in generated:
                    generated.add(nxt)
                    todo.append(nxt)
    if not (states.keys() <= generated):
        raise AssertionError(("generated poset prefixes missed reachable state", rows, initial))
    exact_generated = generated == states.keys()
    if exact_read != meet_closed or exact_generated != meet_closed:
        raise AssertionError((
            "exact-order / meet-closure mismatch",
            rows, initial, meet_closed, exact_read, exact_generated,
        ))
    return meet_closed


def check():
    cases = prefixes = meet_closed_cases = meet_failed_cases = 0
    for rows in product(*(distributions(p) for p in range(3))):
        for initial in product(range(3), repeat=3):
            states, incoming = explore(rows, initial)
            if check_truncated_family(rows, initial, states, incoming):
                meet_closed_cases += 1
            else:
                meet_failed_cases += 1
            prefixes += len(states)
            cases += 1
    if meet_closed_cases == 0 or meet_failed_cases == 0:
        raise AssertionError((
            "expected both meet-closed and failing cases",
            meet_closed_cases, meet_failed_cases,
        ))
    print(f"{cases} three-site cases, {prefixes} reachable count vectors (summed per case).")
    print(
        f"Truncated (bound 2) meet-closure / necessary-trigger / exact-order checks passed: "
        f"{meet_closed_cases} meet-closed, {meet_failed_cases} failing."
    )

    _, edges = explore(((1,), (0, 2), (1, 3), (2,)), (2, 1, 1, 2))
    if (1, 0) not in edges[2, 0] or (2, 0) not in edges[1, 0]:
        raise AssertionError(("missed opposite influences", edges))

    # Left, right, centre, A, B. Each round runs to rest before the next input.
    rows = ((2, 3), (2, 4), (3, 4), (), ())

    def rest(x):
        states, _ = explore(rows, x)
        if any(2 in counts for counts in states):
            raise AssertionError(("check bound reached", x))
        [(counts, final)] = [(c, y) for c, y in states.items() if max(y) < 2]
        return counts, final

    start = (1, 1, 0, 0, 0)
    for p, expected in [(None, ()), (0, (2, 3)), (1, (2, 4))]:
        _, ready = rest(start if p is None else add(start, p))
        counts, after = rest(add(ready, 2))
        if tuple(i for i, n in enumerate(counts) if n) != expected:
            raise AssertionError((p, ready, counts))
        if p is not None:
            retry, waiting = rest(add(after, 2))
            if any(retry):
                raise AssertionError(("unexpected reuse", p))
            again, _ = rest(add(waiting, 2))
            if again != (0, 0, 1, p, 1-p):
                raise AssertionError(("other side after a second grain", p, again))
            if rest(add(add(ready, 3+p, -1), 2))[0] != (0, 0, 1, 0, 0):
                raise AssertionError(("removing earlier contribution", p))
    print("Four-site reversal and five-site preparation, removal and reuse checks passed.")


if __name__ == "__main__":
    check()
