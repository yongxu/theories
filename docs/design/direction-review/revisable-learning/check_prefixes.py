"""Finite search for counterexamples to the proposed common-order criterion.

Threshold two, no self-loops, at most two releases per site in the search.
Rows list recipients, with repetitions. Unsent grains leave the system.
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


def check():
    cases = prefixes = 0
    for rows in product(*(distributions(p) for p in range(3))):
        for initial in product(range(3), repeat=3):
            states, _ = explore(rows, initial)
            prefixes += len(states)
            cases += 1
    print(f"{cases} three-site cases, {prefixes} reachable count vectors (summed per case).")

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
