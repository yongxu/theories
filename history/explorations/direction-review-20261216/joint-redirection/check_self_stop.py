"""Check the cut-off policy on explicit affine maps.

For uses, the same plan must handle all origins of every commitment
sharing that message and containing that specific use. All hits cost
one attempt, as do all misses. This is a constructive finite check,
not a lower bound for all adaptive policies.
"""
from itertools import product

from check_attempts import A, B, attempt, check, compose, make
from check_later import possible
from check_partners import partner as h, r
from check_prospects import hits, known, subsets


def give(s, ask):
    trace = []

    def do(u, a, b):
        trace.append((a, b))
        return attempt(u, a, b)

    t, yes = do(s, h(4), r(2))
    if yes:
        t, _ = do(t, B, r(6))
        # Only the positive family is read on this branch.
        pair = (h(5), h(4)) if ask(1) else (h(4), h(5))
    else:
        t, _ = do(t, r(2), h(6))
        pair = (B, r(6) if ask(0) else r(4))
    return do(t, *pair)[0], tuple(trace)


def take(s, plus, old, stop):
    z = r(1 if plus else -1)
    touch = (h(5), z) if plus == old else (z, h(5))
    s, yes = attempt(s, *touch)
    if yes:
        step = (h(4), h(5)) if old else (h(5), h(6))
        if not plus:
            step = step[::-1]
        last = (B, r(6))
    else:
        step = (r(2), h(6)) if old else (h(4), r(2))
        last = (B, r(4))
    s, _ = attempt(s, *step)
    if stop == 2:
        return s
    return attempt(s, *last)[0]


def check_uses(plus, uses, pairs):
    # Promises at fixed sign that can name the same positive goal.
    by_cases = {}
    for g in uses:
        cases = frozenset(s for (fast, pos, neg), pair in pairs.items()
                          if (not pos) == plus and
                          ((pos and r(-1) not in g) or (neg and r(1) not in g))
                          for s in pair)
        if cases:
            by_cases.setdefault(cases, []).append(g)
    total = 0
    for cases, goals in by_cases.items():
        maximal = []
        for g in sorted(goals, key=len, reverse=True):
            if any(g <= a for a in maximal):
                continue
            maximal.append(g)
            one = (g, frozenset())
            check(possible(tuple(cases), (one,)*len(cases), 2, True), (cases, g))
        total += len(maximal)
    return sum(map(len, by_cases.values())), total


def main():
    _, scenes = make((2, 4, 6))
    origins = [s - {A} for s in scenes[1:]]
    base = origins[0] | origins[1]
    uses = {g for s in known(base, 2) for g in subsets(s)}
    pairs = {}
    trace = {}
    for terms in product([False, True], repeat=3):
        fast, pos, neg = terms
        plus = not pos
        results = []
        for k, s in enumerate(origins):
            seen = []

            def ask(i):
                seen.append(i)
                return terms[i]

            t, calls = give(s, ask)
            check(seen == [1-k], (terms, k, seen))
            check(trace.setdefault((k, terms[1-k]), calls) == calls, (terms, calls))
            results.append(t)
        if all(terms):
            continue
        pairs[terms] = tuple(results)
        n = 2 if fast else 3
        for old in (True, False):
            for k, t in enumerate(results):
                end = take(t, plus, old, n)
                keep = h(4) if old == (k == 0) else h(6)
                other = h(6) if keep == h(4) else h(4)
                check(keep in end and other not in end, (terms, old, k, end))
                for_stop = take(results[1-k], plus, not old, n)
                check(hits(end) == hits(for_stop), (terms, old, k))

    # Need a different first contact to separate the two quick conventions.
    c = base | {h(5)}
    check(not ((hits(c | {r(1)}) - hits(c)) & (hits(c | {r(-1)}) - hits(c))),
          "common first contact")
    people = {h(4), h(6)}
    for sign in (-1, 1):
        d = c | {r(sign)}
        for x, y in hits(d) - hits(c):
            if compose(x, y) in people:
                check(base | {x, y} == d, (x, y))
    for x, y in hits(c):
        if compose(x, y) in people:
            check({x, y} <= base, (x, y))
    print("All eight preparations, seven feasible inputs and both choices"
          " from both origins; first-call and stop constraints checked")

    counts = [check_uses(b, uses, pairs) for b in (False, True)]
    print("Uses sharing each message, maximal cases searched", counts)
    # Both possible reports ask for this same goal. Both have a slow
    # deadline, and exactly the same actual miss-side path.
    slow = [(False, False, True), (False, True, True)]
    g = frozenset({h(4), h(6), h(0), r(-1)})
    one = (g, frozenset())
    for terms in slow:
        check(possible(pairs[terms], (one, one), 2, True), terms)
    states = tuple(set().union(*(set(pairs[t]) for t in slow)))
    check(len(states) == 3, states)
    check(not possible(states, (one,)*len(states), 2, True), "hidden convention")
    print("Both slow inputs separately work, no common use policy for the three stocks")


if __name__ == "__main__":
    main()
