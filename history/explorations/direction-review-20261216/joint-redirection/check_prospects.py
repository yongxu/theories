"""A finite search in the integer action, independent of the Lean
classification. Enumerate possible deliveries before looking for a
mark or even assuming there is a single difference. Misses cost time.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

from check_attempts import A, attempt, check, compose, make
from check_later import possible
from check_partners import partner as h, r


@lru_cache(maxsize=None)
def hits(s):
    return frozenset(c for c in permutations(s, 2) if compose(*c) != compose(*c[::-1]))


def following(s):
    return {s} | {s ^ {compose(*c)} for c in hits(s)}


def known(s, n):
    level = {s}
    for _ in range(n):
        level = set().union(*(following(t) for t in level))
    return level


def endings(s, a, b):
    # Include any leftovers. Index by the actual complete next-call table.
    # In these runs all such endpoints have distinct tables.
    result = {}
    for t in known(s, 2):
        if a in t and b not in t:
            signature = hits(t)
            check(result.setdefault(signature, t) == t, ("ambiguous", t))
    return result


def exact(s, t, u, v, budget):
    return possible((s, t), ((u, None), (v, None)), budget, True)


def forgettable(s, t, tables):
    # For each retained partner match the two one-call answer tables.
    left, right = [u.keys() & v.keys() for u, v in zip(tables[s], tables[t])]
    # Check actual action trees in both orders. The two trees need not agree.
    sx, sy = tables[s]
    tx, ty = tables[t]
    for a, b in product(left, right):
        if exact(s, t, sx[a], ty[b], 2) and exact(s, t, sy[b], tx[a], 2):
            return True
    return False


def subsets(s):
    for n in range(len(s)+1):
        for u in combinations(s, n):
            yield frozenset(u)


def common(s, t, n):
    """Final intersections for every policy of depth <= 2.
    Distinct first answers permit independent second calls.
    """
    ends = {s & t}
    if n:
        for c in hits(s) | hits(t):
            a, u = attempt(s, *c)
            b, v = attempt(t, *c)
            if n == 1 or u == v:
                ends.update(common(a, b, n-1))
            else:
                ends.update(f & g for f in following(a) for g in following(b))
    return ends


def guaranteed(s, t, n):
    return set().union(*(set(subsets(u)) for u in common(s, t, n)))


def main():
    _, scenes = make((2, 4, 6))
    x, y = (s - {A} for s in scenes[1:])
    base = x | y
    # Demand every old zero-step opportunity. All intermediate material
    # including A may appear or disappear.
    first, second = known(x, 3), known(y, 3)
    l, m = [{s for s in states if base <= s} for states in (first, second)]
    required = following(base)
    count = Counter()
    choices = set()
    candidate = set()
    for s, t in product(l, m):
        count["initial"] += 1
        if s == t:
            continue  # identical delivery and no record cannot yield opposite removals
        ends = common(s, t, 1)
        if all(any(g <= u for u in ends) for g in required):
            candidate.add((s, t))
    count["one-step"] = len(candidate)
    tables = {s: (endings(s, h(4), h(6)), endings(s, h(6), h(4)))
              for s in set().union(*candidate)}
    for s, t in candidate:
        if not forgettable(s, t, tables):
            continue
        count["choice"] += 1
        if exact(x, y, s, t, 3):
            choices.add((s, t))
    count["actually preparable"] = len(choices)
    c = base | {h(5)}
    check(choices == {(a, b) for d in [-1, 1] for a, b in
                      [(c, c | {r(d)}), (c | {r(d)}, c)]}, count)
    original = set().union(*(set(subsets(t)) for t in known(base, 2)))
    losses = {}
    for s, t in choices:
        z, = s ^ t
        missing = original - guaranteed(s, t, 2)
        check(missing == {g for g in original if z in g and not g <= s | t}, z)
        check(frozenset((h(3), z)) in missing and all(len(g) > 1 for g in missing), z)
        check(losses.setdefault(z, missing) == missing, z)
    check(not losses[r(1)] & losses[r(-1)], "one old use blocked in both directions")
    print(f"Initial reachable stocks {len(first)}/{len(second)}, {dict(count)}")
    print(f"Old two-attempt uses {len(original)}, lost separately"
          f" {[len(losses[r(d)]) for d in (1, -1)]}, no common loss")

    farther = base | {h(-2), h(12)}
    extended = farther | {r(8)}
    check(exact(x, y, extended, farther, 4), "four attempts")
    check(original <= guaranteed(extended, farther, 2), "old joint uses after four")
    check(forgettable(extended, farther, {
        s: (endings(s, h(4), h(6)), endings(s, h(6), h(4)))
        for s in (extended, farther)}), "two-call choice after four")
    g = frozenset({h(2), h(10), r(8)})
    one = (g, frozenset())
    check(possible((base,), (one,), 3, True), "old triple")
    check(not possible((extended, farther), (one, one), 3, True), "triple no longer certain")
    print("Four earlier attempts preserve all old two-attempt uses, but miss a triple at three")


if __name__ == "__main__":
    main()
