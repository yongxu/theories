"""Exact finite check of the least number of positive requirements.

This search uses affine maps from check_attempts. For the seven-use
bound, it is enough to try a subset of all possible deliveries. For the
eight-use example separately check the case with only two old partners
requested, and the alternatives where one of the partners can go.
"""

from functools import lru_cache

from check_attempts import A, check, make
from check_partners import partner as h, r
from check_prospects import common, exact, following, known, subsets


def available(s):
    return {u for u in following(s) if s < u}


def candidates(x, y, base):
    for c in {base} | available(base):
        for large in available(c):
            if not (exact(x, y, large, c, 3) or exact(x, y, c, large, 3)):
                continue
            if all(exact(large, c, c - {a}, c - {b}, 2)
                   for a, b in [(h(4), h(6)), (h(6), h(4))]):
                yield large, c


def least_cover(failures, cases):
    # A requirement which excludes fewer cases than another need
    # never replace the latter in a shortest conflicting list.
    masks = set(failures.values())
    maximal = {a for a in masks if not any(a < b for b in masks)}
    choices = {i: [m for m in maximal if i in m] for i in cases}

    @lru_cache(maxsize=None)
    def solve(left):
        if not left:
            return 0
        # Some demand must exclude this candidate. Try every such demand.
        pivot = min(left, key=lambda k: len(choices[k]))
        return 1 + min(solve(left - m) for m in choices[pivot])

    return solve(cases), len(maximal)


def check_partners(x, y, base, pairs, full):
    people = {h(4), h(6)}
    left, right = known(x, 3), known(y, 3)
    for s in left | right:
        if not people <= s:
            check(any(len((people | set(pair)) - s) > 2 for pair in pairs[:4]),
                  ("one missing", s))

    # For deliveries containing both partners the two-choice theorem
    # reduces the search to C and C plus one product. Try all such C
    # reachable on either side, without assuming the rest of T present.
    options = set()
    for a, b in [(left, right), (right, left)]:
        for c in a:
            if not people <= c:
                continue
            for big in available(c) & b:
                if all(exact(big, c, c - {i}, c - {j}, 2)
                       for i, j in [(h(4), h(6)), (h(6), h(4))]):
                    if (big, c) not in options:
                        check(base <= c, ("unexpected", c, big))
                        options.add((big, c))
    check(options == set(full), "missing or extra candidates")
    for big, c in options:
        outcomes = common(big, c, 2)
        check(any(not any(people | set(p) <= e for e in outcomes) for p in pairs),
              ("all eight", c, big))

    # Keep the other five, two allowed absences, same last two choices.
    witnesses = (base | {h(1)}, base | {h(1), h(8)})
    for excluded, v in zip((h(4), h(6)), witnesses):
        u = v - {excluded}
        s, t = (v, u) if excluded == h(4) else (u, v)
        check(exact(x, y, s, t, 3), excluded)
        check(all(exact(s, t, v - {i}, v - {j}, 2)
                  for i, j in [(h(4), h(6)), (h(6), h(4))]), excluded)
        outcomes = common(s, t, 2)
        check(all(any((base - {excluded}) | set(p) <= e for e in outcomes)
                  for p in pairs), excluded)
    print("Asking also for both partners conflicts. Either may be omitted, "
          "even when retaining the other five.")


def main():
    _, scenes = make((2, 4, 6))
    x, y = (s - {A} for s in scenes[1:])
    base = x | y
    all_ends = known(base, 2)
    largest = {g for g in all_ends if len(g) == 8}
    check(all(any(u <= g for g in largest) for u in all_ends), "not maximal")
    count = len({sub for g in largest for sub in subsets(g)})
    deliveries = list(candidates(x, y, base))
    cases = frozenset(range(len(deliveries)))
    answers = [common(s, t, 2) for s, t in deliveries]
    fails = {g: frozenset(i for i, ends in enumerate(answers)
                         if not any(g <= u for u in ends)) for g in largest}
    least, width = least_cover(fails, cases)
    check(least == 8, least)
    pairs = [(h(10), h(16)), (h(8), r(9)), (h(2), h(-4)), (r(5), r(-5)),
             (r(7), r(-7)), (r(-2), h(12)), (A, r(1)), (A, r(-1))]
    check_partners(x, y, base, pairs, deliveries)
    demands = [base | set(p) for p in pairs]
    lost = [fails[g] for g in demands]
    check(frozenset().union(*lost) == cases, "eight together")
    for i in range(8):
        survivors = cases - frozenset().union(*(lost[:i]+lost[i+1:]))
        check(survivors, ("redundant", i))
        if i >= 6:
            sign = 1 if i == 6 else -1
            c = base | {h(5)}
            check({deliveries[j] for j in survivors} == {(c | {r(sign)}, c)}, i)
    print(f"{count} old uses, {len(largest)} maximal, {len(cases)} delivery pairs "
          f"up to orientation, {width} maximal exclusion sets")
    print(f"Shortest conflicting list in this search has size {least}. "
          "Dropping any one of the eight restores feasibility.")


if __name__ == "__main__":
    main()
