"""Independent finite checks with the integer reflection model.

Search only branches on hits or misses. A call inactive everywhere is
dominated by stopping or making the next call. No use of the proposed
gap test in the search. Check the constructive path separately.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations

from check_attempts import A, B, attempt, check, compose, make


def r(k):
    return (k, 1)


def partner(k):
    return (-k, -1)


def across(i, j):
    return (partner(i), r(j-i)) if i < j else (r(i-j), partner(i))


def temporary(i, j):
    first = (partner(i), r(j))
    return [first, (r(i), partner(i+j)), first]


def one_or_three(stock, i, j):
    if abs(i-j) in stock:
        return [across(i, j)]
    if j+1 in stock:
        return [(B, r(j+1))]
    return temporary(i, j)


def feedback(stock, i, j):
    if abs(i-j) in stock:
        return [across(i, j)], [across(j, i)]
    # Leave the possibility that needs less time to the miss branch.
    if j+1 in stock:
        i, j = j, i
    return temporary(i, j), one_or_three(stock, j, i)


def play(s, target, yes, no=None):
    original = s
    s, hit = attempt(s, *yes[0])
    check(A not in s and (hit or no is not None), (original, yes, no))
    for pair in yes[1:] if hit else no:
        s, ok = attempt(s, *pair)
        check(ok and A not in s, (s, pair))
    check(s == target, (original, yes, no, s, target))


def possible(starts, target, slots):
    """All group elements at each active state, including temporary ones."""
    @lru_cache(maxsize=None)
    def solve(states, k):
        if all(s == target for s in states):
            return True
        if k == 0 or any(len(s ^ target) > k for s in states):
            return False
        pairs = {(x, y) for s in states for x, y in permutations(s, 2)
                 if compose(x, y) != compose(y, x)}
        for pair in pairs:
            branch = [[], []]
            for s in states:
                u, hit = attempt(s, *pair)
                branch[hit].append(u)
            if all(solve(tuple(b), k-1) for b in branch):
                return True
        return False

    return solve(tuple(starts), slots)


def families():
    informed, unknown = Counter(), Counter()
    for size in range(2, 7):
        for stock in combinations(range(2, 8), size):
            _, scenes = make(stock)
            origins = {k: scene - {A} for k, scene in zip(stock, scenes)}
            for i, j in combinations(stock, 2):
                a, b = origins[i], origins[j]
                target = a | b
                for x, y in ((i, j), (j, i)):
                    calls = one_or_three(stock, x, y)
                    play(origins[x], target, calls)
                    check(not possible((origins[x],), target, len(calls)-1), (stock, x, y))
                    informed[len(calls)] += 1

                yes, no = feedback(stock, i, j)
                for s in (a, b):
                    play(s, target, yes, no)
                budget = max(len(yes), 1+len(no))
                check(not possible((a, b), target, budget-1), (stock, i, j))
                unknown[budget] += 1
    return sorted(informed.items()), sorted(unknown.items())


if __name__ == "__main__":
    print("Known origin and one-bit feedback, (attempts, cases):", families())
