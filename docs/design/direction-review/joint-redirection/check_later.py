"""Independent integer-map checks. The search sees no gap test,
no expected intermediate, and (for feedback) only its own hit bit.
Misses count. Lower bounds ignore all prefix obligations.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations

from check_attempts import A, B, attempt, check, compose, make
from check_partners import across, partner, r


def possible(origins, obligations, budget, adaptive):
    """Each obligation is (required, forbidden), or (exact, None)."""
    @lru_cache(maxsize=None)
    def solve(cases, n):
        needs = []
        for s, index in cases:
            needed, avoid = obligations[index]
            delta = s ^ needed if avoid is None else (needed - s) | (avoid & s)
            if len(delta) > n:
                return False
            needs.append(delta)
        union = frozenset().union(*needs)
        if not union:
            return True
        if n == 0 or (not adaptive and len(union) > n):
            return False

        # Any omitted call would be inert for every remaining history.
        pairs = {c for s, _ in cases for c in permutations(s, 2)
                 if compose(*c) != compose(*c[::-1])}
        for c in pairs:
            if not adaptive and len(union) == n and compose(*c) not in union:
                continue
            following = [[], []]
            for s, index in cases:
                t, hit = attempt(s, *c)
                following[hit and adaptive].append((t, index))
            if all(solve(tuple(branch), n-1) for branch in following if branch):
                return True
        return False

    return solve(tuple((s, k) for k, s in enumerate(origins)), budget)


def play(s, calls, keep):
    check(keep <= s and A not in s, (keep, s))
    for c in calls:
        s, _ = attempt(s, *c)
        check(keep <= s and A not in s, (keep, s, c))
    return s


def deliver(stock, i, j):
    # K will be present exactly in the i-origin.
    k = partner(i+j)
    b = partner(i), r(j)
    y = r(i), k
    if abs(i-j) in stock:
        return [b, across(j, i), y]
    return [(partner(j), r(i)), (r(j), k), b, y]


def direct(stock, i, j):
    """Can i be removed with j present?"""
    if abs(i-j) in stock:
        return across(j, i)
    if i+1 in stock:
        return B, r(i+1)
    return None


def respond(stock, i, j, s, exact):
    call = direct(stock, i, j)
    if call:
        probe = r(i), partner(i+j)
        _, hit = attempt(s, *probe)
        return [probe, (partner(i), r(j)) if hit else call]
    if exact and direct(stock, j, i):
        swap = partner(i), r(j)
        t, _ = attempt(s, *swap)
        return [swap] + respond(stock, j, i, t, True)
    back = deliver(stock, i, j)[::-1]
    return back if exact else back[:-1]


def same_tree(origins, paths):
    """The same private hit history must prescribe the same call or stop."""
    instructions = {}
    for state, path in zip(origins, paths):
        history = ()
        for call in [*path, None]:
            check(instructions.setdefault(history, call) == call, (paths, history))
            if call is not None:
                state, hit = attempt(state, *call)
                history += (hit,)


def families():
    initial, delay = Counter(), Counter()
    for size in range(2, 6):
        for stock in combinations(range(2, 7), size):
            _, scenes = make(stock)
            alone = {k: scene - {A} for k, scene in zip(stock, scenes)}
            for i, j in permutations(stock, 2):
                x, y = alone[i], alone[j]
                t = x | y
                k = partner(i+j)
                u = t | {k}
                forward = deliver(stock, i, j)
                check(k not in t and play(x, forward, x) == u, (stock, i, j))
                check(play(y, forward, y) == t, (stock, j, i))
                cover = (frozenset((partner(i), partner(j))), frozenset())
                check(not possible((x, y), (cover, cover), len(forward)-1, False),
                      ("both", stock, i, j))
                initial[len(forward)] += 1

                # One common question per run. Exchange i and j to keep
                # the other origin from the same marked and plain states.
                for m, n in ((i, j), (j, i)):
                    wanted = alone[m], alone[n]
                    for exact in (True, False):
                        goals = ((wanted[0], None), (wanted[1], None)) if exact else (
                            ({partner(m)}, {partner(n)}), ({partner(n)}, {partner(m)}))
                        backward = deliver(stock, m, n)[::-1]
                        fixed = backward if exact else backward[:-1]
                        for adaptive in (False, True):
                            paths = tuple(respond(stock, m, n, s, exact) if adaptive else fixed
                                          for s in (u, t))
                            same_tree((u, t), paths)
                            for s, steps, keep in zip((u, t), paths, wanted):
                                end = play(s, steps, keep)
                                check(end == keep or (not exact and end == keep | {k}),
                                      ("wrong choice", stock, m, n, steps, end))
                            length = max(map(len, paths))
                            check(not possible((u, t), goals, length-1, adaptive),
                                  ("faster", stock, m, n, length, exact, adaptive))
                            delay[exact, adaptive, length] += 1
    return sorted(initial.items()), sorted(delay.items())


if __name__ == "__main__":
    making, choosing = families()
    print("Fixed attempts to bring both together:", making)
    print("Keep one (exact finish, feedback, attempts):", choosing)
