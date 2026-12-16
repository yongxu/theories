"""An independent integer-reflection model for exact removal and failed attempts.

The state contains the actual active maps x -> sign*x + offset. Tests
of a specific size are illustrations, not the general lower bound.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd

A, B, R = (0, -1), (1, -1), (1, 1)


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def compose(u, v):
    return u[0] + u[1]*v[0], u[1]*v[1]


def attempt(s, u, v):
    w = compose(u, v)
    if u in s and v in s and w != compose(v, u):
        return s ^ {w}, True
    return s, False


def execute(s, calls, live=True):
    for u, v in calls:
        s, happened = attempt(s, u, v)
        check(happened or not live, (s, u, v))
    return s


def make(powers):
    build = [(B, A)] + [(R, (i, -1)) for i in range(1, max(powers))]
    write = [((i, -1), A) for i in powers]
    s = execute(frozenset((A, B)), build + write + build[::-1])
    check(s == {A, B} | {(n, 1) for n in powers}, (powers, s))
    states = [execute(s, [(A, (n, 1))]) for n in powers]
    for n, t in zip(powers, states):
        check(t == s | {(-n, -1)}, t)
        check(execute(t, [(B, A), (B, R)]) == (t - {A}) | {R}, t)
        check(execute(t, [(A, B), ((-1, 1), B)]) == (t - {A}) | {(-1, 1)}, t)
        check(execute(t, [((n, 1), (-n, -1))]) == t - {A}, t)
        test = execute(t, [(B, A)])
        for k in range(2, max(powers) + 3):
            test = execute(test, [(R, (k-1, -1))])
            # The two-call echo is allowed to encounter an absent operand.
            echo = execute(test, [((k, -1), A), ((k, -1), (k, 1))], live=False)
            check(attempt(echo, B, A)[1] == (k in powers), (powers, n, k))
    return s, states


def common(powers):
    """Generate nonnegative reflections, then undo all temporary products."""
    queue = [(1, [])]
    seen = {1}
    for j, prefix in queue:
        for n in powers:
            for k, pair in ((j+n, ((n, 1), (j, -1))), (j-n, ((j, -1), (n, 1)))):
                if k == 0:
                    return prefix + [pair] + prefix[::-1]
                if 0 < k <= 2*max(powers) + 1 and k not in seen:
                    queue.append((k, prefix + [pair]))
                    seen.add(k)
    return None


def families():
    checked, subsets = 0, 0
    for size in range(1, 7):
        for powers in combinations(range(2, 8), size):
            s, states = make(powers)
            L = common(powers)
            check((L is not None) == (gcd(*powers) == 1), powers)
            if L:
                for t in [s] + states:
                    check(execute(t, L) == t - {A}, (powers, t, L))
            checked += 1
            for bits in range(1 << size):
                calls = [((n, 1), (-n, -1)) for j, n in enumerate(powers) if bits >> j & 1]
                for j, t in enumerate(states):
                    target = t - {A} if bits >> j & 1 else t
                    check(execute(t, calls, live=False) == target, (t, bits))
                subsets += 1
    return checked, subsets


def adaptive():
    """All terminal success sets over three histories and at most three calls.

    The next ordered pair can depend on the full string of past hits and
    misses. A pair inactive on the entire remaining branch can be omitted,
    since it produces only a predictable zero and consumes a slot.
    """
    _, states = make((2, 4, 6))
    target = [t - {A} for t in states]

    @lru_cache(maxsize=None)
    def solve(k, remaining):
        stop = sum(1 << i for i, t in remaining if t == target[i])
        possible = {stop}
        if k == 0 or not remaining:
            return possible
        pairs = {(u, v) for _, t in remaining for u in t for v in t
                 if compose(u, v) != compose(v, u)}
        for u, v in pairs:
            branches = [[], []]
            for i, t in remaining:
                nxt, hit = attempt(t, u, v)
                branches[hit].append((i, nxt))
            left, right = (solve(k-1, tuple(part)) for part in branches)
            possible.update(a | b for a in left for b in right)
        return possible

    counts = []
    for k in range(4):
        answers = solve(k, tuple(enumerate(states)))
        check(answers == {b for b in range(8) if b.bit_count() <= k}, (k, answers))
        counts.append(len(answers))
    return counts


if __name__ == "__main__":
    print("Power sets and selected subsets checked:", families())
    print("Distinct terminal success sets at 0 to 3 attempts:", adaptive())
