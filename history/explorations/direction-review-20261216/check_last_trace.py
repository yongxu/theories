"""Exact finite checks for HOW-FAR and FOCUS-AND-TURNOVER. No simulation."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(ok, *witness):
    if not ok:
        raise ValueError(witness)


def step(state):
    votes = Counter(i + d for i in state for d in (-2, -1, 1, 2))
    return {x for x, v in votes.items() if v >= 2}


def run(state, ticks):
    for _ in range(ticks):
        state = step(state)
    return state


def segment(n, c, outer):
    offsets = (-1, 2) if outer else (0, 1)
    return {c + 4 * i + d for i in range(n) for d in offsets}


def archive_checks():
    cases = 0
    for n, c, outer in product(range(2, 31), range(-2, 3), (False, True)):
        target = segment(n, c, outer)
        before = sorted(step(target))
        check(step(before) == target, n, c, outer)
        gap = 3 if outer else 1
        for i, x in enumerate(before):
            actual = step(set(before) - {x})
            missing = ({min(target)} if i < 2 else
                       {max(target)} if i >= 2 * n - 2 else set())
            check(actual == target - missing, n, c, outer, x)
            if missing:
                seq = sorted(actual)
                add = seq[-1] + gap if seq[1] - seq[0] == gap else seq[0] - gap
                check(actual | {add} == target, n, c, outer, x, "gap")
            cases += 1
    check(cases == 9280, cases)
    for n in range(2, 51):
        common = step(segment(n, 0, True)) - {0}
        for c, outer in [(0, True), (2, False)]:
            target = segment(n, c, outer)
            mark = -3 if outer else 4 * n + 1
            defect = -2 if outer else 4 * n + 2
            end = -1 if outer else 4 * n - 1
            first = step(target | {-5, 4 * n + 3})
            cut = first - {0, 4 * n}
            check(cut == common | {mark} and step(cut) == target, n, c)
            check(step(first) == target | {defect}, n, c, "healthy")
            check(step(cut - {mark}) == target - {end}, n, c, "no trace")
    print(f"Previous note: {cases} single deletions and 98 two-probe cases.")


def relay(s, returning=False):
    add, cut, end = (({-1, 0, 5, 6}, {1, 4}, {-4, 9}) if returning else
                     ({-6, -5, 10, 11}, {-7, 12}, {-2, 7}))
    middle = step(s | add) - cut
    return middle, step(middle) - end


def pairs(s):
    return {pair for pair in combinations(sorted(s), 2) if run(set(pair), 2) == set(pair)}


def trace_checks():
    for seed, mid, body, odd, viable, loss, surviving, transient in [
        ({0, 2, 6}, {1, 4, 8}, {2, 3, 6}, {1, 4, 5}, 2, 3, {3, 6}, {4}),
        ({-1, 3, 5}, {-3, 1, 4}, {-1, 2, 3}, {0, 1, 4}, 3, 2, {-1, 2}, {1}),
    ]:
        check(step(seed) == {1, 4}, seed)
        check(step(seed | {-5, 10}) == mid and step(mid) == body, seed)
        check(step(body) == odd and step(odd) == body, seed)
        check(body - {viable} == surviving, seed)
        check(pairs(body) == {(2, 3), tuple(sorted(surviving))}, seed)
        check(step(body - {loss}) == transient and not step(transient), seed)
        pulse = body - {2, 3}
        check(not step(pulse), seed)
        mark, out = relay(pulse)
        check(relay(body)[1] == body | out, seed, "centre spared")
        check(relay(step(pulse))[1] == set(), seed, "late")
        check(not step(mark - {-3, 8}), seed, "physical erasure")
    for left, right in product((0, 1), repeat=2):
        def marked(l, r):
            return ({l} if left else set()) | ({r} if right else set())
        start = marked(-1, 6)
        mid, out = relay(start)
        back, returned = relay(out, True)
        check(mid == {-4, 9} | marked(-3, 8), start, mid)
        check(out == marked(-5, 10), start, out)
        check(back == {-2, 7} | marked(-3, 8), start, back)
        check(returned == start, start, returned)
    print("Two histories, both single cuts, double cut, spare/late controls, four relay states.")

    home = {0, 1, 4, 5}
    other = {-1, 2, 3, 6}
    check(step(home) == other and step(other) == home, "turnover")
    growing = other | {1}
    for t in range(12):
        check(set(range(1 - t, 4 + t)) <= growing, growing, t)
        growing = step(growing)
    print("Keeping site 1 for an extra tick: interval growth through 12 observations.")


def sample(dist, size, eps):
    """dist[i] is the probability of i X individuals in the preceding cohort."""
    n = len(dist) - 1
    out = [Q(0)] * (size + 1)
    for i, w in enumerate(dist):
        p = (1 - eps) * Q(i, n) + eps / 2
        for j in range(size + 1):
            out[j] += w * comb(size, j) * p**j * (1 - p)**(size - j)
    check(sum(out) == 1, n, size, eps)
    return out


def sample_checks():
    for plan in ("fixed", "growing", "reset", "copy"):
        a, b = [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1)]
        m = Q(1)
        for t in range(1, 9):
            n = t + 1 if plan == "growing" else 2
            eps = {"reset": Q(1), "copy": Q(0)}.get(plan, Q(1, (t + 1)**2))
            m *= 1 - eps
            a, b = sample(a, n, eps), sample(b, n, eps)
            tv = sum(abs(x - y) for x, y in zip(a, b)) / 2
            diff = sum(i * (y - x) for i, (x, y) in enumerate(zip(a, b))) / n
            check(diff == m and m <= tv <= n * m, plan, t)
            low = 1 - (1 - eps / 2)**n - (eps / 2)**n
            check(min(sum(a[1:-1]), sum(b[1:-1])) >= low, plan, t)
            if plan in ("fixed", "growing"):
                check(m == Q(t + 2, 2 * (t + 1)), plan, t)
            if plan == "growing" and t == 8:
                print("Growing cohort, t=8: mean gap", m, "TV", round(float(tv), 6))
    print("Four finite sampling schedules through generation 8, exact rationals.")


if __name__ == "__main__":
    archive_checks()
    trace_checks()
    sample_checks()
