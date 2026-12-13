"""Exact finite examples from shared-indices.zh.md. No empirical data."""

from fractions import Fraction
from itertools import combinations, product


def size(mask):
    return bin(mask).count("1")


def submasks(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s
    yield 0


def measure(c, groups, t):
    return sum(w * c[t & q] for q, w in groups.items())


def invert_and_compare(c):
    sets = [s for s in range(len(c)) if size(s) >= 2]
    weights = {q: (7 * q + 3) % 9 for q in sets}
    f = [measure(c, weights, t) for t in range(len(c))]
    h = {}
    for s in sets:
        h[s] = Fraction(sum((-1) ** size(t) * f[t] for t in submasks(s)), c[s])
        assert h[s] == sum(w for q, w in weights.items() if q & s == s)
        assert f[s] == sum(
            (-1) ** size(t) * c[t] * h[t] for t in submasks(s) if size(t) >= 2
        )
        even = {t: 1 for t in submasks(s) if t and size(t) % 2 == 0}
        odd = {t: 1 for t in submasks(s) if size(t) >= 3 and size(t) % 2}
        assert len(even) == 2 ** (size(s) - 1) - 1
        assert len(odd) == len(even) + 1 - size(s)
        for t in submasks(s):
            delta = measure(c, even, t) - measure(c, odd, t)
            assert delta == (c[s] if t == s else 0)
    recovered = {}
    for s in reversed(sets):
        recovered[s] = h[s] - sum(w for q, w in recovered.items() if q & s == s)
    assert recovered == weights


def check_threshold(c, d, choices):
    sets = [s for s in range(len(c)) if size(s) >= 2]
    tests = [t for t in sets if size(t) <= d]
    seen = {}
    limit = 2**d - 2
    for count in range(limit + 2):
        for qs in combinations(sets, count):
            for ws in product(choices, repeat=count):
                groups = dict(zip(qs, ws))
                key = tuple(measure(c, groups, t) for t in tests)
                if key in seen:
                    assert count == limit + 1
                    assert any(measure(c, groups, t) != measure(c, seen[key], t) for t in sets)
                    print(f"d={d}, first collision at {count} groups: {seen[key]}, {groups}")
                    return
                seen[key] = groups
    raise AssertionError("missing collision")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks")
    for n in range(2, 9):
        # Sites 0, ..., n-1 on a line. Nonempty span = last bit - first bit.
        line = [s.bit_length() - (s & -s).bit_length() for s in range(1 << n)]
        invert_and_compare(line)
    # Vertices in cyclic order, starting with a horizontal side of length 4.
    rectangle = [0, 0, 0, 4, 0, 5, 3, 6, 0, 3, 5, 6, 4, 6, 6, 7]
    invert_and_compare(rectangle)
    print("Inversion and parity examples passed on lines of 2–8 sites and a 4 × 3 rectangle.")
    check_threshold(rectangle, 2, (1, 2))
    check_threshold(rectangle, 3, (1,))


if __name__ == "__main__":
    main()
