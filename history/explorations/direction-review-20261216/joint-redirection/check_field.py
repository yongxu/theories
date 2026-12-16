"""Verify the field and total tests without reference observations."""

from itertools import permutations, product

from check_raw import gain, path

LINE = ((1, 0), (-1, 1), (0, -1))   # A, M, B
FOUR = ((1,), (-1,), (-1,), (1,))  # A, B, C, D
SMALL = range(-2, 3)


def apply(v, moves):
    v = list(v)
    for i, j, g in moves:
        v[j] += g*v[i]
    return tuple(v)


def invert(v, moves):
    return apply(v, [(i, j, -g) for i, j, g in reversed(moves)])


def inject(v, x, i=0):
    return tuple(a+x if k == i else a for k, a in enumerate(v))


def active(s):
    return {i for i, j in permutations(range(len(s)), 2) if gain(s[i], s[j])}


def check_weights():
    """Invert every contact, comparing a recovered total with transported weights."""
    n = 0
    for s in (LINE, FOUR):
        sites = range(len(s))
        pairs = list(permutations(sites, 2))
        for length in range(4):
            for plan in product(pairs, repeat=length):
                played = path(s, plan, live=True)
                if played is None:
                    continue
                moves, _ = played
                h = [1]*len(s)
                weights = [h[0]]
                for i, j, g in moves:
                    h[i] -= g*h[j]
                    weights.append(h[0])
                for cut, coefficient in enumerate(weights):
                    for v in product((-1, 0, 1), repeat=len(s)):
                        for x in (-1, 0, 1):
                            before = inject(invert(v, moves[cut:]), -x)
                            start = invert(before, moves[:cut])
                            error = sum(a*b for a, b in zip(v, h))-coefficient*x
                            assert error == sum(start)
                            n += 1
    return n


def three_and_four():
    n = 0
    tri, end = path(LINE, ((1, 2), (0, 1), (0, 2)), live=True)
    assert not active(end)
    for a, m, x in product(SMALL, repeat=3):
        initial = (a, m, -a-m)
        field = (-a, -a-m)
        assert tuple(gain(row, field) for row in LINE) == initial
        v = inject(apply(initial, tri[:2]), x)
        assert apply(v, tri[2:])[2] == x
        n += 1

    forward = ((0, 1), (0, 2))
    ab, ac = path(FOUR, forward, live=True)[0]
    for a, b, c, x in product(SMALL, repeat=4):
        v = (a, b, c, -a-b-c)
        # Initial total alone permits changing two old entries.
        u = (a+x, b-x, c, v[3])
        assert sum(u) == 0 and inject(apply(v, [ab]), x) == apply(u, [ab])
        n += 1

    onboard = {}
    for second in (ac[:2], ac[:2][::-1]):
        moves, s = path(FOUR, ((0, 1), second), live=True)
        i, j = second
        assert active(s) == {i, 3}
        for m, x, y in product(SMALL, repeat=3):
            initial = tuple(gain(row, (-m,)) for row in FOUR)
            v = apply(inject(apply(initial, [ab]), x), moves[1:])
            assert v[j] == x
            output = {}
            for a, b in permutations((i, 3)):
                more, rest = path(s, [(a, b)], live=True)
                assert not active(rest)
                output[a] = apply(inject(v, y, 3), more)[b]
            if i == 0:
                assert output[3] == x-y and output[i] == y-x
            else:
                assert output[3] == output[i] == y
            onboard.setdefault((i, m, y), set()).add((v[i], v[3]))
            n += 1
    assert all(len(z) == (len(SMALL) if i == 0 else 1)
               for (i, _, _), z in onboard.items())
    return n


if __name__ == "__main__":
    print("transport and inversion", check_weights())
    print("initial conditions and later contacts", three_and_four())
