"""Independent finite checks of changing contacts and raw local readings."""

from itertools import permutations, product


def gain(u, v):
    return -sum(x*y for x, y in zip(u, v))


def path(initial, plan, *, live=False):
    """Recompute the transmission coefficient *before* each contact."""
    s = list(initial)
    out = []
    for i, j in plan:
        g = gain(s[i], s[j])
        if live and (i == j or not g):
            return None
        out.append((i, j, g))
        s[j] = tuple(y+g*x for x, y in zip(s[i], s[j]))
    return out, s


def play(v, moves, split, x):
    """Full values at time 0, after each contact and just after the input at 0."""
    v = list(v)
    history = [tuple(v)]
    for t in range(len(moves)+1):
        if t == split:
            v[0] += x
            history.append(tuple(v))
        if t < len(moves):
            i, j, g = moves[t]
            v[j] += g*v[i]
            history.append(tuple(v))
    return tuple(zip(*history))


def recognizes_two(prior, request):
    """B sees its own initial value. Only the unknown A column remains.

    Test separation of *all* nonzero integer inputs in the two-site case.
    A rational dependence gives an integer collision by clearing denominators.
    """
    if not any(prior):
        return any(request)
    i = next(k for k, x in enumerate(prior) if x)
    return any(a*request[i] != b*prior[i] for a, b in zip(prior, request))


def two_sites():
    vectors = list(product(range(-2, 3), repeat=2))
    totals = {2: 0, 3: 0, None: 0}
    for a, b in product(vectors, repeat=2):
        expected = None
        if gain(a, b):
            if gain(a, a) != -1:
                expected = 2
            elif gain(b, b) not in (-1, -2):
                expected = 3
        found = None
        for k in range(4):
            for plan in product(((0, 1), (1, 0)), repeat=k):
                data = path((a, b), plan, live=True)
                if data is None:
                    continue
                moves, _ = data
                for split in range(k+1):
                    prior = play((1, 0), moves, split, 0)[1]
                    request = play((0, 0), moves, split, 1)[1]
                    if recognizes_two(prior, request) and found is None:
                        found = k
        assert found == expected, (a, b, found, expected)
        totals[found] += 1
    return totals


def small():
    # One unit applied initially or at the split. Linearity makes these
    # two columns independent of the other initial values.
    n = 0
    vectors = list(product(range(-1, 2), repeat=2))
    low = [v for v in vectors if gain(v, v) >= -1]
    for a, m, b in product(low, vectors, low):
        for k in range(4):
            for plan in product(permutations(range(3), 2), repeat=k):
                moves, _ = path((a, m, b), plan)
                for split in range(k+1):
                    prior = play((1, 0, 0), moves, split, 0)[2]
                    request = play((0, 0, 0), moves, split, 1)[2]
                    assert request == prior or not any(request), (a, m, b, plan, split)
                    n += 1
    return n


def compare():
    cases = [
        (((1, 0), (-1, 1), (0, -1)), ((1, 2), (0, 1), (0, 2))),
        (((1,), (-1,), (-1,), (1,)), ((0, 1), (0, 2))),
    ]
    n = 0
    for initial, plan in cases:
        moves, final = path(initial, plan, live=True)
        assert not any(gain(final[i], final[j])
                       for i in (1, 2) for j in range(len(initial)) if i != j)
        # In the line, the middle site remains nonzero but is isolated.
        assert final[1:3] == ([(0, 1), (0, 0)] if len(initial) == 3 else [(0,), (0,)])
        for v in product(range(-2, 3), repeat=len(initial)):
            for x in range(-3, 4):
                h = play(v, moves, len(plan)-1, x)
                first = h[1][-3] - h[1][-4]
                last = h[2][-1] - h[2][-2]
                assert (first, last) == (v[0], v[0]+x)
                if x in (0, 1):
                    assert (first % 2 == 1-last % 2) == bool(x)
                n += 1
    return n


def revived():
    # The extra component from the final division makes a third contact legal.
    plan = ((0, 1), (2, 1), (0, 1))
    assert path(((1,), (-1,), (-1,), (1,)), plan, live=True) is None
    s = ((0, 0, 1), (1, 0, -1), (-1, 0, -1), (0, 0, 1))
    moves, _ = path(s, plan, live=True)
    n = 0
    for v in product(range(-2, 3), repeat=4):
        for x in range(-3, 4):
            h = play(v, moves, 2, x)[1]
            assert (h[-1]-h[-2]) - (h[1]-h[0]) == x
            n += 1
    return n


def intervening():
    # Compute the protocol from actual local measurements, including
    # arbitrary signed offsets. Check a separate finite obstruction
    # by testing every two-coloring of the q possible residues.
    plan = ((0, 1), (3, 0), (0, 2))
    n = 0
    for q in range(2, 12):
        s = ((1,), (-1,), (-q,), (q,))
        moves, _ = path(s, plan, live=True)
        factor = (1-q*q)*q
        assert [g for _, _, g in moves] == [1, -q, factor]

        def label(x):
            r = x % q
            return 2 if q % 2 and r == 0 else r % 2

        for v in product(range(-2, 3), repeat=4):
            for x in (0, 1):
                h = play(v, moves, 2, x)
                old = h[1][1] - h[1][0]
                new, rem = divmod(h[2][-1]-h[2][-2], factor)
                assert not rem and (new-old-x) % q == 0
                assert (label(old) == label(new-1)) == bool(x)
                n += 1
        two = any(all(c[j] != c[j-1] for j in range(q))
                  for c in product((0, 1), repeat=q))
        assert two == (q % 2 == 0)
    return n


if __name__ == "__main__":
    print("shortest two-site times", two_sites())
    print("single-receiver schedules and splits", small())
    print("two complementary readings", compare())
    print("one-site recovery with a fresh component", revived())
    print("agreement after one intervening contact", intervening())
