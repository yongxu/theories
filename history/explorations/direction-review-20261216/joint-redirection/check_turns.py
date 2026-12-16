"""Check ordered opportunities, actual successes and the local self-test."""

from collections import Counter
from itertools import permutations, product

from check_amount import contact
from check_pulse import during, star
from check_raw import gain


def simulate(rows, data, trials, inward=False):
    # No role is read by the update. Inspect the central site for the assertions only.
    moves = []
    for i, j in trials:
        if inward:
            n, _, y = during(rows[i], rows[i], data[i])
            if n != -y:
                continue
        q = contact(rows, data, i, j)
        hub = next(k for k, row in enumerate(rows) if gain(row, row) < -1)
        assert bool(q) == bool(data[i] and i != j and hub in (i, j))
        if q is not None:
            nxt, _, _, v = q
            assert sum(v) == sum(data)
            assert v[i] == 0 and v[j] == data[j]+data[i]
            assert gain(nxt[j], nxt[j]) < -1
            if inward:
                assert nxt == rows
            moves.append((i, j))
            rows, data = nxt, v
    return rows, data, moves


def full_round():
    places = range(3)
    pairs = list(permutations(places, 2))
    rows = star(3)
    groups = Counter()
    examined = blocks = 0
    for order in permutations(pairs):
        contiguous = all(abs(order.index((i, j))-order.index((i, k))) == 1
                         for i, j, k in permutations(places))
        for v in product((-1, 0, 1), repeat=3):
            t, w, moves = simulate(rows, list(v), order)
            hub = next(i for i, x in enumerate(t) if gain(x, x) < -1)
            if contiguous:
                assert w[hub] == sum(v) and all(w[i] == 0 for i in places if i != hub)
                blocks += 1
            if v == (1, 0, -1):
                groups["zero" if not any(w) else "nonzero"] += 1
            _, end, _ = simulate(rows, list(v), order, True)
            assert end == [sum(v), 0, 0]
            examined += 1
    print("All orders and inputs, uninterrupted blocks, one chosen input:", examined, blocks, groups)
    assert examined == 19440 and blocks == 1296 and sum(groups.values()) == 720


def transposition():
    # Sites M, B and A in this order.
    rounds = [(2, 1), (1, 2), (0, 1), (2, 0), (0, 2), (1, 0)]
    revised = rounds.copy()
    revised[2], revised[3] = rounds[3], rounds[2]
    for n in (0, 1, 2, 17, 101):
        initial = [1, 0, -1]
        rows = star(3)
        t, w, moves = simulate(rows, initial, rounds*(n+2))
        assert t == rows and w == initial and moves == [(0, 1), (1, 0)]*(n+2)
        t, w, moves = simulate(rows, initial, rounds*n+revised+rounds)
        assert t == rows and w == [0, 0, 0] and moves == [(0, 1), (1, 0)]*n+[(2, 0)]


if __name__ == "__main__":
    full_round()
    transposition()
