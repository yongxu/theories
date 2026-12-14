"""No externally supplied pair. Apply each site's own offer and reply conditions."""

from collections import Counter
from itertools import product

from check_amount import contact
from check_pulse import during, star
from check_raw import gain


def strong(n, row):
    x, _, y = during(row, row, n)
    return x*y < -x*x


def asks(x, y, a, b, permit, guard):
    n, _, r = during(x, y, a)
    if guard and b*(b+r) < 0:
        return False
    return permit(a) and n*r > 0 and (
        (not b and strong(r, y)) or (r*b < 0 and strong(a, x)))


def together(rows, v, permit, guard=False):
    sends = [[] for _ in rows]
    gets = [[] for _ in rows]
    for i, x in enumerate(rows):
        for j, y in enumerate(rows):
            if asks(x, y, v[i], v[j], permit, guard):
                sends[i].append(j)
                gets[j].append(i)
    settled = [(i, targets[0]) for i, targets in enumerate(sends)
               if len(targets) == 1 and len(gets[targets[0]]) == 1]
    assert len(settled) <= 1
    if not settled:
        return rows, v, None
    i, j = settled[0]
    t, _, _, w = contact(rows, v, i, j)
    return t, w, (i, j)


def criterion(rows, v, permit):
    t, w, a = together(rows, v, permit)
    u, z, b = together(t, w, permit)
    assert rows == t
    selected = [i for i, z in enumerate(v) if z and permit(z)]
    if len(selected) != 1:
        assert a is None and b is None
    else:
        i, = selected
        assert a == (i, 0) and w[0] == v[i]
        opposed = [j for j, z in enumerate(v) if z*v[i] < 0]
        if len(opposed) != 1:
            assert b is None and u == rows
        else:
            j, = opposed
            steps = 2
            assert b == (0, j)
            assert u != rows and gain(rows[j], rows[i]) == 0 and gain(u[j], u[i]) == 1
            remaining = [k for k, n in enumerate(v) if k not in (i, j) and n*z[j] < 0]
            after, final, c = together(u, z, permit)
            if permit(z[j]) and len(remaining) == 1:
                steps = 3
                k, = remaining
                assert c == (j, k) and gain(rows[j], rows[k]) == 0
                assert gain(u[j], u[k]) == 1 and final[k] != v[k]
                assert final[k] == v[k]+v[j]+v[i] == sum(v)
                assert not any(n for l, n in enumerate(final) if l != k)
                assert together(after, final, permit) == (after, final, None)
                if not sum(v):
                    assert 0 < v[k]*v[i] and v[k] != v[i]
                    assert not permit(v[k]) and permit(-v[k])
            else:
                assert (after, final, c) == (u, z, None)
            return steps
    return int(a is not None)


def early():
    # M, B, A, C. Begin at the actual first cancellation.
    t, _, packet, w = contact(star(4), [1, -1, 2, -2], 0, 1)
    assert packet == (0, (0, 0, 0), 0)
    assert w == [0, 0, 2, -2]
    for plus, minus in product((False, True), repeat=2):
        def permit(n):
            return plus if n > 0 else minus
        q, v, a = together(t, w, permit)
        u, z, b = together(q, v, permit)
        if plus == minus:
            assert (q, v, a) == (t, w, None) and (u, z, b) == (t, w, None)
        else:
            src, dst = (2, 3) if plus else (3, 2)
            assert a == (src, 1) and b == (1, dst)
            assert z == [0]*4 and gain(u[2], u[3]) == 1
            assert gain(u[3], u[0]) == int(plus)
    # If the two contributions are admitted separately, both can
    # reach B before B makes another call. No new link then forms.
    for i, j in ((2, 3), (3, 2)):
        p, _, _, v = contact(t, w, i, 1)
        q, _, _, z = contact(p, v, j, 1)
        assert p == t == q and z == [0]*4


def new_reading():
    # A and D can each address B but neither can directly reach C.
    r, _, packet, v = contact(star(5), [5, -5, 2, -3, 1], 0, 1)
    assert packet == (0, (0, 0, 0, 0), 0) and v == [0, 0, 2, -3, 1]
    assert gain(r[3], r[4]) == 0

    def one(n):
        return n % 3 == 2

    def two(n):
        return n > 0 and n % 3 == 2

    assert all(one(n) == two(n) for n in (5, -5, 2, -3, 1))
    before = star(5), [5, -5, 2, -3, 1]
    for f in (one, two):
        assert together(*before, f) == (*before, None)
        assert together(*before, f, True) == (r, v, (0, 1))
    for guard in (False, True):
        q, w = r, v
        for pair in ((2, 1), (1, 3)):
            assert all(one(n) == two(n) for n in w)
            left = together(q, w, one, guard)
            assert left == together(q, w, two, guard)
            q, w, actual = left
            assert actual == pair
        assert gain(q[3], q[4]) == 1 and w == [0, 0, 0, -1, 1]
        _, final, called = together(q, w, one, guard)
        assert called == (3, 4) and final == [0]*5
        assert together(q, w, two, guard) == (q, w, None)


def compare_guards():
    # The initial tie in the four-site example remains externally given.
    assert together(star(4), [1, -1, 2, -2], lambda n: n > 0, True)[2] is None
    for data, before, after in (([0, 2, -1], True, False),
                                ([0, 5, -8, -1], False, True)):
        for guard, ok in enumerate((before, after)):
            rows = star(len(data))
            t, w, first = together(rows, data, lambda n: n > 0, guard)
            assert first == (1, 0)
            u, _, next_pair = together(t, w, lambda n: n > 0, guard)
            assert (u != rows) == ok == (next_pair is not None)
    # Four successive exchanges from a vacant centre are possible with the guard.
    rows, v = star(5), [0, 5, -8, 4, -1]
    for pair in ((1, 0), (0, 2), (2, 3), (3, 4)):
        rows, v, actual = together(rows, v, (5, -3, 1).__contains__, True)
        assert actual == pair
    assert v == [0]*5


if __name__ == "__main__":
    early()
    new_reading()
    compare_guards()
    assert criterion(star(4), [0, 1, -2, 2], lambda n: abs(n) == 1) == 3
    values = (-3, -2, -1, 1, 2, 3)
    tested = Counter()
    for places in (3, 4, 5):
        stock = star(places)
        for data in product(range(-3, 4), repeat=places-1):
            for bits in product((False, True), repeat=len(values)):
                policy = dict(zip(values, bits))
                policy[0] = False
                steps = criterion(stock, [0, *data], policy.__getitem__)
                tested[sum(data) == 0, steps] += 1
    assert sum(tested.values()) == 178752
    assert tested[True, 3] == 480 and tested[False, 3] == 960
    assert all(tested[balanced, steps] > 0 for balanced in (False, True) for steps in range(4))
    print("Balanced, steps and actual cases:", sorted(tested.items()))
