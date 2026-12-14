"""Replay offers with primitive packet operations. Compare using historical names only afterwards."""

from itertools import product

from check_raw import gain


def add(u, v, k=1):
    return tuple(x + k*y for x, y in zip(u, v))


def cancelled(total, field):
    return tuple(0 if t else w for t, w in zip(total, field))


def push(p, row, k=1):
    n, w, z = p
    return n, add(w, row, k*n), z


def sample(p, row, k=1):
    n, w, z = p
    return n, w, z + k*gain(w, row)


def during(x, y, n=1):
    return sample(push((n, (0,)*len(x), 0), x), y)


def divide(rows):
    # The first place divides again, keeping all old components.
    return [(-1, *rows[0]), *((0, *v) for v in rows[1:]), (1, *(0 for _ in rows[0]))]


def payment(rows, v, b, i):
    x, y = rows[b], rows[i]
    assert b != i and gain(x, y) == 1
    total = add(x, y)
    t, u = rows.copy(), v.copy()
    t[b] = cancelled(total, x)
    t[i] = add(total, t[b], -1)
    u[b], u[i] = 0, v[b]+v[i]
    return t, u


def probe(r, i):
    rows, b, packet, v = r
    if i == b:
        return r
    returned = cancelled(add(rows[b], packet[1]), packet[1])
    p = push(sample(packet, returned), returned, -1)
    q = sample(p, rows[i])
    if not q[2]:
        return rows, b, sample(push(q, returned), returned, -1), v
    t, u = payment(rows, v, b, i)
    return t, i, push(q, returned, -1), u


def star(n):
    rows = [()]
    for _ in range(n-1):
        rows = divide(rows)
    return rows


def exercise(n, length):
    rows = star(n)
    initial = list(range(1, n+1))
    t, v = payment(rows, initial, 0, 1)
    start = (t, 1, during(rows[0], rows[1]), v)
    changed = trials = 0
    for stream in product(range(n), repeat=length):
        r, previous = start, 0
        for i in stream:
            old, b, packet, data = r
            nxt = probe(r, i)
            trials += 1
            if i in (b, previous):
                assert nxt == r
            else:
                x, y = old[b], old[i]
                shape, amounts = payment(old, data, b, i)
                assert nxt == (shape, i, during(x, y), amounts)
                assert shape != old and sum(amounts) == sum(initial)
                previous = b
                changed += 1
            r = nxt
    return trials, changed


if __name__ == "__main__":
    for size in (3, 4, 5):
        print("Sites, attempted visits and actual handoffs:", size, exercise(size, 5))
