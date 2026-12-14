"""Replay signed packets. Independently check against the sum over distinct sites."""

from itertools import product

from check_pulse import add, cancelled, during, payment, push, sample, star


def times(n, x):
    return tuple(n*z for z in x)


def recalled(p, now):
    n, w, _ = p
    def both(t, z):
        if t == 0:
            return 0, z
        if t == n*z:
            return z, 0
        return -z, z
    return tuple(zip(*(both(t, z) for t, z in zip(w, now))))


def arrival(rows, data, b, i, p):
    n, w, y = p
    x, z = rows[b], rows[i]
    nxt = rows.copy()
    nxt[b] = cancelled(add(w, times(n, z)), x)
    nxt[i] = add(add(x, z), nxt[b], -1)
    recovered = recalled(p, nxt[i])
    assert recovered == (x, z)
    a, u, c = during(*recovered, data[i])
    new = data.copy()
    new[b], new[i] = 0, data[i]+n
    return nxt, i, (n+a, add(w, u), y+c), new


def contact(rows, data, b, i):
    p = during(rows[b], rows[i], data[b])
    if p[0]*p[2] > 0:
        return arrival(rows, data, b, i, p)
    return None


def attempt(r, i):
    rows, b, p, v = r
    u = cancelled(add(times(p[0], rows[b]), p[1]), times(-1, rows[b]))
    q = sample(push(sample(p, u), u, -1), rows[i])
    if q[0]*q[2] > 0:
        return arrival(rows, v, b, i, push(q, u, -1))
    restored = sample(push(sample(q, rows[i], -1), u), u, -1)
    return rows, b, restored, v


def after_tie(r, initial, seen):
    rows, b, packet, data = r
    assert packet == (0, (0,)*len(rows[b]), 0)
    assert data == [0 if i in seen else z for i, z in enumerate(initial)]
    for i, z in enumerate(data):
        assert attempt(r, i) == r
        starts = [j for j in range(len(rows)) if contact(rows, data, i, j) is not None]
        assert starts == ([b] if z else [])
        if z:
            returned = contact(rows, data, i, b)
            t, c, _, w = returned
            assert t == rows and c == b and w[b] == z
            for j in range(len(rows)):
                assert attempt(returned, j) == returned
                if w[j] and j != b:
                    both = contact(t, w, j, b)
                    assert both[0] == rows and both[3][b] == z + w[j]
                    assert all(attempt(both, k) == both for k in range(len(rows)))
                if j == b:
                    continue
                again = contact(t, w, c, j)
                assert again[0] != t and again[3][j] == z+w[j]
                for k in range(len(rows)):
                    assert (attempt(again, k) != again) == (k not in (b, j) and z+w[j] != 0)


def replay():
    rows = star(4)
    trials = stops = checked = 0
    by_count = {2: 0, 3: 0, 4: 0}
    for initial in product(range(-2, 3), repeat=4):
        start = contact(rows, list(initial), 0, 1)
        if initial[0] == 0:
            assert start is None
            continue
        assert contact(rows, list(initial), 0, 0) is None
        for stream in product(range(4), repeat=3):
            r, b, prev = start, 1, 0
            seen = {0, 1}
            total = initial[0]+initial[1]
            assert r[2] == during(rows[0], rows[1], total)
            frozen = total == 0
            for i in stream:
                old, _, _, amounts = r
                nxt = attempt(r, i)
                trials += 1
                if frozen or i in (prev, b):
                    assert nxt == r
                else:
                    seen.add(i)
                    total = sum(initial[k] for k in seen)
                    t, v = payment(old, amounts, b, i)
                    assert v[b] == 0 and v[i] == total
                    assert nxt == (t, i, during(old[b], old[i], total), v)
                    prev, b = b, i
                    frozen = total == 0
                r = nxt
            if frozen:
                stops += 1
                by_count[len(seen)] += 1
                after_tie(r, initial, seen)
                checked += 1
    assert trials == 96000 and checked == stops == 9848
    print("First cancellation by distinct site count:", by_count)
    print("Signed attempts, paths stopped, post-stop checks:", trials, stops, checked)


def examples():
    # Site indices in these two examples are M, B, A, C in that order.
    rows = star(4)
    v = [1, -1, 2, -2]
    early = contact(rows, v, 0, 1)
    late = attempt(attempt(contact(rows, v, 0, 2), 1), 3)
    assert early[3] == [0, 0, 2, -2] and late[3] == [0]*4
    after_tie(early, v, {0, 1})
    after_tie(late, v, set(range(4)))
    r = contact(rows, [1, 0, 0, -1], 0, 1)
    for i in (2, 0, 1)*20:
        assert attempt(r, i) != r
        r = attempt(r, i)
        assert attempt(r, 3)[3] == [0]*4


if __name__ == "__main__":
    examples()
    replay()
