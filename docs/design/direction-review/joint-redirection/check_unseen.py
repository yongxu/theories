"""Keep the contact record and the material apart.

Enumerate the real two-attempt executions, including failure to act,
then check which of the local histories can select a successful one.
"""
from itertools import permutations, product

from check_local_choice import apply, start
from check_participants import act, mul
from check_replacement import contrasting


def origin():
    log, k, (a, h), (c, f), (h, g) = contrasting()
    initial, making, stock, pairs = start()
    u, v = [mul(*p) for p in pairs]
    m = mul(h, k)
    y, = [t for t in stock if mul(m, t) == u and mul(t, m) != u]
    prior = [*making, (a, h), (m, y), (h, g), (k, g), (k, g), (h, k), (h, k)]
    t, words, tape = apply(initial, dict.fromkeys(initial, ""), prior)
    assert t == log.keys() == stock | {k, u, v} and all(tape)
    return initial, prior, t, words, (a, h, c, f, g, k, v)


def allowed(t, protected, backup):
    assert protected <= t
    v = mul(*backup)
    commands = set()
    for i in (None, *t):
        probe = (i, v) if i is not None else None
        hit, inside = act(t, probe)
        _, end = act(inside, probe if hit else backup)
        if protected <= inside and end == t | {v}:
            commands.add(i)
    return commands


def both_orders(t, backup):
    """Try every first contact, and every possible answer-dependent finish."""
    z = mul(*backup)
    states = (t, t - {z})
    firsts = []
    for pair in product(t, repeat=2):
        first = [act(s, pair) for s in states]
        if any(not s <= inside for s, (_, inside) in zip(states, first)):
            continue
        if all(any(all(act(inside, p)[1] == t for hit, inside in first if hit == answer)
                   for p in [None, *permutations(t | {new for _, mid in first for new in mid}, 2)])
               for answer in (False, True)):
            firsts.append(pair)
    assert all(z in p for p in firsts)
    return {x for p in firsts for x in p if x != z}


def compare(t, k, f, a, h, v):
    """Independent execution of the three observables on both branches."""
    observed = {}
    for x in permutations(range(4)):
        receipt = []
        for start in (t, t - {v}):
            hit, mid = act(start, (x, v))
            _, end = act(mid, (x, v) if hit else (a, h))
            receipt.append((hit, start <= mid, end == start | {v}))
        observed.setdefault(tuple(receipt), set()).add(x)
    for start in (t, t - {v}):
        mid = start
        for x in (k, f):
            hit, mid = act(mid, (x, v))
            assert start <= mid
            if hit:
                _, mid = act(mid, (x, v))
                break
        else:
            _, mid = act(mid, (a, h))
        assert mid == start | {v}
    return observed


def check():
    _, _, intact, words, (a, h, c, f, g, k, v) = origin()
    stay = [(h, c), (h, c)]
    hidden = [(h, g), (v, h)]
    direct = [(h, g), (f, v)]
    middle = intact - {k}
    left = middle - {c}
    for t, p, expected in ((intact, intact, {k}), (middle, middle, set()),
                           (left, left, {f}), (middle, left, {f}),
                           (intact, intact - {c}, {k, f})):
        assert allowed(t, p, (a, h)) == expected
    for calls in (stay, hidden):
        assert all(f not in (x, y, mul(x, y)) for x, y in calls)
    for n in range(3):
        outcomes = [apply(intact, words, seq[:n]) for seq in (hidden, direct)]
        assert outcomes[0][::2] == outcomes[1][::2]
    logs = []
    for seq, t in ((stay, intact), (hidden, left), (direct, left)):
        stock, local, tape = apply(intact, words, seq)
        assert t == stock and all(tape)
        logs.append(local[f])
        if seq == hidden:
            continue
        for extra in ([], [(a, h)]):
            s, log, heard = apply(t, local, extra)
            assert all(heard) and (v in s) == (not extra)
            send, = [x for x in s if log[x] in {"LL", "LLRR"}]
            assert send == (k if seq == stay else f)
            assert send in allowed(s, s, (a, h))
    assert logs == ["L", "L", "LL"]
    print("Safe issuers K, nobody, f. Two different protections and four direct handovers checked.")
    _, _, _, ((b, _), _) = start()
    u = mul(b, g)
    d = mul(h, mul(h, b))
    e = mul(u, g)
    first = [(k, b), (a, d)]
    other = [(u, g), (a, k)]
    for seq in (first, other):
        assert all({f, h}.isdisjoint((x, y, mul(x, y))) for x, y in seq)
        assert [len(apply(intact, words, seq[:i])[0]) for i in range(3)] == [11, 10, 9]
    assert apply(intact, words, first)[0] == left
    assert apply(intact, words, other)[0] == intact - {d, e}
    for t, good in ((intact, {k}), (middle, set()), (intact - {c}, {k, f, h}),
                    (left, {f, h}), (intact - {d, e}, {k})):
        assert both_orders(t, (a, h)) == good
    full = compare(intact, k, f, a, h, v)
    after = compare(left, k, f, a, h, v)
    assert len(full) == 3 and full.keys() == after.keys()
    safe = ((True, True, True), (False, True, True))
    assert full[safe] == {k} and after[safe] == {f}
    print("Five states including reversed departures, three sets of responses, all 24 named probes.")


if __name__ == "__main__":
    check()
