"""Replay paired removals and all queries of depth at most three on two ports."""

from itertools import product


def side(x):
    return (x > 0) - (x < 0)


def settle(p, q):
    # Reverse the orientation of the second input before counting.
    a, b = p[0] + q[1], p[1] + q[0]
    while a and b:
        a -= 1
        b -= 1
    return a, b


def pulses():
    cases = 0
    for a, b, c, d in product(range(8), repeat=4):
        x, y = settle((a, b), (c, d))
        assert not (x and y)
        assert x-y == (a-b)-(c-d)
        cases += 1
    return cases


def record(inputs, plan):
    v = list(inputs)
    out = []
    for i, j in plan:
        v.append(v[i]-v[j])
        out.append(side(v[-1]))
    return tuple(out)


def experiments():
    # Each unrestricted pair occurs by choosing the two marginals independently.
    all_pairs = list(product(range(-5, 6), repeat=2))
    joint = [(a, b) for a, b in all_pairs if abs(a-b) <= 1]
    assert all({p[i] for p in joint} == set(range(-5, 6)) for i in range(2))
    two = three = spurious = restricted = 0
    for p, q in product(product(range(2), repeat=2), product(range(3), repeat=2)):
        plan = (p, q)
        assert {record(x, plan) for x in all_pairs} == {record(x, plan) for x in joint}
        two += 1
        for r in product(range(4), repeat=2):
            plan = (p, q, r)
            extra = {record(x, plan) for x in all_pairs} - {record(x, plan) for x in joint}
            if all((i < 2) == (j < 2) for i, j in plan):
                assert not extra
                restricted += 1
            spurious += bool(extra)
            three += 1
    witness = ((0, 1), (2, 1), (2, 3))
    assert record((3, 1), witness) == (1, 1, 1)
    assert all(record(p, witness) != (1, 1, 1) for p in joint)
    return two, three, restricted, spurious


if __name__ == "__main__":
    print("Counts replayed:", pulses())
    print("Two, three, same-kind triples, triples with extra outcomes:", experiments())
