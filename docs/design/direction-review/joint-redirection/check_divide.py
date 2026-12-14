"""Separate checks of direct contact, division and inherited readings."""

from itertools import product

from check_raw import gain


def children(u, part, c):
    rest = tuple(a-b for a, b in zip(u, part))
    assert all(b*r >= 0 for b, r in zip(part, rest))
    return (c, *part), (-c, *rest)


def isolate(u, k, unit):
    piece = u[k]
    assert piece
    if unit:
        piece = 1 if piece > 0 else -1
    c = int(piece == u[k])
    child, rest = children(u, tuple(piece if j == k else 0 for j in range(len(u))), c)
    assert gain(child, rest)
    return child


def sides():
    witnesses = hidden = shared = 0
    for u, v in product(product(range(-2, 3), repeat=2), repeat=2):
        terms = [a*b for a, b in zip(u, v)]
        possible = [k for k, z in enumerate(terms) if z]
        if not possible:
            assert not gain(u, v)
            continue
        hidden += not gain(u, v)
        for k in possible:
            whole = isolate(u, k, False)
            assert gain(whole, (0, *v)) == -terms[k]
            a = isolate(u, k, True)
            b = isolate((0, *v), k+1, True)
            assert abs(gain((0, *a), b)) == 1
            shared += 1
        for m in range(2, 6):
            enabled = any(gain(isolate(u, k, False), (0, *v)) % m for k in possible)
            assert enabled == any(z % m for z in terms)
            witnesses += 1
    return witnesses, hidden, shared


def units():
    # Opposite rows +2 and -2. Exhaust all two-child allocations
    # of the old component. A new private axis cannot meet the outsider.
    for x in range(3):
        for c in range(-3, 4):
            for piece in children((2,), (x,), c):
                assert gain(piece, (0, -2)) % 2 == 0
    first, _ = children((2,), (1,), 0)
    second, _ = children((0, -2), (0, -1), 0)
    assert gain((0, *first), second) == 1


def return_to_zero():
    n = 0
    for c, x in product(range(-3, 4), repeat=2):
        a, b = children((0, 0), (0, 0), c)
        g = gain(a, b)
        assert g == c*c
        all_exact = True
        for v, left, right in product(range(-3, 4), repeat=3):
            u, w = v+left, x-v+right
            target = x+left+right
            all_exact &= w+g*u == u+g*w == target
            n += 1
        assert all_exact == (abs(c) == 1)
    return n


if __name__ == "__main__":
    print("whole, cancellations, shared", sides())
    units()
    print("divisions of a vanished row", return_to_zero())
