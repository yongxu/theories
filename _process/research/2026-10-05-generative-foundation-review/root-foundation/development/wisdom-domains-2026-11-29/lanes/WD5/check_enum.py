"""Enumerate the scout's frozen grid directly over the four bits of every round."""
from itertools import product

STATES = tuple(product((False, True), repeat=2))
ROUNDS = tuple(product((False, True), repeat=4))
CC, DD = (True, True), (False, False)


def count(start, weights, horizon):
    p, q, g, h = weights
    total = end = avoid = 0
    for course in product(ROUNDS, repeat=horizon):
        state, weight, missed = start, 1, True
        for e1, e2, f1, f2 in course:
            weight *= (p if e1 else q) * (p if e2 else q)
            weight *= (g if f1 else h) * (g if f2 else h)
            state = ((state[1] or f1) and not e1, (state[0] or f2) and not e2)
            missed = missed and state != CC
        total += weight
        end += weight * (state == CC)
        avoid += weight * missed
    return total, end, avoid


def main():
    tested = 0
    for weights, start, n in product(product(range(3), repeat=4), STATES, (1, 2)):
        p, q, g, h = weights
        total, end, avoid = count(start, weights, n)
        b, u = ((p + q) * (g + h)) ** 2, (q * g) ** 2
        case = (weights, start, n)
        assert total == b ** n, case
        assert end >= u * b ** (n - 1), case
        assert avoid <= (b - u) ** n, case
        if n == 1:
            assert end == q*q * (g+h if start[0] else g) * (g+h if start[1] else g), case
        if g == 0:
            assert end == ((q*h) ** (2*n) if start == CC else 0), case
        tested += 1
    frozen = count(DD, (1, 1, 1, 1), 2)
    assert tested == 648 and frozen == (256, 25, 219), (tested, frozen)
    print(f"{tested} cases passed. From DD at unit weights, round two: endpoint 25/256, avoidance 219/256.")


if __name__ == "__main__":
    main()
