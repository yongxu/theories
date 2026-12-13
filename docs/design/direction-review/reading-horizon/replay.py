"""Independent finite check. Evolve 3x3 integer matrices, not the two counts."""
from typing import NamedTuple


A, C = (1, 1, 1), (1, 1, -1)
ZERO = ((0, 0, 0),) * 3


def check(condition, *evidence):
    if not condition:
        raise ValueError(evidence)


class Live(NamedTuple):
    matrix: tuple
    funds: int


def sample(matrix, z):
    fields = tuple(sum(w * x for w, x in zip(row, z)) for row in matrix)
    next_matrix = tuple(tuple(w + s * t for w, t in zip(row, z))
                        for row, s in zip(matrix, z))
    hit = all(x * h > 0 for x, h in zip(z, fields))
    return next_matrix, (fields[-1] > 0) - (fields[-1] < 0), hit


def born(training):
    matrix, source, funds = ZERO, 162, 0
    for z in training:
        matrix, _, hit = sample(matrix, z)
        source -= 1
        funds += hit
    count = min(130 // 13, funds // 20)
    check((source, funds, count) == (124, 36, 1), training, source, funds, count)
    return Live(matrix, funds - 20 * count)


def step(pair, k):
    """All earnings accrue before renewal. An empty slot never returns."""
    earnings = [0, 0]
    matrices = [s.matrix if s else None for s in pair]
    routes = [[], []]
    for z, supply in ((A, {1: 20, -1: 0}), (C, {1: 10, -1: 10})):
        users = {1: [], -1: []}
        for i, matrix in enumerate(matrices):
            if matrix is not None:
                matrices[i], port, _ = sample(matrix, z)
                routes[i].append(port)
                if port:
                    users[port].append(i)
        for port, indices in users.items():
            for i in indices:
                earnings[i] += supply[port] // len(indices)
    arrived = [None, None]
    for i, old in enumerate(pair):
        if old is not None:
            for _ in range(k * routes[i].count(1)):
                matrices[i], _, _ = sample(matrices[i], A)
            remainder = old.funds + earnings[i] - 20
            if remainder >= 0:
                arrived[i] = Live(matrices[i], remainder)
    return tuple(arrived), tuple(earnings), routes


def main():
    start = born([A, C] * 19), born([A, C] + [A] * 36)
    other = born([A, C] * 18 + [C, C]), start[1]
    # Search in order of horizon. Include empty, boundary, death and solo rounds.
    history = [start]
    for _ in range(96):
        after, income, _ = step(history[-1], 1)
        check(income == (20, 20) and all(s and s.funds == 16 for s in after), after)
        history.append(after)
    traces = [() for _ in history]
    fixed = history.copy()
    initial = history.copy()
    for horizon in range(129):
        by_record, by_time = {}, {}
        for m, record in enumerate(traces):
            proposed = min(horizon, 37 + m)
            check(by_record.setdefault(record, proposed) == proposed and
                  by_time.setdefault(proposed, record) == record, horizon, m, record)
        check(len(by_record) == max(1, horizon - 36), horizon, len(by_record))
        if horizon == 128:
            break
        for m, state in enumerate(history):
            history[m], income, _ = step(state, 3)
            traces[m] += (income,)
            fixed[m], unchanged, _ = step(fixed[m], 1)
            check(unchanged == (20, 20), m, horizon, unchanged)
    for m, (before, record) in enumerate(zip(initial, traces)):
        check(all(s.funds == 16 for s in before), m, before)
        t = 37 + m
        expected = ((20, 20),) * t + ((10, 20), (15, 15), (15, 15)) + ((0, 30),) * 128
        check(record == expected[:128], m, record)
    for t in range(38):
        start, income, ports = step(start, 3)
        other, alt, shifted = step(other, 3)
        if t < 37:
            check((income, ports, [s.funds for s in start]) ==
                  (alt, shifted, [s.funds for s in other]), t)
        else:
            check((income, alt) == ((10, 20), (20, 20)), t, income, alt)
    print("matrix replay passed: m=0..96, H=0..128, both rules and equal-age pair")


if __name__ == "__main__":
    main()
