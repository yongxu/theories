"""Replay the choices in the text with rational weights and integer reflections."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).resolve().parents[1] / "joint-redirection/check_attempts.py"))
check, execute, A = base["check"], base["execute"], base["A"]
powers = (2, 4, 6)
_, states = base["make"](powers)
phases = ((1, 0), (F(-3, 5), F(4, 5)), (F(-3, 5), F(-4, 5)))
weights = (F(3, 8), F(5, 16), F(5, 16))
indices = range(3)


def table(k, sign):
    rows = [[a * (1 + sign * k * (x*u + y*v)) for a, (u, v) in zip(weights, phases)]
            for x, y in phases]
    check(all(sum(row) == 1 and min(row) >= 0 for row in rows), rows)
    return rows


def run(state, chosen):
    calls = [((powers[i], 1), (-powers[i], -1)) for i in chosen]
    return execute(state, calls, live=False)


def test():
    check(table(1, -1) == [[0, F(1, 2), F(1, 2)], [F(3, 5), 0, F(2, 5)],
                          [F(3, 5), F(2, 5), 0]], "exclusion at full retention")
    for i, state in enumerate(states):
        for chosen in (indices, [j for j in indices if (i == 0) == (j == 0)]):
            check(run(state, chosen) == state - {A}, (state, chosen))
    for k in [F(0), F(1, 2), F(99, 100), F(1)]:
        # Preserve the first history and use the vertical readout to
        # decide whether to try 4 or 6. Check the actual final state.
        protected = []
        for state, (_, y) in zip(states, phases):
            q = (1 + k*y) / 2
            protected.append(sum(prob for prob, j in [(q, 1), (1-q, 2)]
                                 if run(state, [0, j]) == state - {A}))
        check(protected[0] == 1 and sum(protected) / 3 == F(2, 3) + 4*k/15, protected)
        for m, sign in [(1, 1), (2, -1)]:
            rows = table(k, sign)
            successes = []
            for i, (state, row) in enumerate(zip(states, rows)):
                rate = F(0)
                for o, p in enumerate(row):
                    chosen = [o] if m == 1 else [j for j in indices if j != o]
                    final = run(state, chosen)
                    check(final == (state - {A} if i in chosen else state), (state, o))
                    if final == state - {A}:
                        rate += p
                successes.append(rate)
            check(sum(successes) / 3 == (m + k) / 3, (m, k, successes))
            for column in zip(*rows):
                ordered = sorted(column, reverse=True)
                check(sum(max(p) for p in combinations(column, 2)) == ordered[0] + sum(ordered[:2]),
                      column)
                check(sum(p > 0 for p in column) == (2 if k == 1 and m == 2 else 3), column)
            if k == F(99, 100) and m == 2:
                check(1 - successes[0] == F(3, 800), successes)
                check(run(states[0], [1, 2]) == states[0] and
                      run(states[1], [1, 2]) == states[1] - {A}, states)
                print("Two attempts at k=.99, conditional success:", *successes)
    print("OK: 72 outcome branches, 24 protected branches, direct bit and blind attempts")


if __name__ == "__main__":
    test()
