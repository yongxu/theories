"""Cross-check the two deadlines by running actual integer reflections."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

review = Path(__file__).resolve().parents[1]
base = runpy.run_path(str(review / "reading-in-time/examples.py"))
states, run, check, A = (base[n] for n in ("states", "run", "check", "A"))
ids = range(3)


def scores(rows, lists):
    return tuple(sum((p for p, chosen in zip(row, lists, strict=True)
                      if run(state, chosen) == state - {A}), F(0))
                 for state, row in zip(states, rows, strict=True))


def test():
    rows = base["table"](1, -1)
    # Enumerate all full-length one-try lists and all two-try omissions.
    singles = [scores(rows, [[i] for i in cols]) for cols in product(ids, repeat=3)]
    pairs = [scores(rows, [[i for i in ids if i != z] for z in cols])
             for cols in product(ids, repeat=3)]
    short = scores(rows, [[1], [0], [0]])
    long = scores(rows, [[1, 2], [0, 2], [0, 1]])
    check(short == (1, F(3, 5), 0) and sum(short) == max(map(sum, singles)), short)
    check(long == (1, 1, 1) and pairs.count(long) == 1, long)
    check((sum(short) + sum(long)) / 6 == F(23, 30), (short, long))
    # All long branches with the same positive support must work.
    excluded = base["table"](F(99, 100), -1)
    check(all(min(scores(excluded, [[i for i in ids if i != z] for z in cols])) < 1
              for cols in product(ids, repeat=3)), "no full cover at .99")

    # The two projections on ±(2,-1)/sqrt(5) have weights
    # 1/2 + c/sqrt(5). Evaluate constants and coefficients separately.
    coeff = [(2*x-y)/F(2) for x, y in base["phases"]]
    check(coeff == [1, -1, F(-1, 5)], coeff)
    projected = []
    for lists in ([[0], [1]], [[0, 2], [1, 2]]):
        constants = scores([[F(1, 2)] * 2] * 3, lists)
        slopes = scores([[c, -c] for c in coeff], lists)
        projected.append((sum(constants)/3, sum(slopes)/3))
    check(projected == [(F(1, 3), F(2, 3)), (F(2, 3), F(2, 3))], projected)
    check(run(states[1], [0, 2]) == states[1], "long miss on power 4")

    # With the SAME y on both budgets, only one of the two readouts
    # is ambiguous. Keep constants and coefficients of 1/sqrt(5) apart.
    early = [(sum(scores(base["table"](1, 1), [[0], [1], [2]]))/3, 0),
             (sum(long)/3, 0)]
    for offset in (0, 1):
        one = projected[0] if offset == 1 else early[0]
        two = projected[1] if offset == 0 else early[1]
        common = tuple((a+b)/2 for a, b in zip(one, two, strict=True))
        check(common == (F(2, 3), F(1, 3)), (offset, common))

    for due in (5, 6):
        choices = [list(ids)[:due-3]]
        blind = scores([[1]] * 3, choices)
        check(blind == (1, 1, due-5), blind)
    print("OK. Exclude then act", short, long, "mean 23/30")
    print("Fixed projection (constant, coefficient of 1/sqrt(5))", projected)
    print("One blind order succeeds in 2/3 then 3/3 cases")


if __name__ == "__main__":
    test()
