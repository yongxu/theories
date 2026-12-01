"""Compare raw learner histories with the claimed generation law and replay WD6's frozen grid."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path


def check(a, b, n, g):
    steps = Counter()
    for draws in product((False, True), repeat=n * g):
        falling = tuple(not any(draws[i:i + n]) for i in range(0, len(draws), n))
        steps[falling] += prod(a if gain else b for gain in draws)
    d = b**n
    u = (a + b)**n - d
    assert steps == {w: prod(d if fall else u for fall in w) for w in product((True, False), repeat=g)}
    rising_count = net_change = 0
    above = below = 0
    for w, weight in steps.items():
        rises = w.count(False)
        change = rises - w.count(True)
        above += weight * (change >= 0)
        below += weight * (change <= 0)
        rising_count += weight * rises
        net_change += weight * change
        assert (change >= 0) == (rises >= (g + 1) // 2)
        assert (change <= 0) == (w.count(True) >= (g + 1) // 2)
    total = (u + d)**g
    assert sum(steps.values()) == total
    assert rising_count == g * u * (u + d)**max(0, g - 1)
    assert (u + d) * net_change == g * (u - d) * total
    if g % 2:
        assert above + below == total
        if u == d:
            assert 2 * above == total
    return rising_count, above, below, total


if __name__ == "__main__":
    original = Path(__file__).resolve().parent.parent / "WD6-passing-on" / "check_enum.py"
    run_path(str(original))["main"](False)
    grid = product(range(3), range(3), range(1, 4), range(5))
    cases = 0
    for args in grid:
        check(*args)
        cases += 1
    assert check(1, 2, 1, 3) == (27, 7, 20, 27)
    assert check(1, 2, 2, 3) == (1215, 425, 304, 729)
    assert check(1, 1, 1, 2) == (4, 3, 3, 4)
    for g in range(1, 32, 2):
        common = {(-1,) * g: 2, (1,) * g: 1}
        assert sum(weight for path, weight in common.items() if sum(path) >= 0) == 1
        assert sum(common.values()) == 3
    print(f"{cases} raw generation grids passed; copied luck at (1,2) stays up on 1 of 3.")
