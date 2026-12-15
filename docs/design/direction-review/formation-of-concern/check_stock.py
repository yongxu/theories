"""Direct scores vs Lean tests for replenishment and a shared, one-use stock.

Run with --lean FILE to compare every layout in ReplayStock.lean. Default mode
also works independently. The samples are exhaustive within fixed dimensions.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path


def trace(rows, weights, *, b_first=False, reset=False):
    """Direct selection, preserving within-side order on equal values."""
    taken = set()
    events = []
    for lhs, rhs in rows:
        l = [x for x in lhs if x not in taken]
        r = [x for x in rhs if x not in taken]
        lv = max((weights[x] for x in l), default=0)
        rv = max((weights[x] for x in r), default=0)
        x = max(r+l if b_first else l+r, key=weights.__getitem__, default=None)
        events.append((x, (lv > rv) - (rv > lv), bool(l and r)))
        if x is not None and not reset:
            taken.add(x)
    return events


def directions(events):
    return tuple(item[1] for item in events)


@lru_cache(maxsize=None)
def step(row, w, spent, b_first):
    lhs, b1, b2 = row
    a = [] if (1 << lhs) & spent else [lhs]
    b = [x for x in (b1, b2) if not (1 << x) & spent]
    aw = w[lhs] if a else 0
    bw = max(map(w.__getitem__, b), default=0)
    value = max(aw, bw)
    for x in (b+a if b_first else a+b):
        if w[x] == value:
            spent |= 1 << x
            break
    return aw > bw, aw < bw, spent


def run(table, w, b_first):
    a = b = spent = 0
    for row in table:
        ax, bx, spent = step(row, w, spent, b_first)
        a += ax
        b += bx
    return a, b


def stationary(table, w):
    a = b = 0
    for x, y, z in table:
        bw = max(w[y], w[z])
        a += w[x] > bw
        b += w[x] < bw
    return 2*a <= b


def implied_by_membership(table):
    # A has one position here, but it may be shared with B.
    for i, (x, y, z) in enumerate(table):
        if x in (y, z):
            continue
        for j, (u, v, t) in enumerate(table):
            if i != j and (x not in (v, t) or u not in (y, z)):
                return False
    return True


def pairs(rows, weights):
    # Both take from the same pre-round stock. Each row in this test
    # separates the goods into disjoint menus, so no claim can collide.
    taken = set()
    result = []
    for a, b in rows:
        assert set(a).isdisjoint(b)
        x = max((x for x in a if x not in taken), key=weights.__getitem__, default=None)
        y = max((y for y in b if y not in taken), key=weights.__getitem__, default=None)
        u = weights[x] if x is not None else 0
        v = weights[y] if y is not None else 0
        result.append((x, y, (u > v) - (v > u)))
        taken.update({x, y} - {None})
    return result


def six():
    rows = [((i, i+3), ((i+1) % 3, (i+2) % 3, (i+1) % 3 + 3, (i+2) % 3 + 3))
            for i in range(3)]
    counts = Counter()
    paired = Counter()
    double = 0
    for w in permutations(range(1, 7)):
        prizes = tuple(sorted(range(6), key=w.__getitem__, reverse=True)[:3])
        for perm in permutations(range(3)):
            order = [rows[i] for i in perm]
            static = directions(trace(order, w, reset=True))
            assert static.count(1) == 1 and static.count(-1) == 2
            events = trace(order, w)
            assert events == trace(order, w, b_first=True)
            assert tuple(e[0] for e in events) == prizes
            assert directions(events) == tuple(1 if x % 3 == r else -1
                                                for x, r in zip(prizes, perm))
            wins = directions(events).count(1)
            counts[wins] += 1
            duo = pairs(order, w)
            pwins = sum(x[2] == 1 for x in duo)
            paired[pwins] += 1
            double += wins == 3 and pwins == 3
    assert sum(counts.values()) == 720 * 6
    print("Six distinct positive values, 720 rankings x 6 orders. A wins", sorted(counts.items()))
    assert sum(paired.values()) == 4320 and double == 0
    print("A wins when both take", sorted(paired.items()), "A sweeps under both rules", double)
    for w in [(6, 5, 4, 3, 2, 1), (6, 4, 2, 1, 5, 3)]:
        xy = pairs(rows, w)
        yx = pairs(rows[1:]+rows[:1], w)
        print("Both take, labels 0..5, scores", w, "123 then 231", xy, yx)
        if w[1] == 4:
            assert all((x, y, q) == (v, u, 1) and s == -1
                       for (x, y, q), (u, v, s) in zip(xy, yx))
        else:
            assert ([x[2] for x in xy], [x[2] for x in yx]) == ([1, -1, -1], [-1, 1, -1])
    ties = [((0, 0), (1, 0)), ((0, 2), (1, 2))]
    standard, other = (trace(ties, (2, 2, 1), b_first=b) for b in (False, True))
    assert standard == [(0, 0, True), (1, -1, True)]
    assert other == [(1, 0, True), (0, 1, True)]
    print("Same tie, A-first then B-first", standard, other)


def compare(lines=None):
    # Three labels, with 0 distinguished (empty menus matter). Compressing
    # positive values to 1,2,3 preserves every comparison and every choice.
    scores = list(product(range(4), repeat=3))
    positive = [i for i, w in enumerate(scores) if min(w) > 0]
    choices = list(product(range(3), repeat=3))
    counts = Counter()
    orders = defaultdict(set)
    all_rows_exclusive = 0
    for ids in product(range(27), repeat=3):
        table = tuple(choices[i] for i in ids)
        static = all(stationary(table, w) for w in scores)
        assert static == implied_by_membership(table), ids
        results = [run(table, w, False) for w in scores]
        twice = all(2*a <= b for a, b in results)
        once = all(a <= b for a, b in results)
        positive_once = all(results[i][0] <= results[i][1] for i in positive)
        positive_twice = all(2*results[i][0] <= results[i][1] for i in positive)
        assert (not once or positive_once) and (not twice or positive_twice)
        counts["new passes with positive scores, 1-to-1"] += positive_once and not once
        counts["new passes with positive scores, 2-to-1"] += positive_twice and not twice
        swapped_results = [run(table, w, True) for w in scores]
        swapped = all(2*a <= b for a, b in swapped_results)
        swapped_positive = all(2*swapped_results[i][0] <= swapped_results[i][1] for i in positive)
        assert not swapped_positive or positive_twice
        counts["positive 2-to-1 passes lost when B goes first"] += positive_twice and not swapped_positive
        counts["positive 2-to-1 passes gained when B goes first"] += swapped_positive and not positive_twice
        if lines is not None:
            fields = next(lines).rstrip().split(",")
            assert fields[:3] == list(map(str, ids)), (fields, ids)
            assert fields[3:] == [str(x).lower() for x in (static, twice, once)], (ids, fields)
        counts["ordered layouts"] += 1
        counts["reset 2-to-1", static, "one-use 2-to-1", twice] += 1
        counts["one-use 1-to-1"] += once
        assert not swapped or twice
        counts["2-to-1 passes lost when B goes first"] += twice and not swapped
        counts["2-to-1 passes gained when B goes first"] += swapped and not twice
        orders[tuple(sorted(ids))].add(twice)
        if static:
            all_exclusive = all(x not in (y, z) for x, y, z in table)
            assert all_exclusive == any(a == 3 for a, _ in results)
            if all_exclusive:
                all_rows_exclusive += 1
                prizes = tuple(row[0] for row in table)
                assert len(set(prizes)) == 3
                w = tuple(3-prizes.index(x) for x in range(3))
                for indices in permutations(range(3)):
                    d = [((table[i][0],), table[i][1:]) for i in indices]
                    observed = trace(d, w)
                    assert tuple(item[0] for item in observed) == prizes
                    stay = sum(i == j for i, j in enumerate(indices))
                    assert directions(observed).count(1) == stay
                    assert directions(observed).count(-1) == 3-stay
    if lines is not None:
        assert next(lines, None) is None
        print("Matched every Lean row ID and all three Boolean results.")
    assert counts["ordered layouts"] == 27**3 and len(orders) == 3654
    for key, n in counts.items():
        print(key, n)
    print("Row multisets with order-sensitive 2-to-1 guarantee",
          sum(len(v) == 2 for v in orders.values()), "of", len(orders))
    print("Static 2-to-1 plus exclusive A in each row", all_rows_exclusive)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path)
    file = parser.parse_args().lean
    six()
    if file:
        with file.open() as lean:
            compare(lean)
    else:
        compare()
