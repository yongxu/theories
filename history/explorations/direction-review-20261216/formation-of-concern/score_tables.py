"""Independent finite cross-check for OrbitAudit.twoBlocks using multisets.

Three coordinates in a row are the scores of option A, and options B1 and B2.
All multisets of three rows with entries in {0, 1, 2} occur exactly once.
Counts here have no interpretation as frequencies in an external population.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def ranked(row):
    # Dense ranks preserve strict comparisons and ties, independently in each row.
    levels = sorted(set(row))
    return tuple(levels.index(x) for x in row)


def leaders(row):
    return tuple(x == max(row) for x in row)


def deficit(rows, key=tuple):
    observed = Counter(map(key, rows))
    gap = 0
    for order in [(1, 0, 2), (2, 1, 0)]:
        needed = Counter(key(tuple(row[i] for i in order)) for row in rows)
        gap += sum((needed - observed).values())
    return gap


def score(rows):
    gap = deficit(rows)
    maxima = tuple((row[0], max(row[1:])) for row in rows)
    a = sum(x > y for x, y in maxima)
    b = sum(y > x for x, y in maxima)
    return a, b, gap, maxima


def main():
    stats = Counter()
    for rows in combinations_with_replacement(product(range(3), repeat=3), 3):
        a, b, gap, maxima = score(rows)
        ordinal = deficit(rows, ranked)
        # These moves are permutations, so the top set moves with each row.
        top = deficit(rows, leaders)
        assert 2 * a <= b + top <= b + ordinal <= b + gap
        assert score([leaders(row) for row in rows])[:2] == (a, b)
        if top < ordinal:
            stats["top gap below order gap"] += 1
        if ordinal < gap:
            stats["order gap below numerical gap"] += 1
        if ordinal == 0 and gap > 0 and a + b == 3:
            stats["tie-free, zero order gap but numerical mismatch"] += 1
            assert b >= 2 and a <= 1
        scaled = [tuple((i+1)*x + i for x in row) for i, row in enumerate(rows)]
        assert deficit(scaled, ranked) == ordinal
        assert score(scaled)[:2] == (a, b)
        old = any(all(x < y for i, (x, y) in enumerate(maxima) if i != star)
                  for star in range(3))
        assert old == (b >= 2)
        stats["tables"] += 1
        if gap == 0:
            stats["gap zero"] += 1
            if a + b == 3:
                assert b >= 2 and a <= 1 and 2 * a <= b and a < b
                stats["gap zero, no ties"] += 1
            elif b < 2:
                stats["gap zero with ties and B wins fewer than twice"] += 1
        if gap > 0 and b >= 2:
            stats["B wins at least twice despite a gap"] += 1
        if gap > 0 and 2 * a == b + gap:
            stats["positive correction reached with equality"] += 1
    assert stats["tables"] == comb(29, 3)
    assert min(stats.values()) > 0
    clean = score([(1, 0, 0), (0, 1, 0), (0, 0, 1)])
    changed = score([(1, 0, 0), (0, 1, 0), (0, 1, 0)])
    assert clean[3] == changed[3] and clean[:3] == (1, 2, 0)
    assert changed[:3] == (1, 2, 2)
    other1 = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    other2 = [(2, 0, 0), (0, 2, 0), (0, 1, 2)]
    assert score(other1)[3] == score(other2)[3]
    assert score(other1)[2] == 0 and score(other2)[2] == 3
    for table in (other1, other2):
        for i, row in enumerate(table):
            assert row[i] == 2 and row.count(2) == 1
    rescaled = [(4, 0, 0), (0, 2, 0), (0, 0, 2)]
    assert (deficit(rescaled), deficit(rescaled, ranked)) == (4, 0)
    assert deficit(other2, ranked) == 3 and deficit(other2, leaders) == 0
    assert deficit(other1[:1]) == deficit(other1[:1], ranked) == 2
    designs = [
        [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
        [(0, 1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)],
    ]
    for price, design in enumerate(designs):
        assert deficit(design) == price
        for values in product(range(3), repeat=2):
            rows = [tuple(values[i] for i in row) for row in design]
            aw, bw, dg, _ = score(rows)
            assert 2 * aw <= bw and deficit(rows, ranked) <= dg <= price
    print("Unordered tables with multiplicities. Not a sampling model.")
    for key, count in sorted(stats.items()):
        print(key, count)
    print("Same maxima in order, different gaps", clean, changed)
    print("Same maxima and unique winners, different gaps", score(other1), score(other2))
    print("Raw and order gaps", [(deficit(t), deficit(t, ranked))
                                 for t in (other1, rescaled, other2)])
    print("Two layouts, nine scorings each checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled")
    main()
