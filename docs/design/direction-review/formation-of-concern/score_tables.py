"""Independent finite cross-check for OrbitAudit.twoBlocks using multisets.

Three coordinates in a row are the scores of option A, and options B1 and B2.
All multisets of three rows with entries in {0, 1, 2} occur exactly once.
Counts here have no interpretation as frequencies in an external population.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def score(rows):
    observed = Counter(rows)
    gap = 0
    for order in [(1, 0, 2), (2, 1, 0)]:
        needed = Counter(tuple(row[i] for i in order) for row in rows)
        gap += sum((needed - observed).values())
    maxima = tuple((row[0], max(row[1:])) for row in rows)
    a = sum(x > y for x, y in maxima)
    b = sum(y > x for x, y in maxima)
    return a, b, gap, maxima


def main():
    stats = Counter()
    for rows in combinations_with_replacement(product(range(3), repeat=3), 3):
        a, b, gap, maxima = score(rows)
        assert 2 * a <= b + gap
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
    print("Unordered tables with multiplicities. Not a sampling model.")
    for key, count in sorted(stats.items()):
        print(key, count)
    print("Same maxima in order, different gaps", clean, changed)
    print("Same maxima and unique winners, different gaps", score(other1), score(other2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled")
    main()
