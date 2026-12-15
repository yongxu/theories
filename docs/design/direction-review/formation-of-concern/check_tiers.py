"""Independent cross-check for Tiers.universal_iff on common outcome labels.

Menus have one and two positions, populated from three outcome labels. We
count multisets of rows (not population frequencies) and keep duplicates.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product, permutations
from math import comb


@lru_cache(maxsize=None)
def worst(layout):
    # Stop at zero or select one new tier, including ties, on either menu.
    bound = 0
    used = set().union(*map(set, layout))
    for chosen in range(1, 8):
        tier = {x for x in used if (1 << x) & chosen}
        if not tier:
            continue
        delta = 0
        keep = []
        for a, b, c in layout:
            lhs = a in tier
            rhs = b in tier or c in tier
            if lhs != rhs:
                delta += 2 if lhs else -1
            if not lhs and not rhs:
                keep.append((a, b, c))
        assert len(keep) < len(layout)
        bound = max(bound, delta + worst(tuple(keep)))
    return bound


def direct(row, scores):
    a, b, c = map(scores.__getitem__, row)
    return 2 * (a > max(b, c)) - (a < max(b, c))


def main():
    labels = range(3)
    options = list(product(labels, repeat=3))
    scores = list(product(labels, repeat=3))
    values = {row: [direct(row, s) for s in scores] for row in options}
    binary = [i for i, s in enumerate(scores) if max(s) <= 1]
    strict = [scores.index(s) for s in permutations(labels)]
    # For these nonempty menus, any common scores have one of these weak
    # orders. Compressing the distinct levels to 0,1,2 preserves the comparison.
    for n in (3, 4):
        tables = passes = binary_only = strict_only = both_only = 0
        witness = None
        for rows in combinations_with_replacement(options, n):
            excess = [sum(v) for v in zip(*(values[row] for row in rows))]
            assert max(excess) == worst(rows), (rows, max(excess), worst(rows))
            tables += 1
            if max(excess) <= 0:
                passes += 1
                continue
            b = max(excess[i] for i in binary) <= 0
            s = max(excess[i] for i in strict) <= 0
            binary_only += b
            strict_only += s
            both_only += b and s
            if s and witness is None:
                witness = rows, scores[excess.index(max(excess))]
        assert tables == comb(26+n, n) and both_only == 0
        print("rows", n, "multisets", tables, "all pass", passes,
              "binary tests miss", binary_only, "strict rankings miss", strict_only,
              "both miss", both_only)
        if witness is not None:
            print("strict-only misses", witness)
    rows = ((0, 1, 2), (1, 2, 2), (2, 0, 1), (2, 0, 2))
    v = [sum(direct(r, s) for r in rows) for s in scores]
    assert max(v[i] for i in binary) <= 0
    assert v[scores.index((2, 1, 0))] == 2
    print("four-row witness", rows, "binary worst", max(v[i] for i in binary),
          "three-level worst", max(v))
    # The extra pairs give B two wins if c and d differ, none on their tie.
    more = rows + ((2, 2, 3), (3, 3, 2)) * 2
    def cost(values):
        return sum(direct(r, values) for r in more)
    bmax = max(map(cost, product(range(2), repeat=4)))
    smax = max(map(cost, permutations(range(4))))
    assert bmax <= 0 and smax <= 0 and cost((2, 1, 0, 0)) == 2
    counter = [s for s in product(range(4), repeat=4) if cost(s) > 0]
    assert counter and all(s[0] > s[1] > s[2] == s[3] for s in counter)
    print("eight rows", more, "max binary", bmax, "max strict", smax,
          "failed scoring vectors from {0,1,2,3}", counter)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep checks enabled")
    main()
