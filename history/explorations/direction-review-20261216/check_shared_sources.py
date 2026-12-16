"""Finite checks for THE-WHOLE-QUESTION. No samples, external data or simulation fits."""

from itertools import combinations, product
from math import comb


def need(ok, *example):
    if not ok:
        raise ValueError(example)


def sources():
    """A mask names every support used by one type. Partners may reuse a name."""
    for m in range(1, 5):
        masks = range(2**m)
        groups = list(product(masks, repeat=2))
        for k in range(m):
            bound = 1 + sum(comb(m, j) for j in range(k + 1))
            clipped = {x: (x if x.bit_count() <= k else -1) for x in masks}
            # Truth table over all loss sets of size at most k, for either type.
            live = {x: all(x & ~cut for cut in masks if cut.bit_count() <= k)
                    for x in masks}
            signatures = {}
            for x, y in groups:
                row = bytes(live[x | a] and live[y | b] for a, b in groups)
                code = clipped[x], clipped[y]
                need(signatures.setdefault(code, row) == row, m, k, x, y)
            need(len(set(signatures.values())) == len(signatures) == bound**2, m, k)
    print("All named-source sets, partners and loss budgets for m=1..4.")


def submasks(mask, limit):
    return [x for x in range(mask + 1) if not (x & ~mask) and x.bit_count() <= limit]


def records():
    """Compare a direct decoding test with the cut condition, for all simple graphs up to 4."""
    tested = 0
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        for select in range(2**len(edges)):
            graph = [p for j, p in enumerate(edges) if select >> j & 1]
            m = len(graph)
            full = (1 << m) - 1
            # Absorb each reliable local choice b_i into the unknown orientation.
            # Edge XORs then describe the actual supply choices; error counts are unchanged.
            words = [(s, sum((((s >> a) ^ (s >> b)) & 1) << j
                              for j, (a, b) in enumerate(graph)))
                     for s in range(1 << n)]
            cut = min(w.bit_count() for s, w in words[1:-1])
            for e, r in product(range(m + 1), repeat=2):
                exact = True
                for lost in submasks(full, r):
                    kept = full ^ lost
                    errors = submasks(kept, e)
                    # Both all-equal assignments give the zero edge word.
                    no = set(errors)
                    if any(((w & kept) ^ noise) in no
                           for s, w in words[1:-1] for noise in errors):
                        exact = False
                        break
                need(exact == (cut >= 2 * e + r + 1), n, graph, e, r)
                tested += 1
    print("All simple graphs with 2..4 vertices and their error/erasure budgets:", tested)


if __name__ == "__main__":
    sources()
    records()
