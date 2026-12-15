"""All stocks in S3. No use of a proposed strategy or a growth lemma.

Bits of a stock index permutations. Bits of a family index stocks,
so intersections on family masks mean 'can guarantee the same goal'.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations

from check_attempts import check


def main():
    elements = list(permutations(range(3)))
    units = [1 << i for i in range(len(elements))]
    stocks = range(1 << len(elements))

    def mul(x, y):
        return 1 << elements.index(tuple(x[i] for i in y))

    calls = [(i | j, mul(x, y)) for i, x in zip(units, elements)
             for j, y in zip(units, elements) if mul(x, y) != mul(y, x)]
    # Inputs commute in every skipped call, so its answer and effect are fixed.
    nxt = [[s ^ p if x & s == x else s for x, p in calls] for s in stocks]
    supports = [sum(1 << g for g in stocks if g & s == g) for s in stocks]

    def distances(s, forbidden=0):
        dist = {s: 0}
        queue = [s]
        for u in queue:
            for w in nxt[u]:
                if not (w & forbidden) and w not in dist:
                    dist[w] = dist[u]+1
                    queue.append(w)
        return dist

    paths = [distances(s) for s in stocks]
    depth = max(max(d.values()) for d in paths)+1

    def family(dist, n):
        answer = 0
        for u, d in dist.items():
            if d <= n:
                answer |= supports[u]
        return answer

    known = [[family(d, n) for n in range(depth+1)] for d in paths]

    @lru_cache(maxsize=None)
    def both(s, t, n):
        if not n:
            return supports[s & t]
        answer = supports[s & t]
        for a, b in zip(nxt[s], nxt[t]):
            if (a == s) != (b == t):  # replies differ
                answer |= known[a][n-1] & known[b][n-1]
            else:
                answer |= both(a, b, n-1)
        return answer

    earliest, pairs, simultaneous, isolated = Counter(), 0, 0, 0
    for s in stocks:
        visible = {tuple(u != t for u in nxt[t]) for t in paths[s]}
        check(len(visible) == len(paths[s]), ("one-call separation", s))
        for z in units:
            if z & s:
                continue
            avoid = distances(s, z)
            d = next((n for n, f in enumerate(known[s]) if f >> z & 1), None)
            earliest[d] += 1
            t = s | z
            all_so_far = True
            for n, current in enumerate(known[s]):
                prediction = family(avoid, n) | (known[s][n-1] if n else 0)
                check(prediction == both(s, t, n), ("without initial report", s, z, n))
                all_so_far &= current == prediction
                check(all_so_far == (d is None or n < d), ("first", s, z, n))
            if d is not None:
                check(paths[t][s] == 2*d-1, ("clean", s, z, d))
                for a in units:
                    if a & s and paths[s].get(s ^ a) == 1:
                        check(paths[t][s ^ a] == 2*d, ("withdraw", s, z, a))
                if d == 1 and all((u & s) != s for u, v in zip(nxt[t], nxt[s]) if u != t and v == s):
                    # No differentiating probe from s+z can preserve every item of s.
                    isolated += 1
            if d != 1:
                continue
            for w in units:
                if w <= z or s & w or s | w not in nxt[s]:
                    continue
                u = s | w
                steps = list(zip(nxt[t], nxt[u]))
                expected = (t | w, u) in steps and (t, u | z) in steps
                actual = all(both(t, u, n) == f for n, f in enumerate(known[s]))
                check(expected == actual, ("two different extras", s, z, w))
                pairs += 1
                simultaneous += int(actual)
    # Compare an older base with deliveries that now have a larger common part.
    changing = 0
    for s in stocks:
        for t in stocks:
            if s & t != s:
                continue
            independent = distances(s, t ^ s)
            for z in units:
                if t & z:
                    continue
                changing += 1
                safe = True
                for n, goals in enumerate(known[s]):
                    safe &= goals & ~both(t, t | z, n) == 0
                    direct = any(z & u and k <= n for u, k in independent.items())
                    check(safe == (not direct), ("old base", s, t, z, n))
    check(isolated > 0, "example with a prefix restriction")
    print(f"S3: {len(stocks)} stocks, all {len(stocks)} goals through {depth} calls,"
          f" first arrival {dict(earliest)}, mutual {simultaneous}/{pairs},"
          f" blocked probes at first step {isolated}, base comparisons {changing}")


if __name__ == "__main__":
    main()
