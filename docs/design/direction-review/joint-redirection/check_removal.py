"""Check the last real cut, then search over contacts without fixing a probe.

For each extra product all four prior histories are possible. Commands
name their two operands. An all-miss command can also stand for stopping.
"""
from collections import Counter
from itertools import combinations

from check_consecutive import material
from check_participants import act, moves, mul


def starts(batch, z, protect):
    """First commands which allow *some* second call on each answer."""
    feasible = set()
    for p in moves(frozenset().union(*batch)):
        split = {}
        for t in batch:
            hit, u = act(t, p)
            if not protect <= u:
                break
            split.setdefault(hit, []).append(u)
        else:
            for states in split.values():
                if not any(all(protect | {z} <= act(u, q)[1] for u in states)
                           for q in moves(frozenset().union(*states))):
                    break
            else:
                feasible.add(p)
    return feasible


def use(t, tool, pair):
    z = mul(*pair)
    hit, u = act(t, (tool, z))
    assert t <= u and hit == (z in t)
    success, v = act(u, (tool, z) if hit else pair)
    assert success and t | {z} == v
    return v


def check():
    s, rounds, pairs = material()
    tool = mul(*rounds[0])
    counts = Counter()
    deliveries = {}
    for slots in combinations(range(7), 2):
        t = s
        others, asks = iter(rounds), iter(pairs)
        heard = []
        for j in range(7):
            if j in slots:
                hit, t = act(t, next(asks))
                heard.append(int(hit))
            else:
                hit, t = act(t, next(others))
                assert hit
        hit, u = act(t, next(others))
        assert hit and tool not in u and t == u | {tool}
        assert u == s | {mul(*p) for p, made in zip(pairs, heard) if made}
        counts[tuple(heard)] += 1
        deliveries[tuple(heard)] = u
        for i in (0, 1):
            mid = use(t, tool, pairs[i])
            end = use(mid, tool, pairs[1-i])
            assert end == s | {tool} | {mul(*p) for p in pairs}
            assert act(u, rounds[0]) == (True, t)
            assert act(mid, rounds[0]) == (True, u | {mul(*pairs[i])})
    assert [counts[h] for h in sorted(counts)] == [4, 3, 5, 9]
    print("Final cut, counts in 00, 01, 10, 11 order:", [counts[h] for h in sorted(counts)])
    stock = tuple(deliveries.values())
    targets = {mul(*p) for p in pairs} | {mul(rounds[0][0], pairs[0][0])}
    products = Counter(mul(*p) for p in moves(s) if p)
    assert len(targets) == 3 and sum(products.values()) == 48
    selected = products.keys() - targets
    assert len(selected) == 8 and {products[k] for k in selected} == {4}
    assert sorted(products[z] for z in targets) == [4, 4, 8]
    for z in targets:
        assert not starts((s, s | {z}), z, s)
        pair = next(p for p in moves(s) if p and mul(*p) == z)
        firsts = {}
        for k in selected:
            assert k not in s
            batch = tuple(t | {k} | choice for t in stock for choice in (set(), {z}))
            firsts[k] = starts(batch, z, s)
            assert firsts[k] == {(k, z), (z, k)}
            for t in batch:
                use(t, k, pair)
        for x, y in combinations(selected, 2):
            assert not (firsts[x] & firsts[y])
    print("All 48 live contacts, 32 giving 8 distinct usable partners. Checked all 3 targets.")


if __name__ == "__main__":
    check()
