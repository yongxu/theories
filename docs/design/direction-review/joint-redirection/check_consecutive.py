"""Enumerate actual schedules and policies before comparing the messages.

A class contains the materials a recipient cannot yet tell apart.
All old contacts and both optional operations are ordinary permutations.
No assumed probe, predetermined decoder or finite group criterion is used
by the two-step search.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from check_participants import act, execute, moves, mul, swap


def material():
    a = swap(2, 3)
    b = swap(1, 3)
    h = (3, 2, 0, 1)
    q = mul(h, b)
    d = mul(h, q)
    c = mul(q, d)
    g = mul(c, q)
    f = mul(q, g)
    w = mul(g, b)
    s = execute(frozenset([b, h]), [(h, b), (h, q), (q, d), (c, q), (q, g),
                                    (g, b), (w, h), (w, d), (g, b), (f, d)])
    assert len(s) == 8
    k = mul(g, f)
    rounds = ((g, f), (k, f), (g, k), (k, f), (g, k), (g, f))
    pairs = ((b, g), (a, h))
    return s, rounds, pairs


def earlier(s, rounds, pairs):
    deliveries = {}
    counts = Counter()
    for slots in combinations(range(8), 2):
        others = iter(rounds)
        probes = iter(pairs)
        t = s
        answers = []
        for j in range(8):
            hit, t = act(t, next(probes) if j in slots else next(others))
            if j in slots:
                answers.append(hit)
            else:
                assert hit
        bits = tuple(answers)
        counts[bits] += 1
        assert bits == (slots[0] not in (2, 3), slots[1] - 1 not in (3, 4))
        assert t == s | {mul(*p) for hit, p in zip(bits, pairs) if hit}
        deliveries[bits] = t
    assert len(deliveries) == 4 and sum(counts.values()) == 28
    print("Histories in 28 orders:", sorted(counts.items()))
    return deliveries


@lru_cache(maxsize=None)
def commands(batch):
    # A call using anything not present anywhere always misses (None).
    return tuple(moves(frozenset().union(*batch)))


@lru_cache(maxsize=None)
def endings(batch, target, protect, need):
    # Tuples retain the correspondence with each possible history.
    if not all(protect <= t for t in batch):
        return frozenset()
    results = set()
    for first in commands(batch):
        parts = {}
        for j, t in enumerate(batch):
            hit, u = act(t, first)
            if not protect <= u:
                break
            parts.setdefault(hit, []).append((j, u))
        else:
            choices = []
            for group in parts.values():
                states = tuple(t for _, t in group)
                feasible = set()
                for second in commands(states):
                    end = tuple((j, act(u, second)[1]) for j, u in group)
                    if all(target in t and protect <= t and need <= t for _, t in end):
                        feasible.add(end)
                if not feasible:
                    break
                choices.append(feasible)
            else:
                for how in product(*choices):
                    results.add(tuple(t for _, t in sorted(sum(how, ()))))
    return frozenset(results)


def partitions(items):
    if not items:
        yield ()
        return
    x, *tail = items
    for p in partitions(tail):
        yield ((x,),) + p
        for j, group in enumerate(p):
            yield p[:j] + ((x,) + group,) + p[j + 1:]


def refines(groups, read):
    return all(len({read(*h) for h in g}) == 1 for g in groups)


def opportunities(s, z):
    return frozenset(x for x in s if mul(x, z) != mul(z, x))


def inspect(s, pairs, deliveries):
    u, v = [mul(*p) for p in pairs]
    orderings = ((u, v), (v, u))
    empty = frozenset()
    masks = list(partitions(tuple(sorted(deliveries))))
    assert len(masks) == 15
    tally = Counter()
    for groups in masks:
        ok = dict(one=True, immediate=True, exact=True, always=True, stale=True)
        for group in groups:
            batch = tuple(deliveries[x] for x in group)
            for z, w in orderings:
                protected = opportunities(s, z)
                future = opportunities(s, w)
                assert not protected & future and protected | future == s
                ok['one'] &= bool(endings(batch, z, protected, empty))
                firsts = endings(batch, z, protected, future)
                ok['immediate'] &= bool(firsts)
                ok['exact'] &= tuple(t | {z} for t in batch) in firsts
                ok['always'] &= bool(endings(batch, z, s, empty))
                ok['stale'] &= any(endings(mid, w, future, empty) for mid in firsts)
        assert ok['one'] == refines(groups, lambda x, y: abs(y - x))
        assert ok['immediate'] == ok['exact'] == refines(groups, lambda x, y: y - x)
        assert ok['always'] == ok['stale'] == (len(groups) == 4)
        for task, feasible in ok.items():
            if feasible:
                tally[task] += 1
    print("Successful partitions of 15:", dict(tally))
    assert tally == dict(one=4, immediate=2, exact=2, always=1, stale=1)
    for z, w in orderings:
        other = opportunities(s, w)
        batch = (s | {w}, s | {z})
        ends = endings(batch, z, opportunities(s, z), empty)
        # With the mixed histories combined, test every possible endpoint.
        assert {s - mid[0] for mid in ends} == {frozenset([r]) for r in other}
        assert all(mid[0] == (s | {z, w}) - (s - mid[0]) for mid in ends)
        for r in other:
            x, = [x for x in other if mul(x, w) == r]
            for t in deliveries.values():
                hit, now = act(t, (x, w))
                if (z in t) == (w in t):
                    parity = False
                else:
                    parity = True
                if hit == parity:
                    maker = next(p for p in pairs if mul(*p) == z)
                    yes, now = act(now, maker)
                    assert yes
                assert s - {r} <= now and z in now
                # No original message or fresh reply is sent.
                recovered, again = act(now, (x, w))
                assert again == t | {z}
                if not recovered:
                    again = act(again, next(p for p in pairs if mul(*p) == w))[1]
                assert again == s | {z, w}
    print("All eight choices of a single gap repaired on the next call.")


if __name__ == "__main__":
    stock, earlier_calls, tests = material()
    inspect(stock, tests, earlier(stock, earlier_calls, tests))
