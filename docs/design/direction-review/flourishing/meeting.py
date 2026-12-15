"""Finite visits, later appointments, and counterexamples. No latent clocks in relay()."""
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict
from typing import NamedTuple


class Result(NamedTuple):
    slot: int | None
    route: tuple                  # (from, site, to, slot-at-to) per elapsed hop
    seen: frozenset               # reached people when time expires


def require(test, *context):
    if not test:
        raise ValueError(context)


def pairs(n):
    return tuple(combinations(range(n), 2))


def visits(f):
    require(len(f) >= 2 and all(type(j) is int and 0 <= j < len(f) and j != i
                                for i, j in enumerate(f)), "invalid outing", f)
    return tuple((i, j) for i, j in enumerate(f))


def file(rows, lost, people, places):
    """Only the site interpretation step sees the actual clocks."""
    return tuple((i, j, people[i] ^ places[j]) for i, row in enumerate(rows)
                 for j in row if j != lost)


def relay(records, a, b, limit=None, direct=False):
    """A local bulletin board at each surviving site. Messages advance one hop per tick."""
    require(limit is None or limit >= 0, "negative deadline")
    boards, held = defaultdict(list), defaultdict(list)
    for i, j, bit in records:
        if not direct or i in (a, b):
            boards[j].append((i, bit))
            held[i].append((j, bit))
    reached = {a: (0, ())}
    wave = [a]
    elapsed = 0
    while wave and b not in reached and (limit is None or elapsed < limit):
        new = []
        for i in wave:
            slot, route = reached[i]
            for j, own in held[i]:
                sent = slot ^ own
                for k, other in boards[j]:
                    if k in reached:
                        continue
                    chosen = sent ^ other
                    reached[k] = chosen, route + ((i, j, k, chosen),)
                    new.append(k)
        wave = new
        elapsed += 1
    return Result(*reached.get(b, (None, ())), frozenset(reached))


def twins(rows, lost, a, b, direct=False):
    """Indistinguishable full transcripts with opposite required slots, or None."""
    p = (0,) * len(rows)
    x = (0,) * (1 + max(map(max, rows)))

    def observed(person, place):
        return tuple(r for r in file(rows, lost, person, place)
                     if not direct or r[0] in (a, b))

    log = observed(p, x)
    run = relay(log, a, b)
    if run.slot is not None:
        return None
    q = tuple(int(i in run.seen) for i in range(len(p)))
    y = tuple(int(any(site == j and q[i] for i, site, _ in log)) for j in range(len(x)))
    require(observed(q, y) == log and q[a] != q[b], "invalid witness")
    return dict(log=log, worlds=[(p, x), (q, y)], slots=[0, 1])


def orbit(f):
    i, seen = 0, set()
    while i not in seen:
        seen.add(i)
        i = f[i]
    return i == 0 and len(seen) == len(f)


def plans(n):
    return product(*(tuple(j for j in range(n) if j != i) for i in range(n)))


@lru_cache(None)
def access(f, direct=False):
    """Lengths under each loss. Connectivity is clock independent. 0 means no route."""
    rows = visits(f)
    n = len(f)
    zero = (0,) * n
    return tuple(tuple(len(relay(file(rows, lost, zero, zero), i, j,
                                 direct=direct).route) for i, j in pairs(n))
                 for lost in range(n))


def robust(f):
    return all(all(row) for row in access(f))


def best_reply(scores, n):
    return tuple(max((j for j in range(n) if j != i),
                     key=lambda j: scores[min(i, j), max(i, j)]) for i in range(n))


def decide(scores, n):
    """A local rule, a fixed rule and two centralized benchmarks with different permissions."""
    def val(i, j):
        return scores[min(i, j), max(i, j)]

    def score(f):
        return sum(val(i, j) for i, j in enumerate(f))

    own = best_reply(scores, n)
    all_plans = list(plans(n))
    # max takes the first tied plan. product yields lexicographic order.
    arranged = max((f for f in all_plans if robust(f)), key=score)
    balanced = max((f for f in all_plans if len(set(f)) == n), key=score)
    fixed = tuple((i + 1) % n for i in range(n))
    return dict(own=own, balanced=balanced, fixed=fixed, arranged=arranged)


def actual(f, lost, a, b, person, site, limit=None, direct=False):
    result = relay(file(visits(f), lost, person, site), a, b, limit, direct)
    if result.slot is None:
        return None
    require(person[a] == (result.slot ^ person[b]), "missed appointment")
    return result


def audit_clocks(n=4):
    """An independent check by grouping all worlds by the raw surviving file."""
    people = tuple(product(range(2), repeat=n))
    worlds = 0
    for f in plans(n):
        rows = visits(f)
        require(robust(f) == orbit(f), "orbit", f)
        for lost in range(n):
            groups = defaultdict(set)
            restricted = [defaultdict(set) for _ in pairs(n)]
            for p, x in product(people, repeat=2):
                log = file(rows, lost, p, x)
                true = tuple(p[a] ^ p[b] for a, b in pairs(n))
                groups[log].add(true)
                worlds += 1
                for k, (a, b) in enumerate(pairs(n)):
                    restricted[k][tuple(r for r in log if r[0] in (a, b))].add(true[k])
            for log, possible in groups.items():
                for k, (a, b) in enumerate(pairs(n)):
                    allowed = {t[k] for t in possible}
                    got = relay(log, a, b)
                    require((got.slot is None and len(allowed) == 2) or allowed == {got.slot},
                            f, lost, a, b, "full")
                    require(len(got.route) == access(f)[lost][k], "time")
                    small = restricted[k][tuple(r for r in log if r[0] in (a, b))]
                    direct = relay(log, a, b, direct=True).slot
                    require((direct is None and len(small) == 2) or small == {direct},
                            f, lost, a, b, "direct")
    return worlds
