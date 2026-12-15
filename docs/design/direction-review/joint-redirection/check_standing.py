"""Replay all placements of invitations created at actual missed contacts.

No cut is supplied to the update. An invitation is held at the right
participant. The ordinary schedule and any available invitation may go
first. Branches are kept separate even if they meet again.
"""
from collections import Counter

from check_local_choice import start
from check_participants import act, mul
from check_replacement import alternative_orders, apply, packed, speakers, start_of_test


source, making, stock, pairs = start()
initial = dict.fromkeys(source, (False, ()))
origin, _, _, options = start_of_test()
goals = frozenset(mul(*p) for p in pairs)


def safe(log, key):
    def sent(i):
        return log.get(i, (False, ()))[0]

    def heard(i):
        return log[i][1]

    return (stock | {key} <= log.keys() <= stock | {key} | goals
            and all(len(heard(i)) < 2 or not all(heard(i)) for i in stock)
            and all(not sent(l) or not all(heard(r)) for l, r in pairs)
            and all(not sent(z) for z in goals)
            and speakers(log) == {key} and not all(heard(options[key][0][1])))


def variants(swapped):
    for key, seq in alternative_orders(stock, pairs, options):
        a, b = [i for i, p in enumerate(seq) if mul(*p) in goals]
        if swapped:
            seq[a], seq[b] = seq[b], seq[a]
        yield key, seq, a, b


def advance(log, asked, p):
    x, y = p
    hit, end = act(frozenset(log), p)
    old = asked.copy()
    if hit:
        if old.get(y) == x:
            del old[y]
        old.pop(mul(x, y), None)
    elif y in log:
        old[y] = x
    assert old.keys() <= end
    later, tape = apply(log, [p])
    assert tape == [hit] and later.keys() == end
    return later, old


def runs(log, asked, seq, trace=()):
    ready = sorted((x, y) for y, x in asked.items() if act(frozenset(log), (x,y))[0])
    if not seq and not ready:
        yield log, asked, trace
        return
    if seq:
        out, offers = advance(log, asked, seq[0])
        assert len(offers) <= len(asked) + 1
        yield from runs(out, offers, seq[1:], trace)
    for p in ready:
        out, offers = advance(log, asked, p)
        assert len(offers) < len(asked)
        yield from runs(out, offers, seq, trace + ((len(seq),p),))


def outcomes(seq, key, expected):
    materials, fields = set(), set()
    complete, valid, lone, settled = True, True, True, True
    paths = 0
    for log, owed, trace in runs(origin, {}, seq):
        paths += 1
        materials.add(frozenset(log))
        fields.add(packed(log))
        complete &= log.keys() == expected
        valid &= safe(log, key)
        lone &= speakers(log) == {key}
        settled &= not owed
    assert paths > 0
    return paths, {
        "missing": not complete,
        "different results": len(materials) > 1,
        "different records": len(fields) > 1,
        "open offer": not settled,
        "caller": not lone,
        "invariant": not valid,
    }


def count(swapped):
    totals, first = Counter(), {}
    for n, (k, seq, i, j) in enumerate(variants(swapped)):
        desired = stock | goals | {k}
        for kind, which in (("once", (None,)), ("twice", (i, j)), ("last", (i, j))):
            for pos in which:
                work, target = seq, desired
                if pos is not None:
                    at = pos if kind == "twice" else len(seq)
                    work = seq[:at] + [seq[pos]] + seq[at:]
                    target = desired - {mul(*seq[pos])}
                paths, results = outcomes(work, k, target)
                totals[kind, "cases"] += 1
                totals[kind, "paths"] += paths
                for reason, failed in results.items():
                    if failed:
                        totals[kind, reason] += 1
                        first.setdefault((kind, reason), (n,pos))
    return totals, first


def check():
    assert list(runs(initial, {}, making)) == [(origin, {}, ())]
    for swapped in (False, True):
        totals, first = count(swapped)
        assert totals == Counter({
            ("once", "cases"): 1008, ("once", "paths"): 1488,
            ("twice", "cases"): 2016, ("twice", "paths"): 3096,
            ("twice", "missing"): 560, ("twice", "caller"): 224, ("twice", "invariant"): 224,
            ("last", "cases"): 2016, ("last", "paths"): 4496,
            ("last", "missing"): 560, ("last", "different results"): 560,
            ("last", "different records"): 560,
        })
        print(swapped, dict(totals))
        print(first)


if __name__ == "__main__":
    check()
