"""A separate reversible implementation. See ARRANGEMENTS-RETURN.zh.md.
0 is absent, 1, 2, 3 are present. All access is by the current stock.
"""
from collections import Counter
from check_probe import family, start, sample, mul, ID, PERMS, play
from check_arrangements import names, short
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("run without -O")


def move(code, special, long):
    if not special:
        return code ^ 1
    return code ^ 2 ^ int(long and code >= 2)


def bilateral(x, y):
    z = mul(x,y)
    return mul(x,x) == ID and mul(z,z) == ID


def swap(x, _):
    return sum(i != v for i,v in enumerate(x)) == 2


def attempt(board, pair, long, mode):
    x, y = pair
    z = mul(x, y)
    if x not in board or y not in board or z == mul(y, x):
        return False, board
    special = mode(x,y)
    code = board.get(z, 0)
    digit = move(code, special, long)
    assert code != digit
    result = dict(board)
    if digit == 0:
        del result[z]
    else:
        result[z] = digit
    assert x in result and y in result
    assert code != 0 or set(result) == set(board) | {z}
    return True, result


def run(src, seq, long, mode):
    board = {x: 1 for x in src}
    film = []
    for p in seq:
        hit, board = attempt(board, p, long, mode)
        film.append((hit, board))
    return film


def compare(mode):
    print("selector",mode.__name__)
    for long in (False, True):
        for special in (False, True):
            images = [move(i, special, long) for i in range(4)]
            assert sorted(images) == list(range(4))
            assert all(i != j for i,j in enumerate(images))
            print("long", long, "special", special, "images", images)
    source, making, _, _ = start()
    making = tuple(making)
    scripts = set()
    for exchange in (False, True):
        seqs, cases = family(exchange)
        counts = Counter()
        for seq in seqs:
            past = making + seq
            scripts.add(past)
            f, g = [run(source, past, long, mode) for long in (False, True)]
            baseline = play(source, past)[0]
            counts["identical micro"] += f == g
            for name, data in (("short",f),("long",g)):
                counts["original reading " + name] += [
                    (hit, frozenset(t)) for hit,t in data] == baseline
        print("exchange", exchange, "scripts", len(seqs), "records", dict(counts))
        results = Counter()
        for head, moved, ask, last in cases:
            z = mul(*last)
            tests = (head + (last,), head + ask + (last,), moved, moved + ask)
            row = []
            for long in (False, True):
                row.append("".join("1" if z in run(source,making+seq,long,mode)[-1][1] else "0"
                                   for seq in tests))
            results[tuple(row)] += 1
        print("pairs", len(cases), "answers", dict(results))
        assert len(seqs) == 1008 and len(cases) == 320
        assert counts["identical micro"] == 1008
        target = 252 if mode is bilateral else 1008
        assert counts["original reading short"] == counts["original reading long"] == target
        assert results == ({("1001","1101"):160, ("1010","1111"):160} if mode is bilateral
                           else {("1001","1101"):320})
    assert len(scripts) == 2016
    src, head, tail, last, sites = sample()
    b,d,g,u = (sites[i] for i in (1,3,6,9))
    assert (b,g)==last and mul(b,g)==mul(d,b)==u
    for long in (False, True):
        here = run(src, head + tail, long, mode)[-1][1]
        seen = [here, attempt(here,(d,b),long,mode)[1],attempt(here,(b,g),long,mode)[1]]
        seen.append(attempt(seen[2],(d,b),long,mode)[1])
        print("initial at cut",len(here),"u states",[board.get(u,0) for board in seen])
        assert [board.get(u,0) for board in seen] == list(range(4))
        assert all({k:v for k,v in board.items() if k != u} == here for board in seen)
        reads = [int(u in attempt(board,(b,g),long,mode)[1]) for board in seen]
        print("long", long, "u after (b,g) from 00 01 10 11", reads)
        assert len(set(reads[1:])) > 1
    assert len(PERMS) == 24


@lru_cache(None)
def classes(p):
    ordered, unordered, prod = names(*p)
    # Lexicographic minimization of a pair minimizes its first entry first.
    return (ordered[0], prod, unordered, ordered)


def constraints():
    # Both laws must erase a repeated product to replay the old film.
    # An initial item has the same code as an ordinary birth. Any
    # intervening attempt on a different product leaves its code intact.
    for born, consumed in product((False,True), repeat=2):
        effects = [move(move(0,born,l),consumed,l) for l in (False,True)]
        assert (effects == [0,0]) == (not born and not consumed)
    source, making, _, _ = start()
    attempted, forced, queries = set(),set(),set()
    failure = Counter()
    observed = {}
    pairs = []
    for exchange in (False, True):
        seqs, cases = family(exchange)
        previous = failure.copy()
        for seq in seqs:
            calls = tuple(making) + seq
            provenance = dict.fromkeys(source, None)
            first_miss = False
            observed[calls] = play(source,calls)[0]
            for p, (hit, t) in zip(calls, observed[calls], strict=True):
                if not hit:
                    continue
                attempted.add(p)
                z = mul(*p)
                if z in provenance:
                    prior = provenance.pop(z)
                    forced.add(p)
                    if prior is not None:
                        forced.add(prior)
                    if not first_miss and (bilateral(*p) or (prior and bilateral(*prior))):
                        first_miss = True
                        failure[(short(names(*prior)[0]) if prior else "initial",
                                 short(names(*p)[0]))] += 1
                else:
                    provenance[z] = p
                assert t == provenance.keys()
        each = failure-previous
        assert sorted(each.values()) == [378,378]
        print("exchange", exchange, "first failed overlap",dict(each))
        pairs.extend(cases)
        for head, moved, ask, last in cases:
            assert mul(*ask[1]) == mul(*last) and classes(ask[1]) == classes(last)
            queries.update([last,ask[1]])
    print("first failed overlap in initial design",dict(failure))
    assert sum(failure.values()) == 1512
    assert all(not swap(*p) for p in forced)
    assert all(swap(*p) for p in queries)
    print("observed labels only: kind active forced free compatible selectors separating selectors")
    for i,name in enumerate(("left", "product", "unordered","ordered")):
        seen = {classes(p)[i] for p in attempted | queries}
        excluded = {classes(p)[i] for p in forced}
        target = {classes(p)[i] for p in queries}
        assert len(target) == 1
        free = len(seen-excluded)
        separating = 0 if target & excluded else 2**(free-1)
        print(name, len(seen),len(excluded),free,2**free,separating)
        if i == 3:
            verify_all(source,tuple(making),observed,pairs,sorted(seen-excluded),separating)


def verify_all(source, making, observed, pairs, free, expected):
    # Directly replay every compatible selector on ordered classes.
    # No weight or prior is assigned to these selectors.
    assert len(observed) == 2016 and len(pairs) == 640
    totals = Counter()
    for bits in product((False,True), repeat=len(free)):
        rule = dict(zip(free,bits,strict=True))

        def mode(x,y):
            return rule.get(classes((x,y))[3],False)

        for calls, original in observed.items():
            first = run(source,calls,False,mode)
            second = run(source,calls,True,mode)
            assert first == second
            assert all(h == hit and t.keys() == stock
                       for (h,t),(hit,stock) in zip(first,original,strict=True))
        checks = Counter()
        for head,moved,ask,last in pairs:
            seqs = (head + (last,), head + ask + (last,), moved, moved + ask)
            z = mul(*last)
            row = tuple("".join("1" if z in run(source,making+seq,long,mode)[-1][1] else "0"
                                for seq in seqs) for long in (False,True))
            checks[row] += 1
        assert len(checks) == 1 and sum(checks.values()) == len(pairs)
        totals.update(checks.keys())
    print("ordered selectors, each checked on all 2016 histories and 640 pairs",dict(totals))
    assert totals == {("1001","1101"):expected,("1001","1001"):2**len(free)-expected}


if __name__ == "__main__":
    compare(bilateral)
    compare(swap)
    constraints()
