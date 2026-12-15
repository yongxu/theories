"""A separate reversible implementation. See ARRANGEMENTS-RETURN.zh.md.
0 is absent, 1, 2, 3 are present. All access is by the current stock.
"""
from collections import Counter
from check_probe import family, start, sample, mul, ID, PERMS, play

if not __debug__:
    raise RuntimeError("run without -O")


def move(code, special, long):
    if not special:
        return code ^ 1
    return code ^ 2 ^ int(long and code >= 2)


def attempt(board, pair, long):
    x, y = pair
    z = mul(x, y)
    if x not in board or y not in board or z == mul(y, x):
        return False, board
    special = mul(x, x) == ID and mul(z, z) == ID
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


def run(src, seq, long):
    board = {x: 1 for x in src}
    film = []
    for p in seq:
        hit, board = attempt(board, p, long)
        film.append((hit, board))
    return film


def compare():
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
            f, g = [run(source, past, long) for long in (False, True)]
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
                row.append("".join("1" if z in run(source,making+seq,long)[-1][1] else "0"
                                   for seq in tests))
            results[tuple(row)] += 1
        print("pairs", len(cases), "answers", dict(results))
        assert len(seqs) == 1008 and len(cases) == 320
    assert len(scripts) == 2016
    src, head, tail, last, sites = sample()
    b,d,g,u = (sites[i] for i in (1,3,6,9))
    assert (b,g)==last and mul(b,g)==mul(d,b)==u
    for long in (False, True):
        here = run(src, head + tail, long)[-1][1]
        seen = [here, attempt(here,(d,b),long)[1],attempt(here,(b,g),long)[1]]
        seen.append(attempt(seen[2],(d,b),long)[1])
        print("initial at cut",len(here),"u states",[board.get(u,0) for board in seen])
        assert [board.get(u,0) for board in seen] == list(range(4))
        assert all({k:v for k,v in board.items() if k != u} == here for board in seen)
        reads = [int(u in attempt(board,(b,g),long)[1]) for board in seen]
        print("long", long, "u after (b,g) from 00 01 10 11", reads)
        assert len(set(reads[1:])) > 1
    assert len(PERMS) == 24


if __name__ == "__main__":
    compare()
