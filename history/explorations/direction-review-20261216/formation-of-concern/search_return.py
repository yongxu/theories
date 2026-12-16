"""Exploratory search after check_probe.py. Shortest open-loop tests
returning all initial tags. Flags select how rival duplicates are recorded.
"""
import sys
from functools import lru_cache
from check_probe import PERMS, ID, ZERO, mul, sample, replay_tags, short

if not __debug__:
    raise RuntimeError("omit -O")

# Fields on all 24 items: -1 means absent, else level + 4 * sent.
idx = {x:i for i,x in enumerate(PERMS)}
moves = tuple((idx[x], idx[y], idx[mul(x,y)], mul(x,x) == ID)
              for x in PERMS for y in PERMS if mul(x,y) != mul(y,x))
def transition(field, move, variant):
    x,y,z,sticky = move
    if field[x] < 0 or field[y] < 0:
        return field, False
    p = list(field)
    p[x] |= 4
    n = field[y] % 4
    p[y] = (field[y] & 4) + ((n+1 if n < 2 else n) if field[x] >= 4 else 3)
    if field[z] < 0:
        p[z] = 0
    elif not sticky or variant == "old":
        p[z] = -1
    elif variant == "reset":
        p[z] = 0
    return tuple(p), True


def pack(log):
    return tuple(log[p][1] + 4 * int(log[p][0]) if p in log else -1 for p in PERMS)


def search(variants, bound, must_see=None):
    src, head, tail, _, sites = sample()
    log = replay_tags(dict.fromkeys(src,ZERO), head + tail, False, True)[0]
    initial = pack(log)
    start = tuple(initial for _ in variants)

    @lru_cache(60000)
    def needed(field, variant):
        once = twice = 0
        for i, (old, now) in enumerate(zip(initial,field)):
            if old == now:
                continue
            if old < 0 or now < 0:
                once |= 1 << i
            elif (now & 4) > (old & 4) or now%4 > old%4:
                once |= 1 << i
                if variant != "reset":
                    twice |= 1 << i
        return once, twice

    @lru_cache(50000)
    def choices(a,b):
        return [e for e in moves if ((a >> e[0]) & (a >> e[1]) & 1)
                or ((b >> e[0]) & (b >> e[1]) & 1)]

    def present(field):
        return sum(1 << i for i,c in enumerate(field) if c >= 0)

    @lru_cache(80000)
    def dfs(fs, seen, n):
        if not n:
            return () if fs == start and seen else None
        if not seen and n < 2:
            return None
        once = twice = 0
        for f,v in zip(fs,variants):
            a,b = needed(f,v)
            once |= a
            twice |= b
        budget = n - once.bit_count() - twice.bit_count()
        if budget < 0:
            return None
        p,q = present(fs[0]),present(fs[1])
        if not seen and p == q and n < 3:
            return None
        for move in choices(p,q):
            x,y,z,_ = move
            if not budget and not ((once >> z) & 1):
                continue
            ns, hits = zip(*(transition(f,move,v) for f,v in zip(fs,variants)))
            noticed = hits[0] != hits[1] and (must_see is None or
                      (must_see in (x,y) and (p >> must_see) & (q >> must_see) & 1))
            tail = dfs(ns,seen or noticed,n-1)
            if tail is not None:
                return ((PERMS[x],PERMS[y]),) + tail
        return None

    for n in range(3,bound+1):
        trial = dfs(start,False,n)
        print("test", variants, "observer",must_see, n, "visits",dfs.cache_info().misses,
              "answer", short(trial) if trial else None, flush=True)
        if trial:
            seen = set()
            for v in variants:
                result, hits = replay_tags(log,trial,v!="old",v=="reset")
                assert log == result
                seen.add(hits)
                print(v,hits)
            assert len(seen)==2
            return trial


if __name__ == "__main__":
    bound = int(sys.argv[1]) if len(sys.argv)>1 else 5
    variants = ("old","preserve","reset")
    if len(sys.argv)>2:
        variants = ("old",sys.argv[2]) if sys.argv[2]!="both" else variants
    observer = idx[sample()[-1][8]] if len(sys.argv)>3 else None
    search(variants,bound,observer)
