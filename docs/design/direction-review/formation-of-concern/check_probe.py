"""Second comparison, as recorded in ARRANGEMENTS-PROBE.zh.md.
A reset of the retained product is compared with preserving its memory.
"""
from itertools import product
from collections import Counter
from functools import lru_cache
import sys

if not __debug__:
    raise RuntimeError("omit -O")
from check_arrangements import PERMS, family, mul, play, sample, short, start
from check_replacement import apply, packed

ID = tuple(range(4))
ZERO = (False, 0)


@lru_cache(None)
def step(s, pair, rival):
    x, y = pair
    z = mul(x, y)
    if x not in s or y not in s or z == mul(y, x):
        return False, s
    if rival and mul(x, x) == ID and z in s:
        return True, s
    return True, s ^ {z}


def replay(s, calls, rival=True):
    tape = []
    for call in calls:
        hit, s = step(s, call, rival)
        tape.append((hit, s))
    return tape


def replay_tags(tags, calls, rival, reset):
    tags = tags.copy()
    tape = []
    for x, y in calls:
        hit, t = step(frozenset(tags), (x, y), rival)
        tape.append(hit)
        if hit:
            z = mul(x, y)
            first, level = tags[x]
            sent, n = tags[y]
            tags[x] = (True, level)
            tags[y] = (sent, (n+1 if n < 2 else n) if first else 3)
            if z in t:
                if reset or z not in tags:
                    tags[z] = ZERO
            else:
                del tags[z]
        assert t == tags.keys()
    return tags, tuple(tape)


def prior():
    source, making, _, _ = start()
    making = tuple(making)
    for exchange in (False, True):
        seqs, cases = family(exchange)
        for seq in seqs:
            assert replay(source, making + seq) == play(source, making + seq)[0]
        for head, moved, ask, last in cases:
            z = mul(*last)
            scripts = (head + (last,), head + ask + (last,), moved, moved + ask)
            result = tuple(z in replay(source, making + s)[-1][1] for s in scripts)
            assert result == (True, True, False, True)
        print("exchanged", exchange, len(seqs), "exact replays,", len(cases), "changes to 1101")


def prior_with_size():
    # Exploratory after seeing the stock sizes. Replay every step even
    # though this modification fires only on a subset of the rival events.
    def late(s, calls):
        tape = []
        for p in calls:
            hit, s = step(s, p, len(s) >= 10)
            tape.append((hit,s))
        return tape
    src, make, stock, _ = start()
    make = tuple(make)
    _, _, _, actual, _ = sample()
    probe = make + (actual,actual)
    assert late(src,probe) == replay(src,probe,False)
    assert len(stock) == 8 and len(late(src,probe)[-2][1]) == 9
    for exchange in (False,True):
        seqs,cases = family(exchange)
        assert all(late(src,make+l) == replay(src,make+l,False) for l in seqs)
        sizes = Counter()
        for head, moved, ask, last in cases:
            z = mul(*last)
            test = (head + (last,), head + ask + (last,), moved, moved + ask)
            tapes = [late(src,make+l) for l in test]
            assert tuple(z in t[-1][1] for t in tapes) == (True,True,False,True)
            sizes[len(tapes[1][-2][1])] += 1
        assert sizes == {10:80,11:240}
        print("late, exchanged", exchange, len(seqs), "exact replays plus early test,",
              "changes at each size",sorted(sizes.items()))


def commands(s, t):
    # A command failing on both sides changes neither. It can be deleted
    # from any shortest distinguishing script. No pair with even one hit is lost.
    return [(x, y) for x, y in product(sorted(s | t), repeat=2)
            if ((x in s and y in s) or (x in t and y in t)) and mul(x,y) != mul(y,x)]


def tests(initial, bound):
    """Search just for shortest tests at the cut. A common command changes
    only one product coordinate. Every differing coordinate needs its own
    remaining step, even if different laws are used.
    """
    def explore(a, b, different, prefix, left):
        # Each command has only one possible product, the same on both
        # sides. Count all membership errors relative to the required end.
        needed = (a ^ initial) | (b ^ initial)
        if len(needed) > left:
            return
        if not left:
            if different and a == initial and b == initial:
                yield prefix
            return
        if not different and a == b and left <= 2:
            # Need first to separate, then to use the differing participant.
            # The latter step cannot restore that participant (new product).
            return
        if not different and left == 1:
            # Distinguishing requires using a participant on one side
            # only. A successful contact cannot restore either input.
            return
        for call in commands(a, b):
            if len(needed) == left and mul(*call) not in needed:
                continue
            hit, s = step(a, call, False)
            other, t = step(b, call, True)
            yield from explore(s, t, different or hit != other, prefix + (call,), left-1)
    return explore(initial, initial, False, (), bound)


def check():
    prior()
    prior_with_size()
    src, head, tail, (b, g), sites = sample()
    _, _, _, _, _, _, _, h, _, _, _ = sites
    x = mul(b, h)
    tiny = [(b, h), (b, h), (b, x)]
    base = replay(src, tiny, False)
    rival = replay(src, tiny)
    assert [a for a, _ in base] == [True, True, False]
    assert [a for a, _ in rival] == [True, True, True]
    print("source", short(tiny), "old / rival", "110 / 111")
    log = None
    for seq in (head + tail, head + [(b,g)] + tail):
        initial = {p: ZERO for p in src}
        raw, _ = apply(dict.fromkeys(src,(False,())), seq)
        tags = {p:(bit,n) for p,bit,n in packed(raw)}
        assert all(replay_tags(initial, seq, r, reset)[0] == tags
                   for r, reset in product((False, True), repeat=2))
        if log is not None:
            assert log == tags
        log = tags
    s = frozenset(log)
    print("sites a b c d e f g h k u v", short(sites))
    print("tags", [(short(x),log[x]) for x in sorted(log)])
    for length in (3,4):
        first = {}
        counts = [0,0,0,0]
        for trial in tests(s, length):
            x, hx = replay_tags(log, trial, False, True)
            y, hy = replay_tags(log, trial, True, True)
            z, hz = replay_tags(log, trial, True, False)
            assert x.keys() == y.keys() == z.keys() == s and hx != hy and hy == hz
            counts[0] += 1
            flags = (True, x == log == y, x == log == z, x == y == z == log)
            for j, ok in enumerate(flags):
                if ok:
                    if j:
                        counts[j] += 1
                    first.setdefault(j,(short(trial), hx, hy))
        print("length", length, "material, reset, preserve, both", counts)
        for k, v in first.items():
            print(k, *v)
        if counts[-1]:
            break
    # Searching for shortest tests only, no claim for larger bounds.


if __name__ == "__main__":
    check()
