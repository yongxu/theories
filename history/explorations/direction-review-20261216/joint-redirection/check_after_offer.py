"""Trace an invitation from its first failure through a new encounter.

Read the actual next contact proposed by the sole volunteer.  Keep
invitations in force during that response too.  Compare an alternative
fixed law proposed in the concern investigation.
"""
from collections import Counter

from check_participants import act, mul
from check_replacement import speakers
from check_standing import runs, initial
from check_unfinished import sample

source, head, tail, original, sites = sample()
a, b, c, d, e, f, g, h, k, u, v = sites
attempted = head + [original] + tail
together = frozenset(sites) | {mul(b, k)}


def self_inverse(x):
    return mul(x, x) == tuple(range(len(x)))


def other_law(s, p):
    hit, new = act(s, p)
    if hit and self_inverse(p[0]) and mul(*p) in s:
        return hit, s
    return hit, new


def replay(work, trace):
    left = len(work)
    events = []
    for n, p in trace:
        events += work[len(work)-left:len(work)-n]
        events.append(p)
        left = n
    return events + work[len(work)-left:]


def over_stock(s, seq, step):
    events = []
    for pair in seq:
        hit, s = step(s, pair)
        events.append((hit, s))
    return events


def check():
    cases, endings = Counter(), Counter()
    work = attempted + [(b, k)]
    for log, owed, trace in runs(initial, {}, work):
        events = replay(work, trace)
        assert over_stock(source, events, act) == over_stock(source, events, other_law)
        assert not owed and log.keys() == together and len(trace) == 1
        waiting, pair = trace[0]
        assert pair == original
        who, = speakers(log)
        assert who == (k if waiting else g)
        cases[who] += 1
        for z, maker in ((u, (b, g)), (v, (a, h))):
            trial = who, z
            hit, midway = act(together, trial)
            seq = [trial, trial if hit else maker]
            here = over_stock(together, seq, act)
            there = over_stock(together, seq, other_law)
            (end, pending, auto), = runs(log, owed, seq)
            assert not pending and not auto and end.keys() == here[-1][1]
            if who == k:
                assert hit and together < midway and here == there
                assert end.keys() == together
            elif z == u:
                assert hit and midway == together - {b} and here == there
                assert end.keys() == together
            else:
                assert not hit and midway == together
                assert here[-1] == (True, together - {v})
                assert there[-1] == (True, together)
    assert cases == {k: 3, g: 1}
    for log, owed, trace in runs(initial, {}, attempted + [(f, k)]):
        assert b not in log and (u in log) == bool(trace)
        assert owed == ({} if trace else {g: b})
        endings[bool(trace)] += 1
    assert endings == {True: 3, False: 1}
    print("same stock, volunteer K / g:", cases[k], cases[g],
          "| b lost again, retried / stranded:", endings[True], endings[False])


if __name__ == "__main__":
    check()
