"""Reproduce ARRANGEMENTS-TEST.zh.md. Use only the Python stdlib and the
original schedule generators. Absence/presence, not individual memories,
is the outcome. Use --trace to print a first witness per observed class.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("omit -O: assertions check every comparison")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "joint-redirection"))
from check_local_choice import start
from check_participants import act, mul
from check_replacement import alternative_orders, apply, handle, speakers, start_of_test
from check_unfinished import sample

PERMS = tuple(permutations(range(4)))
KINDS = ("constant", "product", "unordered", "ordered", "ordered+count")


def rename(p, x):
    # p x p^{-1}
    return tuple(p[x[p.index(i)]] for i in range(4))


@lru_cache(None)
def names(x, y):
    pairs = {(rename(p, x), rename(p, y)) for p in PERMS}
    first = min(pairs)
    unordered = min(first, min((b, a) for a, b in pairs))
    product = min(mul(a, b) for a, b in pairs)
    return first, unordered, product


@lru_cache(None)
def features(s, pair):
    x, y = pair
    z = mul(x, y)
    assert x in s and y in s and z in s and z != mul(y, x)
    ordered, unordered, product = names(x, y)
    count = sum(mul(a, b) == z and mul(b, a) != z for a in s for b in s)
    assert count >= 1
    return 0, product, unordered, ordered, (ordered, count)


def play(s, calls, keep=None):
    """A rule keeps one whole class on overlap, erases the others.
    Return all intermediate stocks and hits, including failed attempts.
    """
    observations = []
    seen = {}
    for t, (x, y) in enumerate(calls, 1):
        z = mul(x, y)
        hit = x in s and y in s and mul(y, x) != z
        if hit and z in s:
            f = features(s, (x, y))
            seen.setdefault(f, (t, x, y))
            nxt = s if keep is not None and f[keep[0]] == keep[1] else s - {z}
        else:
            nxt = s | {z} if hit else s
        if keep is None:
            assert act(s, (x, y)) == (hit, nxt)
        s = nxt
        observations.append((hit, s))
    return observations, seen


def family(swap):
    """Same original and exchanged families as check_pending.compare.
    Do not use any rival law to choose the examples.
    """
    old, stock, pairs, options = start_of_test()
    goals = {mul(*p): p for p in pairs}
    schedules = set()
    for key, calls in alternative_orders(stock, pairs, options):
        i, j = [n for n, p in enumerate(calls) if mul(*p) in goals]
        if swap:
            calls[i], calls[j] = calls[j], calls[i]
        schedules.add((key, tuple(calls)))
    cases = []
    eligible, matched = set(), set()
    for key, seq in sorted(schedules):
        head, last = seq[:-1], seq[-1]
        log, _ = apply(old, head)
        z = mul(*last)
        if z not in goals or not act(frozenset(log), last)[0] or z in log or len(speakers(log)) != 1:
            continue
        who, = speakers(log)
        ask = ((who, z), goals[z])
        trial, tape = apply(log, ask)
        if (tape != [False, True] or trial.keys() != log.keys() | {z}
                or speakers(trial) != {who}):
            continue
        assert handle(log, goals[z]) == trial
        resumed, tape = apply(trial, [last])
        if not tape[0] or z in resumed:
            continue
        eligible.add((key, seq))
        for i in range(len(head)):
            moved = head[:i] + (last,) + head[i:]
            if (key, moved) in schedules:
                other, tape = apply(old, moved)
                if not tape[i]:
                    assert log == other
                    matched.add((key, seq))
                    cases.append((head, moved, ask, last))
    assert (len(schedules), len(eligible), len(matched), len(cases)) == (1008, 288, 208, 320)
    return [seq for _, seq in sorted(schedules)], cases


def short(obj):
    if isinstance(obj, int):
        return str(obj)
    if len(obj) == 4 and isinstance(obj[0], int):
        return "".join(map(str, obj))
    return "(" + ",".join(map(short, obj)) + ")"


def run(trace=False):
    source, making, stock, pairs = start()
    making = tuple(making)
    src, head, tail, last, sites = sample()
    k, u = sites[8:10]
    assert source == src and u == mul(*last)
    question = ((k, u), last)
    a = tuple(head + tail)[len(making):]
    b = tuple(head + [last] + tail)[len(making):]
    original = (a, b, question, last)
    assert play(source, making)[0][-1][1] == stock
    f0, q0 = family(False)
    f1, q1 = family(True)
    assert original in q0 + q1
    groups = [[a, b], [a + (last,), b], f0, f1, f0 + f1]
    questions = [[original], [original], q0, q1, q0 + q1]
    titles = ["before", "untouched", "original", "exchanged", "pooled", "with-interventions"]
    played = {}

    def observation(calls):
        if calls not in played:
            played[calls] = play(source, making + calls)
        return played[calls]

    def probes(case):
        l, r, ask, remaining = case
        z = mul(*remaining)
        # The missed probe changes no material. The second attempt is
        # a birth. The sole new overlap is the pending call after it.
        base = observation(l)[0][-1][1]
        assert base == observation(r)[0][-1][1] and z not in base
        for seq in (l, r):
            assert observation(seq + ask)[0][-2:] == [(False, base), (True, base | {z})]
        assert observation(l + (remaining,))[0][-1] == (True, base | {z})
        assert observation(l + ask + (remaining,))[0][-1] == (True, base)
        return (l + (remaining,), l + ask + (remaining,), r, r + ask), features(base | {z}, remaining)

    all_probes = {q: probes(q) for q in q0 + q1}
    # Include the actual test records only as an in-sample positive control.
    groups.append(groups[-1] + [s for seqs, _ in all_probes.values() for s in seqs])
    questions.append(q0 + q1)
    print("Entries: historical classes / union with query classes; covered / queried; unresolved pairs / pairs")
    print("A counterfactual changes (A wait, A ask, B wait, B ask) from 1001 to 1101.")
    # Exploratory test from the earlier stock, before either family starts.
    # This is another prediction of the old generator, not new empirical data.
    extra = ((sites[1], sites[6]),) * 2
    assert len(stock) == 8 and u not in stock
    assert observation(extra)[0][-1] == (True, stock)
    titles.insert(-1, "earlier-single-probe")
    groups.insert(-1, groups[-2] + [extra])
    questions.insert(-1, q0+q1)
    for title, histories, cases in zip(titles, groups, questions, strict=True):
        histories = sorted(set(histories))
        print(title, "unique supplied scripts", len(histories))
        seen = {}
        for n, seq in enumerate(histories):
            for f, (t, x, y) in observation(seq)[1].items():
                seen.setdefault(f, (n, t, x, y))
        for j, name in enumerate(KINDS):
            fixed = {f[j] for f in seen}
            tested = Counter(all_probes[q][1][j] for q in cases)
            missing = tested.keys() - fixed
            print(" ", name, f"{len(fixed)}/{len(fixed | tested.keys())}",
                  f"{len(fixed & tested.keys())}/{len(tested)}",
                  f"{sum(tested[v] for v in missing)}/{len(cases)}",
                  "free tested classes", *(short(v) for v in sorted(missing)))
            if trace:
                for v in sorted(fixed):
                    n, t, x, y = next(h for f, h in seen.items() if f[j] == v)
                    print("   fixed", short(v), "script", n, "step", t, "pair", short((x,y)),
                          "suffix", short(histories[n]))
            for free in sorted(missing):
                rival = (j, free)
                # One fixed table for ALL histories, not a different choice per trajectory.
                for seq in histories:
                    assert observation(seq)[0] == play(source, making + seq, rival)[0]
                for q in cases:
                    seqs, f = all_probes[q]
                    z = mul(*q[-1])
                    result = tuple(z in play(source, making + seq, rival)[0][-1][1] for seq in seqs)
                    assert result == (True, f[j] == free, False, True)


if __name__ == "__main__":
    run("--trace" in sys.argv)
