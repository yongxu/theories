"""Count, over every small body and every pair of situations, whether a first response can be added.

Live bodies are 0..m-1, body m is gone for good, every run starts at body 0, two doings.
A situation is a table giving the next body for each live body and doing. All tables count equally.
The old rule does 0 everywhere. This loses nothing: renaming the doings at each body turns any
rule on the present body into this one and permutes the tables.

A pair (w, v) is eligible when the old rule goes on for ever in w, fails in v, and some rule on the
present body goes on for ever in v. Standard library only, integers only.
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from collections import Counter


def orbit(table, rule, m):
    """Bodies acted at from body 0, and whether the run goes on for ever."""
    seen, body = 0, 0
    while body != m:
        bit = 1 << body
        if seen & bit:
            return seen, True
        seen |= bit
        body = table[2 * body + (rule >> body & 1)]
    return seen, False


def savable(table, m):
    """Bitmask of live bodies from which some doings go on for ever."""
    good = (1 << m) - 1
    while True:
        new = 0
        for b in range(m):
            if good >> b & 1 and any(
                table[2 * b + a] != m and good >> table[2 * b + a] & 1 for a in (0, 1)
            ):
                new |= 1 << b
        if new == good:
            return good
        good = new


def tables(m):
    return itertools.product(range(m + 1), repeat=2 * m)


def common_course(w, v, m):
    """One unending list of doings serves both."""
    good = [[True] * m for _ in range(m)]
    changed = True
    while changed:
        changed = False
        for x in range(m):
            for y in range(m):
                if good[x][y] and not any(
                    w[2 * x + a] != m and v[2 * y + a] != m and good[w[2 * x + a]][v[2 * y + a]]
                    for a in (0, 1)
                ):
                    good[x][y] = False
                    changed = True
        if not good[0][0]:
            return False
    return True


def own_history(w, v, m, gw, gv):
    """A rule on the body's own past states serves both for ever."""
    good = [True] * m
    changed = True
    while changed:
        changed = False
        for x in range(m):
            if not good[x]:
                continue
            ok = False
            for a in (0, 1):
                p, q = w[2 * x + a], v[2 * x + a]
                if p == m or q == m:
                    continue
                if (p == q and good[p]) or (p != q and gw >> p & 1 and gv >> q & 1):
                    ok = True
                    break
            if not ok:
                good[x] = False
                changed = True
    return good[0]


def summary(table, m):
    """Bodies the old rule acts at, and the bitmask of rules that go on for ever."""
    path, _ = orbit(table, 0, m)
    wins = 0
    for rule in range(1 << m):
        if orbit(table, rule, m)[1]:
            wins |= 1 << rule
    return path, wins


def classify(path_w, wins_w, wins_v, m):
    """Which kind of change of the present-body rule, if any, serves both situations."""
    both = [r for r in range(1, 1 << m) if wins_w >> r & 1 and wins_v >> r & 1]
    if not both:
        return "none"
    free = [r for r in both if not r & path_w]
    if any(bin(r).count("1") == 1 for r in free):
        return "free_one"
    if free:
        return "free_many"
    return "touch_one" if any(bin(r).count("1") == 1 for r in both) else "touch_many"


def one_change_alone(wins_v, m):
    """One changed entry rescues v when w is ignored: what a lasting outside mark would allow."""
    return any(wins_v >> (1 << z) & 1 for z in range(m))


def all_eligible(m):
    """Exact counts over all eligible pairs, grouping tables by summary."""
    good, bad = Counter(), Counter()
    for t in tables(m):
        path, wins = summary(t, m)
        if wins & 1:
            good[path, wins] += 1
        elif wins:
            bad[wins] += 1
    out, alone = Counter(), 0
    for (path, ww), c in good.items():
        for wv, d in bad.items():
            out[classify(path, ww, wv, m)] += c * d
            if one_change_alone(wv, m):
                alone += c * d
    return {"total": sum(out.values()), "kinds": dict(sorted(out.items())), "mark_one": alone}


def record(w, v, m, sw, sv, gw, gv, need, weight=1):
    if common_course(w, v, m):
        need["common_course"] += weight
        return
    kind = classify(sw[0], sw[1], sv[1], m)
    if kind == "none":
        kind = "none_history" if own_history(w, v, m, gw, gv) else "none_outside"
    need["needs"] += weight
    need[kind] += weight
    if one_change_alone(sv[1], m):
        need["mark_one"] += weight


def needing_exact(m):
    """Exact counts, separating pairs that one common course serves from pairs that need a difference."""
    good, bad = [], []
    for t in tables(m):
        s = summary(t, m)
        if s[1] & 1:
            good.append((t, s, savable(t, m)))
        elif s[1]:
            bad.append((t, s, savable(t, m)))
    need = Counter()
    for w, sw, gw in good:
        for v, sv, gv in bad:
            record(w, v, m, sw, sv, gw, gv, need)
    return dict(sorted(need.items()))


def needing_sample(m, pairs, seed):
    rng = random.Random(seed)

    def draw(want):
        while True:
            t = tuple(rng.randrange(m + 1) for _ in range(2 * m))
            s = summary(t, m)
            if (s[1] & 1) if want else (s[1] and not s[1] & 1):
                return t, s, savable(t, m)

    need = Counter()
    for _ in range(pairs):
        w, sw, gw = draw(True)
        v, sv, gv = draw(False)
        record(w, v, m, sw, sv, gw, gv, need)
    return {"pairs": pairs, "seed": seed, **dict(sorted(need.items()))}


def main():
    out = {
        "all_eligible": {str(m): all_eligible(m) for m in (2, 3, 4)},
        "needing_exact": {str(m): needing_exact(m) for m in (2, 3)},
        "needing_sample": {str(m): needing_sample(m, 100_000, 20261223) for m in (4, 5)},
    }
    json.dump(out, sys.stdout, indent=1, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
