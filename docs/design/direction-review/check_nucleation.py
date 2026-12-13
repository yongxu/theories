"""Replay the archived E2 counts and check the effect of rounding at zero.

Run from anywhere inside this checkout with Python 3. This is a retrospective
comparison. It reads the archived parameters and results without modifying them.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import random
from statistics import mean
import subprocess


ROOT = "archive/v1-final:experiments/de-novo-veto-nucleation-gradient-lab/v2/"
SPEC = "61003c49bed1cece1d1671d89e019cb122b4e13f4a97e077dbf10204747f7d46"


def check(test, message):
    if not test:
        raise ValueError(message)


def archived(name):
    return subprocess.check_output(["git", "show", ROOT + name])


def neighbors(ring):
    if ring:
        return [[(i + k) % 24 for k in (-2, -1, 1, 2)] for i in range(24)]
    return [list(range(i)) + list(range(i + 1, 24)) for i in range(24)]


def flips(key, together, eta, steps):
    rng = random.Random(key)
    for _ in range(steps):
        if together:
            blocks = [rng.random() < eta for _ in range(6)]
            yield [flag for flag in blocks for _ in range(4)]
        else:
            yield [rng.random() < eta for _ in range(24)]


def history(adj, start, flags, exact):
    # B=3/4. The increment is (60*k - 21*d)/(200*d) for d neighbors.
    d = len(adj[0])
    bound = 150 * d if exact else 0.75
    state = [bound if start == "vigilant" or (start == "pioneer" and i == 0)
             else -bound for i in range(24)]
    for row in flags:
        acts = [(x > 0) != flip for x, flip in zip(state, row)]
        if d == 4:
            counts = [sum(acts[j] for j in js) for js in adj]
        else:
            total = sum(acts)
            counts = [total - bit for bit in acts]
        if exact:
            raw = [x + 60 * k - 21 * d for x, k in zip(state, counts)]
        else:
            raw = [x + 0.30 * (k / d - 0.35) for x, k in zip(state, counts)]
        state = [max(-bound, min(bound, x)) for x in raw]
        yield state


def outcome(adj, start, flags, exact):
    if start == "pioneer":
        return any(state[0] <= 0 for state in history(adj, start, flags, exact))
    tail = [sum(x > 0 for x in state) for state in history(adj, start, flags, exact)][-50:]
    if exact:
        return sum(tail) * 20 >= 17 * 50 * 24
    return mean(k / 24 for k in tail) >= 0.85


def first_sign_difference(adj, flags):
    """Check which site first took a different decision under the same flips."""
    floats = history(adj, "pioneer", flags, False)
    exact = history(adj, "pioneer", flags, True)
    for t, (xs, ys) in enumerate(zip(floats, exact), 1):
        for j, (x, y) in enumerate(zip(xs, ys)):
            if (x > 0) != (y > 0):
                check(y == 0 and 0 < x < 1e-12, (t, j, x, y))
                return t, j
    raise ValueError("different pioneer decisions without different signs")


def replay(spec, original):
    cfg = spec["hyperparams"]["e2"]
    tests = [("blind", "escapes", cfg["horizon"]),
             ("vigilant", "basin_survival", cfg["basin_horizon"]),
             ("pioneer", "pioneer_fallbacks", cfg["pioneer_horizon"])]
    seen = set()
    changed = []
    for topo, mode in cfg["arms"]:
        adj = neighbors(topo == "ring_local")
        for eta in cfg["eta_grid"]:
            arm = f"{topo}__{mode}@{eta}"
            seen.add(arm)
            for start, metric, steps in tests:
                total = exact_total = 0
                for seed in spec["seeds"]["e2"]:
                    key = f"{seed}|{topo}__{mode}|{eta}|{start}"
                    flags = list(flips(key, mode == "correlated", eta, steps))
                    a = outcome(adj, start, flags, False)
                    b = outcome(adj, start, flags, True)
                    total += a
                    exact_total += b
                    if a != b:
                        check(start == "pioneer" and topo == "ring_local", key)
                        changed.append((key, int(a), int(b), first_sign_difference(adj, flags)))
                check(total == original[arm][metric], (arm, metric, total))
                if total != exact_total or eta == 0.25:
                    print(arm, metric, "float / exact", total, exact_total)
    check(seen == set(original), "unexpected archived arms")
    print("Matched", len(seen), "cells and", len(seen) * len(tests), "counts")
    print("Changed: key, float, exact, first different (step, site)", changed)
    check(len(changed) == 4, "unexpected number of differences")


def four_flips():
    # Separate conditional comparison. It uses no experimental seed or new draw.
    for ring in (True, False):
        counts = Counter()
        for a, b in combinations(range(6), 2):
            flags = [[i // 4 in (a, b) for i in range(24)]] * 4 + [[False] * 24] * 196
            adjacent = b - a in (1, 5)
            for exact in (False, True):
                path = list(history(neighbors(ring), "blind", flags, exact))
                active = [sum(x > 0 for x in state) for state in path]
                expected = ring and adjacent
                check(active[:4] == [0, 0, 0, 4 if expected else 0], (a, b, exact))
                check(active[-1] == (24 if expected else 0), (a, b, active[-1]))
                first = active.index(24) + 1 if 24 in active else None
                check(first == ((154 if exact else 153) if expected else None), (a, b, first))
                counts[exact, adjacent, first] += 1
        print("Ring" if ring else "Complete", "(exact, adjacent, first all positive)", dict(counts))


def main():
    raw = archived("FREEZE-SPEC.json")
    check(sha256(raw).hexdigest() == SPEC, "unrecognized protocol")
    spec = json.loads(raw)
    for k in range(5):
        check((60 * k - 21 * 4 > 0) == (k >= 2), k)
    for name, digest in spec["frozen_file_sha256"].items():
        check(sha256(archived(name)).hexdigest() == digest, name)
    report = json.loads(archived("results/report.json"))
    check(report["freeze_spec_sha256"] == SPEC, "results from another protocol")
    replay(spec, report["e2"]["cells"])
    four_flips()


if __name__ == "__main__":
    main()
