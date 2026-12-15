"""Audit the first changed decision from archived deliveries, using exact dyadic scores."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

import numpy as np

from check import HERE, REQUESTS, turn
from experiment import schedule
from network import P, SEEDS, require, setup
from score import data


def integral(vectors):
    exp = max(float(x).as_integer_ratio()[1] for x in vectors.flat)
    rows = [[int(x*exp) for x in v] for v in vectors]
    return rows, exp


def gap(h, requests, trace, t):
    rows, step = h
    def diff(i, j):
        triple = requests[i].triple
        a, b = triple[0], triple[1+j]
        x, y = [rows[P*r+s] for r, s in (a, b)]
        return [abs(p-q) for p, q in zip(x, y)]
    choices, _, _, bits = trace
    n = 7 if t < 15 else 15
    score = [0]*len(rows[0])
    for i, b in enumerate(bits[:n]):
        if b != "-":
            d = diff(i, int(choices[i]))
            score = [x+(2*int(b)-1)*y for x, y in zip(score, d)]
    num = sum(z*(x-y) for z, x, y in zip(score, diff(t, 1), diff(t, 0)))
    return num, step**2


def analyze(seed, logs):
    order, _, _, src = data(HERE.parent/"fits", seed)
    tv = src["teach"]["h"]
    rotations = [turn(seed, i) for i in range(8)]
    base = integral(tv)
    test = set(order[400:])
    choices = sorted({key[0] for key in logs if key[0].startswith("Q")})
    require(choices == ["Q"+str(i) for i in range(8)], seed, "missing rotation")
    variants = {k: integral(tv @ rotations[i]) for i, k in enumerate(choices)}
    pools = [[(a, (r-a)%P) for a in range(P) if a*P+(r-a)%P in test] for r in range(P)]
    counts = {s: Counter() for s in "PO"}
    record = {s: None for s in "PO"}
    for req in REQUESTS:
        tasks = schedule(req, P, pools)
        for s, tally in counts.items():
            orig = logs["hidden", req][s]
            for key in variants:
                now = logs[key, req][s]
                tally["all"] += 1
                require(orig[1] == now[1], "cost")
                if orig[0] == now[0]:
                    require(orig == now, "different history without a different question")
                    continue
                t = next(j for j in range(P) if orig[0][j] != now[0][j])
                require(t >= 7 and all(a[:t]==b[:t] for a,b in zip(orig, now)), "prefix")
                a, b = gap(base, tasks, orig, t), gap(variants[key], tasks, now, t)
                for (x, d), tape in zip((a,b),(orig,now)):
                    require(x != 0 and int(x>0) == int(tape[0][t]), "tie or floating choice", seed, req, s)
                tally["changed"] += 1
                tally["middle" if t < 15 else "end"] += 1
                small = min(abs(x)/d for x,d in (a,b))
                if record[s] is None or small < record[s][0]:
                    record[s] = [small, seed, req, s, key, t, a[0]/a[1], b[0]/b[1]]
                tally["near"] += any(abs(x)*10**10 <= d for x,d in (a,b))
                tally["first_clue_changed"] += orig[3][t] != now[3][t]
                tally["later_received_diff"] += orig[3][t:] != now[3][t:]
                tally["end_gain"] += int(now[2][15:].count("1") > orig[2][15:].count("1"))
                tally["end_loss"] += int(now[2][15:].count("1") < orig[2][15:].count("1"))
    return dict(counts=counts, nearest=record)


if __name__ == "__main__":
    setup()
    logs = {s: {} for s in SEEDS}
    with gzip.open(HERE/"traces.jsonl.gz") as f:
        for line in f:
            s,k,i,row = json.loads(line)
            if k=="hidden" or k.startswith("Q"):
                require((k,i) not in logs[s], "duplicate")
                logs[s][k,i] = row
    results = {s: analyze(s, logs[s]) for s in SEEDS}
    print(json.dumps(results, sort_keys=True, separators=(",", ":")))
