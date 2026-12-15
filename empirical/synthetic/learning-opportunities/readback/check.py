"""Replay the original live choices. The only randomness is a frozen change of coordinates."""
from __future__ import annotations

import argparse
import gzip
import json
import math
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bridge import SCHEDULE, compare, digits, intervene, null
from experiment import SEEDS as REQUESTS, choose, differences, learn, ranges, review, schedule
from network import P, SEEDS, WIDTH, require, setup, sha, write_json
from score import data


def peak(x):
    return float(np.max(np.abs(x)))


def turn(seed, i):
    q, r = np.linalg.qr(np.random.default_rng(6152000 + (seed-615101)*8+i)
                        .standard_normal((WIDTH, WIDTH)))
    require(np.all(np.diag(r)), "singular")
    return q * np.sign(np.diag(r))


def cell(item, gamma, beta, test):
    """Diagnostic beyond R2. Exact reachable margins at fixed main logits and centered norm."""
    h, M, w = item["h"][test], item["M"], np.diff(item["W"], axis=0)[0]
    z = (h-beta)/gamma
    b = np.vstack([M*gamma, np.ones_like(gamma)])
    kernel = null(b)
    require(np.trace(kernel) > 1.5, "sphere not connected")
    free = z @ kernel
    residual = (z-free) @ (gamma*w) + beta @ w
    radius = np.linalg.norm(free, axis=1) * np.linalg.norm(kernel @ (gamma*w))
    lo, hi = residual-radius, residual+radius
    within = (lo <= 0) & (hi >= 0)
    gap = np.abs(np.abs(residual)-radius)
    require(np.min(gap) > 1e-8, "ambiguous boundary")
    return dict(zero=int(sum(within)), fixed_pos=int(sum(lo > 0)), fixed_neg=int(sum(hi < 0)),
                nearest=float(min(gap)), min_slack=float(min(WIDTH-(z*z).sum(1))),
                centering_error=peak(z.sum(1)))


def readback(item, weights, test):
    h, M, w = item["h"], item["M"], np.diff(item["W"], axis=0)[0]
    gamma = weights["teach.ln_f.weight"].astype(float)
    beta = weights["teach.ln_f.bias"].astype(float)
    require(np.all(gamma), "zero scale")
    c = 1 / gamma
    y = intervene(item)[0]["erase"]
    u = null(M) @ w
    d = u / (u @ u)
    coeff = c @ d
    require(coeff != 0, "affine readback undefined")
    # No original h, item, label, or lookup table in this decoder.
    restored = ((beta - y) @ c) / coeff
    truth = item["aux"][test].argmax(1)
    err = peak(restored[test] - h[test] @ w)
    correct = int(sum((restored[test] > 0) == truth))
    statistics = dict(recovered=correct, signed_error=err, original_sign_margin=float(min(abs(h[test]@w))),
                      residual=peak((h[test]-beta)@c), cd=float(coeff),
                      cosine=float(coeff/(np.linalg.norm(c)*np.linalg.norm(d))),
                      vector_error=peak((y + restored[:, None]*d-h)[test]),
                      zero_error=peak(y[test]@w), cell=cell(item, gamma, beta, test))
    v = null(np.vstack([M, c])) @ w
    length = float(np.linalg.norm(v))
    require(length >= 1e-8, "no constraint-preserving direction")
    t = h - np.outer(h @ w, v / (v@v))
    checks = [peak(t @ M.T-h @ M.T), peak(t @ w), peak((t-h) @ c)]
    outside = lambda x: int(sum((((x[test]-beta)/gamma)**2).sum(1) >= WIDTH))
    statistics.update(projected_norm=length, tangent_errors=checks, erase_out=outside(y),
                      hidden_out=outside(h), tangent_out=outside(t))
    return y, t, statistics


def protocol(table, site, requests, invariant):
    f = [differences(q.triple, table) for q in requests] if not invariant else None
    if invariant:
        # Keep the signs INSIDE the inner product. Use only retrieved bits.
        f = [tuple(tuple(float(u-v) for u, v in zip(table[q.triple[0]], table[c]))
                   for c in q.triple[1:]) if q.triple else () for q in requests]
    w, bought, money, ties = None, [], 4*P//3, 0
    rows, scores = [], []
    for stage, times in enumerate(ranges(P)):
        retrieved = []
        for t in times:
            pair = f[t]
            s = None
            if not invariant:
                j = choose(t, pair, w)
                if w is not None and pair:
                    s = [math.fsum(a*b for a, b in zip(w, x)) for x in pair]
            elif not pair:
                j = -1
            elif not bought:
                j = t % 2
            else:
                s = [math.fsum(sign*abs(math.fsum(a*b for a, b in zip(x, u)))
                               for sign, u in bought) for x in pair]
                tie = abs(s[0]-s[1]) <= 1e-9
                ties += tie
                j = t % 2 if tie else int(s[1] > s[0])
            row, money = review(site, requests[t], P, j, money, stage < 2)
            rows.append(row)
            scores.append(s)
            if row.status == "arrived":
                retrieved.append(t)
        for t in retrieved:
            row = rows[t]
            rows[t] = row._replace(received=row.bit)
            x = f[t][row.choice]
            if invariant:
                bought.append((2*row.bit-1, x))
            else:
                w = learn("live", w, x, row.bit)
    return digits(rows), scores, ties


def tally(logs):
    return {s: sum(row["live"][s][2][15:].count("1") for row in logs) for s in "PO"}


def run_one(path, seed, archive, stream):
    order, _, _, table = data(path, seed)
    item = table["teach"]
    test = order[400:]
    with np.load(path/f"{seed}.npz", allow_pickle=False) as weights:
        y, t, statistics = readback(item, weights, test)
    h, M, W = item["h"], item["M"], item["W"]
    pools = [[(a, (r-a) % P) for a in range(P) if P*a+(r-a) % P in test] for r in range(P)]
    batch = [schedule(i, P, pools) for i in REQUESTS]
    examples, records, stats, errors = {}, {}, {}, []
    def simulate(key, x, inv=False):
        v = x.reshape(P, P, -1) if inv else x.reshape(P, P, -1).tolist()
        logs, details, ties = [], [], 0
        for i, requests in zip(REQUESTS, batch):
            row, scores = {}, {}
            for site in "PO":
                row[site], scores[site], n = protocol(v, site, requests, inv)
                ties += n
            logs.append({"live": row})
            details.append(scores)
            if key in ("hidden", "erase"):
                for s in "PO":
                    require(row[s] == archive[seed, key, i][s], "original mismatch", seed, key, i, s)
            stream.write((json.dumps([seed, key, i, row], separators=(",", ":"))+"\n").encode())
        ref = "invariant" if inv else "hidden"
        records[key] = logs
        stats[key] = dict(found=tally(logs), ties=ties,
                          versus=compare(logs, records[ref], sites="PO"))
        if key == ref:
            return details
        if inv:
            require(logs == records[ref], "invariant choices changed", seed, key)
        elif not examples and key.startswith("Q"):
            source = records["hidden"]
            for i, (orig, rotated) in enumerate(zip(source, logs)):
                a, b = orig["live"]["P"], rotated["live"]["P"]
                if a[2][15:].count("1") >= b[2][15:].count("1"):
                    continue
                j = next(t for t in range(P) if a[0][t] != b[0][t])
                examples.update(view=key, request=i+REQUESTS.start, first=j, menu=batch[i][j],
                                original=a, rotated=b, before=original[i]["P"][j],
                                after=details[i]["P"][j], payer="P")
                break
    original = simulate("hidden", h)
    simulate("erase", y)
    simulate("tangent", t)
    simulate("invariant", h, True)
    for i in range(8):
        q = turn(seed, i)
        r = h @ q
        err = peak(r[test] @ r[test].T - h[test] @ h[test].T)
        for A in [M, W]:
            new, old = r[test] @ (A @ q).T, h[test] @ A.T
            err = max(err, peak(new-old))
            require(np.array_equal(old.argmax(1), new.argmax(1)), "changed reader")
        require(err <= 1e-9, seed, i, "changed scores", err)
        errors.append(err)
        simulate("Q"+str(i), r)
        simulate("invariant"+str(i), r, True)
    end = lambda n: stats[n]["found"]["P"]
    qs = ["Q"+str(i) for i in range(8)]
    both = [a for a in qs if all(stats[a]["versus"]["P"]["end"][k] for k in ("lost", "gained"))]
    verdict = dict(R1=statistics["recovered"] == len(test),
                   R2=max(statistics["tangent_errors"]) <= 1e-6 and
                      end("hidden") < end("tangent") < end("erase"),
                   R3=bool(both and len({end(a) for a in qs}) >= 2))
    return dict(details=statistics, rotation_errors=errors, views=stats,
                example=examples, verdict=verdict)


def run(dest):
    setup()
    require(sha(HERE.parent/"outward/experiment.py") == SCHEDULE, "changed protocol")
    dest.mkdir(parents=True, exist_ok=False)
    archive = {}
    with gzip.open(HERE.parent/"crossed/decisions.jsonl.gz") as f:
        for line in f:
            s, k, i, traces = json.loads(line)
            if k in ("hidden", "erase"):
                archive[s, k, i] = traces["live"]
    report = {}
    traces = dest/"traces.jsonl.gz"
    with gzip.GzipFile(traces, "wb", mtime=0) as stream:
        for seed in SEEDS:
            row = run_one(HERE.parent/"fits", seed, archive, stream)
            print(seed, row["verdict"], flush=True)
            report[str(seed)] = row
    counts = {k: sum(x["verdict"][k] for x in report.values()) for k in ("R1", "R2", "R3")}
    write_json(dest/"scores.json", dict(rows=report, counts=counts, traces=sha(traces),
                                       passed={k: v >= (4 if k=="R2" else 6)
                                               for k, v in counts.items()}))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    run(ap.parse_args().output)
