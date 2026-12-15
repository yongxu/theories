"""Send exactly one view per run. The network never sees the receipt or the scoring labels."""
from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path
import random
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "inward"), str(HERE / "outward")]
from network import COUPLED, P, SEEDS, require, setup, sha, write_json
from score import data, fitted_views
from experiment import ARMS, SITES, STATUS, evaluate, ranges

SCHEDULE = "a066bee2b99a888a0bb6ecdc3181008145142f1cb0b9a71cb4dc94f819ee1fd9"


def null(A):
    """Projector onto the numerically specified null space, not an inverse Gram approximation."""
    _, s, vh = np.linalg.svd(A, full_matrices=True)
    rank = int(np.count_nonzero(s > 1e-10 * s[0]))
    basis = vh[rank:]
    return basis.T @ basis


def intervene(teach):
    M, h, w = teach["M"], teach["h"], teach["W"][1] - teach["W"][0]
    u = null(M) @ w
    q = null(np.vstack([M, w]))
    lengths = np.linalg.norm(q, axis=0)
    index = int(np.argmax(lengths))
    norm = float(np.linalg.norm(u))
    report = dict(available=False, u_norm=norm, w_norm=float(np.linalg.norm(w)), v_index=index)
    if norm < 1e-8 or lengths[index] < 1e-8:
        return {}, report
    v = q[:, index] / lengths[index]
    delta = h @ w
    displacement = delta[:, None] / norm
    erase = h - displacement * (u / norm)
    sham = h - displacement * v
    sizes = np.linalg.norm(erase - h, axis=1)

    def peak(x):
        return float(np.max(np.abs(x)))

    errors = {"main_erase": peak(erase @ M.T - h @ M.T), "main_sham": peak(sham @ M.T - h @ M.T),
              "erase": peak(erase @ w), "sham": peak(sham @ w - delta),
              "length": peak(sizes - np.linalg.norm(sham-h, axis=1))}
    scale = np.linalg.norm(h, axis=1)
    report.update(available=True, errors=errors, valid=max(errors.values()) <= 1e-6,
                  mean_length=float(sizes.mean()), mean_original_norm=float(scale.mean()),
                  max_length=peak(sizes), max_original_norm=peak(scale))
    return {"erase": erase, "sham": sham}, report


def features(order, label, table, seed):
    teach = table["teach"]
    test = order[400:]
    alt, notes = intervene(teach)
    # Preserve the entire distribution of logits conditional on the true parity
    # in the held-out split. This reference has extra information.
    logits = teach["aux"]
    perm = logits.copy()
    rng = random.Random(seed + 1000000)
    for value in [0, 1]:
        rows = np.sort(test[label[test] == value])
        mix = rows.tolist()
        rng.shuffle(mix)
        perm[rows] = logits[mix]
    require(np.sum(logits[test].argmax(1) == label[test])
            == np.sum(perm[test].argmax(1) == label[test]), seed, "permutation")
    readers = fitted_views(table, order, label, seed)
    views = {"aux": logits, "penalty": table["stop_penalty"]["aux"],
             "hidden": teach["h"], **alt, "hard": logits.argmax(1)[:, None],
             "permuted": perm, "main": teach["main"], "initial": table["initial"]["h"],
             "never": table["never"]["h"], "stopped": table["stop"]["h"],
             "stop_aux": table["stop"]["aux"], "park": table["park"]["aux"],
             "relearn": readers["stop", "h"][:, None],
             "relearn_never": readers["never", "h"][:, None],
             "fork": table["fork"]["aux"], "teach_penalty": table["teach_penalty"]["aux"]}
    return views, notes


def digits(trace):
    def bit(n):
        return "-" if n == -1 else str(n)
    return ["".join(bit(row.choice) for row in trace),
            "".join(str(STATUS.index(row.status)) for row in trace),
            "".join(bit(row.bit) for row in trace),
            "".join(bit(row.received) for row in trace)]


def compact(row):
    return {arm: {key: digits(row["traces"][arm][key]) for key in SITES} for arm in ARMS}


def compare(this, ref, sites=SITES):
    """Net discoveries, with both gains and losses against another view's live policy."""
    output = {}
    for site in sites:
        output[site] = {}
        for phase, ix in [("end", ranges(P)[-1]), ("all", range(P))]:
            chg = up = down = 0
            for a, b in zip(this, ref, strict=True):
                ca, sa, fa, _ = a["live"][site]
                cb, sb, fb, _ = b["live"][site]
                require(sa == sb, "changed opportunity cost")
                for t in ix:
                    chg += ca[t] != cb[t]
                    up += fa[t] == "1" and fb[t] != "1"
                    down += fa[t] != "1" and fb[t] == "1"
            output[site][phase] = dict(changed=chg, gained=up, lost=down)
    return output


def found(view, arm="live", site="P", phase="end"):
    return view[arm][site][phase]["found"]


def joint(view, arm="live", phase="end"):
    return sum(found(view, arm, k, phase) for k in ("P", "O"))


def judge(r, notes):
    a, b, h = r["aux"], r["penalty"], r["hidden"]
    delta_p = found(a) - found(b)
    delta_o = found(a, site="O") - found(b, site="O")
    return {
        "J1": delta_p > 0 and delta_p > delta_o and
              found(a) > max(found(a, "shuffle"), found(a, "late")),
        "J2": notes.get("valid", False) and
              min(found(h), found(r["sham"])) > found(r["erase"]) and
              found(h) > found(h, "shuffle"),
        "J3": joint(a) > max(joint(a, "rotate"), joint(a, "first"))}


def pack(path, seed, stream):
    order, _, label, table = data(path, seed)
    held = np.zeros(P * P, dtype=bool)
    held[order[400:]] = True
    views, notes = features(order, label, table, seed)
    stats, logs = {}, {}
    for name, features_ in views.items():
        logs[name] = []

        def save(row):
            traces = compact(row)
            logs[name].append(traces)
            raw = [seed, name, row["seed"], traces]
            stream.write((json.dumps(raw, separators=(",", ":")) + "\n").encode())

        s = evaluate(features_.reshape(P, P, -1).tolist(), P, held.reshape(P, P).tolist(), ledger=save)
        require(all(s[k]["Z"]["all"]["found"] == 0 for k in ARMS), name, seed, "false Z")
        require(s["live"]["P"]["end"]["requests"] == 1024, name, "denominator")
        stats[name] = s
    paired = {}
    for a, b in (("aux", "penalty"), ("aux", "hard"), ("aux", "permuted"),
                 ("hidden", "erase"), ("sham", "erase"), ("park", "penalty"),
                 ("relearn", "relearn_never"), ("stopped", "never")):
        if b not in logs:
            continue
        paired[a + "-" + b] = z = compare(logs[a], logs[b])
        for k in SITES:
            require(z[k]["end"]["gained"] - z[k]["end"]["lost"] ==
                    found(stats[a], site=k) - found(stats[b], site=k), a, b, k)
    return dict(intervention=notes, results=stats, paired=paired, verdict=judge(stats, notes))


def run(path, dest):
    setup()
    require(sha(HERE / "outward/experiment.py") == SCHEDULE, "changed scheduler")
    dest.mkdir(parents=True, exist_ok=False)
    rolls = dest / "decisions.jsonl.gz"
    report = {}
    with gzip.GzipFile(rolls, "wb", mtime=0) as stream:
        for seed in SEEDS:
            report[str(seed)] = r = pack(path, seed, stream)
            print(seed, r["verdict"], flush=True)
    counts = {k: sum(v["verdict"][k] for v in report.values()) for k in ("J1", "J2", "J3")}
    result = dict(spec=COUPLED, schedule=SCHEDULE, traces=sha(rolls),
                  counts=counts, verdict={k: v >= 4 for k, v in counts.items()}, seeds=report)
    with gzip.GzipFile(dest / "comparison.json.gz", "wb", mtime=0) as f:
        f.write((json.dumps(result, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
    print(result["counts"], result["verdict"])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    run(args.path, args.output)
