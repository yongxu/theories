"""Fixed readers on independently trained networks. No gradient updates or search."""
import argparse
import json
from pathlib import Path

import numpy as np
import torch

from fit import (ARMS, END, FORK, HERE, P, SEEDS, SPEC, WIDTH, center, checks, fit_reader,
                 questions, read_weights, require, restore, sha, write_json)
from score import ridge


def features(m, h, Qs):
    order = np.argsort(-m, axis=1, kind="stable")
    pos = order[:, 0]
    one = np.eye(P)[pos]
    ranked = np.argsort(order, axis=1)
    require(np.array_equal(ranked.argmin(1), pos), "ranking")
    top = np.take_along_axis(m, order[:, :2], axis=1)
    e = np.exp(m-m.max(axis=1, keepdims=True))
    prob = e/e.sum(axis=1, keepdims=True)
    delta = center(m)
    require(float(np.max(np.abs(delta-center(np.log(prob))))) < 1e-10, "softmax")
    cols = dict(raw=m, centered=delta, shift=m.mean(axis=1, keepdims=True), winner=one,
                rank=ranked.astype(float), sorted=np.sort(m), probability=prob,
                two=np.column_stack([one, np.eye(P)[order[:, 1]], top[:, 0]-top[:, 1]]),
                hidden=h)
    for d in [2, 4, 6, 8, 12]:
        rounded = np.round(prob, decimals=d)
        cols["log"+str(d)] = center(np.log(np.maximum(rounded, .5*10.**(-d))))
    cols.update({"turn"+str(i): h@matrix.T for i, matrix in enumerate(Qs)})
    return cols


def readers(views, order, y, winner):
    train, test = order[:128], order[400:]
    result = {}
    for k, v in views.items():
        diff = v-v[train].mean(0)
        norm = float(np.sqrt((diff[train]**2).sum()/len(train)))
        def read(x):
            return ridge(x, train, y[train])[test] > 0
        chosen = read(v)
        scaled = read(diff/(norm or 1.0))
        result[k] = dict(correct=int(sum(chosen == y[test])),
                         scaled=int(sum(scaled == y[test])),
                         choices="".join("1" if p else "0" for p in chosen))
        if k.startswith("log") or k in ("probability", "raw", "centered", "winner", "rank"):
            pred = v[test].argmin(1) if k == "rank" else v[test].argmax(1)
            result[k]["changes"] = int(sum(pred != winner[test]))
    return result


def milestone(steps, values):
    first = next((i for i, v in zip(steps, values) if v >= 72), None)
    drop = next((i for i, v in zip(steps, values) if first is not None and
                 i > first and v < 72), None)
    return dict(first=first, drop=drop, end=values[-1])


def waves(arr):
    """Disjoint episodes: perfect training, ≤256, and next perfect training."""
    full, low, found = None, None, []
    for i, n in enumerate(arr):
        if n == 320:
            if low is not None:
                found.append([full, low, int(min(arr[full:i+1])), i])
                low = None
            full = i
        elif full is not None and low is None and n <= 256:
            low = i
    return dict(completed=found, pending=[full, low] if low is not None else None)


def history(blob, measures):
    results = {}
    for name in ARMS:
        records = {int(i): row for i, row in measures[name].items()}
        counts = blob["steps."+name]
        if name != "never":
            records.update({int(i): row for i, row in measures["shared"].items() if int(i)<FORK})
            counts = np.concatenate((blob["steps.shared"][:-1], counts))
        require(len(counts) == END+1 and len(records) == END//100+1 and
                all(int(counts[t]) == row[0][0] for t, row in records.items()), "trajectory")
        times = {}
        for j, k in enumerate(("main", "aux", "centered", "old")):
            if name == "never" and k in ("old", "aux"):
                continue
            steps = [t for t in sorted(records) if len(records[t])>j]
            times[k] = milestone(steps, [records[t][j][1] for t in steps])
        results[name] = dict(monitor=times, waves=waves(counts))
    return results


def index(row):
    fork, teach = row["fork"], row["teach"]
    k = lambda name, method="centered": row[name]["readers"][method]["correct"]
    ok = min(fork["main"], fork["aux"], teach["main"]) >= 117
    c, top = k("teach"), k("teach", "winner")
    result = {"L1": c >= 123 and c-top >= 20,
              "L2": min(row["stop"]["main"], row["never"]["main"]) >= 117 and
                    c-max(k("stop"), k("never")) >= 20,
              "L3": k("teach","rank") >= 110 and k("teach","rank")-top >= 15,
              "L4": sum(k("teach","turn"+str(i)) >= 117 for i in range(8)) >= 6}
    return dict(gate=ok, diagnostic=result, grades={k: (ok or k=="L4") and v
                                                  for k, v in result.items()})


@torch.no_grad()
def assess(path, seed):
    meta = json.loads((path/f"{seed}.json").read_text())
    source = path/f"{seed}.npz"
    require(meta["seed"] == seed and meta["spec"] == SPEC and sha(source) == meta["weights"],
            "mismatched training data")
    blob = read_weights(source, seed)
    order = blob["order"]
    train, monitor, test = order[:128], order[320:400], order[400:]
    x, residue, label = questions()
    truth = label.numpy()
    result = {}
    rotations = []
    for i in range(8):
        z = np.random.default_rng(6154000 + (seed-615301)*8+i)
        q, r = np.linalg.qr(z.standard_normal((WIDTH, WIDTH)))
        rotations.append(q*np.sign(np.diag(r)))
    old = None
    for name in ("initial", "fork", *ARMS):
        model = restore(blob, name)
        lg, aux, h = model(x)
        M = model.head.weight.double().numpy()
        tables = [M@q for q in rotations]
        require(all(np.max(np.abs(M@M.T-v@v.T)) < 1e-10 for v in tables), "rotated head")
        feats = features(lg.double().numpy(), h.double().numpy(), tables)
        pos = lg.argmax(1).numpy()
        readers_ = readers(feats, order, truth, pos)
        row = dict(main=int(sum(pos[test] == residue.numpy()[test])),
                   aux=int(sum(aux.argmax(1).numpy()[test] == truth[test])), readers=readers_)
        c = feats["centered"]
        if name == "fork":
            old = fit_reader(c[train], truth[train])
        if name in ARMS:
            current = ridge(c, train, truth[train])[monitor]
            watch = meta["observations"][name][str(END)]
            require(int(sum((current>0)==truth[monitor])) == watch[2][1], "last reader")
            if name != "never":
                frozen = c@old[0]+old[1]
                require(int(sum((frozen[monitor]>0)==truth[monitor])) == watch[3][1], "frozen")
                row["fixed"] = int(sum((frozen[test]>0) == truth[test]))
        result[name] = row
    return dict(rows=result, history=history(blob, meta["observations"]), **index(result))


def run(path, output):
    checks()
    manifest = json.loads((path/"sources.json").read_text())
    require(all(sha(HERE/k) == v for k, v in manifest.items()), "fit code changed")
    result = {str(seed): assess(path, seed) for seed in SEEDS}
    counts = {k: sum(int(r["grades"][k]) for r in result.values()) for k in ["L1","L2","L3","L4"]}
    write_json(output, dict(results=result, counts=counts, passed={k: v>=5 for k,v in counts.items()}))
    print(counts)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    run(args.path, args.output)
