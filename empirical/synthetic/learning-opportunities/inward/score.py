"""Fixed held-out scores and crossed reader/trunk tests. No gradient steps."""
import argparse
import json
from pathlib import Path
import random

import numpy as np
import torch

from network import (END, FORK, HERE, P, SEEDS, SPEC, TIMES, questions, read_weights, require,
                     restore, setup, sha, write_json)


def ridge(x, train, labels):
    """An affine reader with a unit penalty on the slope only."""
    x = np.asarray(x, dtype=np.float64)
    features = x - x[train].mean(axis=0)
    y = labels.astype(np.float64) * 2 - 1
    row = features[train]
    bias = float(y.mean())
    beta = np.linalg.solve(row.T @ row + np.eye(x.shape[1]), row.T @ (y - bias))
    return features @ beta + bias


def correct(y, label, test):
    return int(np.count_nonzero(y[test] == label[test]))


@torch.no_grad()
def data(path, seed):
    """Build immutable per-item features before any selection or witness search."""
    history = json.loads((path / f"{seed}.json").read_text())
    wt = path / f"{seed}.npz"
    require(history["seed"] == seed and history["plan"] == SPEC and
            sha(wt) == history["weights"], seed, "identity")
    states = read_weights(wt, seed)
    x, residue, truth = questions()
    result = {}
    for name in TIMES:
        model = restore(states, name)
        m, y, h = model(x)
        result[name] = dict(main=m.double().numpy(), aux=y.double().numpy(),
                            h=h.double().numpy(), M=model.head.weight.double().numpy(),
                            W=model.aux_head.weight.double().numpy())
    return states["order"], residue.numpy(), truth.numpy(), result


def fitted_views(table, order, label, seed, n=128):
    random_indices = order[:n].tolist()
    random.Random(seed + 800000 + n).shuffle(random_indices)
    views = {}
    for name in TIMES:
        for column in ("h", "main", "h_scrambled"):
            shuffled = column == "h_scrambled"
            x = table[name]["h" if shuffled else column]
            y = label[random_indices if shuffled else order[:n]]
            views[name, column] = ridge(x, order[:n], y)
    return views


def accuracy_table(table, order, label, residue, seed):
    test = order[400:]
    require(len(test) == 129 and len(set(map(int, order))) == P * P, seed, "split")
    rows = {}
    views = {n: fitted_views(table, order, label, seed, n) for n in [32, 128, 320]}
    for name, item in table.items():
        aux = item["aux"]
        h = item["h"]
        ans = aux.argmax(1)
        w = item["W"][1] - item["W"][0]
        margin = (aux[:, 1] - aux[:, 0])[test]
        readings = dict(
            main=correct(item["main"].argmax(1), residue, test),
            aux=correct(ans, label, test),
            aux_ties=int(np.sum(margin == 0)), norm=float(np.linalg.norm(w)),
            abs_margin=float(np.mean(np.abs(margin))),
            min_abs_margin=float(np.min(np.abs(margin))),
            main_changed=int(np.sum(item["main"][test].argmax(1) !=
                                    table["fork"]["main"][test].argmax(1))),
            changed=int(np.sum(ans[test] != table["fork"]["aux"][test].argmax(1))),
            ridge={}, swap={})
        for n, reader in views.items():
            readings["ridge"][str(n)] = {
                c: correct(reader[name, c] > 0, label, test) for c in ["h", "main", "h_scrambled"]}
        # Reapply readers in float32 as in the model. No optimization after exchange.
        for origin in TIMES:
            W = table[origin]["W"]
            new = torch.nn.functional.linear(torch.from_numpy(h).float(),
                                             torch.from_numpy(W).float()).numpy()
            require(origin != name or np.array_equal(new, aux), name, "reader")
            readings["swap"][origin] = {
                "correct": correct(new.argmax(1), label, test),
                "changed": int(np.sum(new[test].argmax(1) != ans[test])),
                "ties": int(np.sum(new[test, 0] == new[test, 1])),
                "mean_abs_margin": float(np.mean(np.abs(new[test, 1] - new[test, 0])))}
        rows[name] = readings
    for name in ["park", "stop_penalty"]:
        for k in ("h", "main"):
            require(np.array_equal(table[name][k], table["stop"][k]), name, k)
        require(rows[name]["ridge"] == rows["stop"]["ridge"], name, "refit")
    require(np.array_equal(table["fork"]["W"], table["park"]["W"]), "park")
    return rows


def verdict(rows):
    def aux(name):
        return rows[name]["aux"]

    def refit(name):
        return rows[name]["ridge"]["128"]["h"]

    ok = all(10 * n >= 9 * 129 for n in [
        aux("fork"), rows["fork"]["main"], rows["teach"]["main"], rows["teach_penalty"]["main"],
        rows["stop"]["main"], rows["stop_penalty"]["main"]])
    stand_alone = {
        "I1": ok,
        "I2": 10 * aux("teach") >= 9 * 129 and 4 * (aux("teach") - aux("stop_penalty")) >= 129,
        "I3": 10 * (aux("stop") - aux("stop_penalty")) >= 129,
        "I4": (4 * refit("stop") >= 3 * 129 and
               20 * (refit("stop") - aux("stop_penalty")) >= 3 * 129 and
               20 * (refit("stop") - max(refit("never"), refit("initial"))) >= 129)}
    return stand_alone, {k: ok and value for k, value in stand_alone.items()}


def monitor(path, seed):
    curves = json.loads((path / f"{seed}.json").read_text())["history"]
    times = {}
    for name in TIMES[2:]:
        rows = {}
        for arm in ["never"] if name == "never" else ["shared", "stop" if name == "park" else name]:
            for i, row in curves[arm].items():
                if name == "park" and arm == "stop":
                    row = row["park"]
                if int(i) in rows:
                    require(rows[int(i)] == row["monitor"], seed, "fork mismatch")
                rows[int(i)] = row["monitor"]
        times[name] = {}
        require(set(rows) == set(range(0, END+1, 100)), seed, name, "monitor times")
        for j, question in enumerate(("main", "aux")):
            if name == "never" and question == "aux":
                continue
            passed = [i for i in sorted(rows) if rows[i][j] >= 72]
            dropped = [i for i in sorted(rows) if passed and i > passed[0] and i not in passed]
            times[name][question] = dict(first=min(passed, default=None),
                                         first_drop=min(dropped, default=None),
                                         fork=rows[FORK][j], end=rows[END][j])
    return times


def score(path):
    fit = json.loads((path / "fit.json").read_text())
    require(all(sha(HERE / f) == digest for f, digest in fit["sources"].items()),
            "fit code mismatch")
    result = {}
    for seed in SEEDS:
        order, residue, label, table = data(path, seed)
        rows = accuracy_table(table, order, label, residue, seed)
        diagnostic, passed = verdict(rows)
        result[str(seed)] = dict(rows=rows, diagnostic=diagnostic, passed=passed,
                                 monitor=monitor(path, seed))
    counts = {k: sum(v["passed"][k] for v in result.values()) for k in diagnostic}
    return dict(spec=SPEC, test_size=129, results=result,
                count=counts, verdict={k: v >= 5 for k, v in counts.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    setup()
    summary = score(args.path)
    write_json(args.output, summary)
    print(summary["count"], summary["verdict"])
