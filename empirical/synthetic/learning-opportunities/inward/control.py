"""Sensitivity checks in CONTROL.zh.md. Does not change any verdict."""
import argparse
from pathlib import Path

import numpy as np

from network import P, SEEDS, TIMES, require, setup, write_json
from score import correct, data, ridge


def direction(item):
    return item["W"][1] - item["W"][0]


def normalize(x):
    length = np.linalg.norm(x)
    return (x / length if length else x), float(length)


def first_controls(order, residue, label):
    ab = np.stack(divmod(np.arange(P*P), P), axis=1)
    digits = ab % 2
    return dict(one_hot=np.eye(P)[ab].reshape(len(label), -1), bits=digits,
                product=np.column_stack((digits, digits.prod(axis=1))),
                residue=np.eye(P)[residue], constant=np.ones((len(label), 1)))


def check(path, seed):
    order, residue, label, table = data(path, seed)
    test = order[400:]
    h = table["stop"]["h"][test]
    ref, _ = normalize(direction(table["fork"]))
    truth = label[test]
    old = h @ ref
    orientations, readers = {}, {}
    for name in TIMES:
        item = table[name]
        w = direction(item)
        unit, length = normalize(w)
        scaled = h @ (ref * length)
        y = h @ unit
        orientations[name] = dict(length=length, cosine=float(unit @ ref),
                                  changed=int(((old > 0) != (y > 0)).sum()),
                                  scale_changed=int(((old > 0) != (scaled > 0)).sum()),
                                  ties=int((y == 0).sum()), scale_ties=int((scaled == 0).sum()),
                                  on_stop=int(((y > 0) == truth).sum()),
                                  scaled_ref=int(((scaled > 0) == truth).sum()),
                                  float_error=int(((y > 0) != (h.astype("f") @
                                                    item["W"].astype("f").T).argmax(1)).sum()))
    require(orientations["fork"]["changed"] == 0, "same head")
    features = first_controls(order, residue, label)
    for n in (32, 128, 320):
        ix = order[:n]
        train_y = label[ix]
        readings = {}
        for name, x in features.items():
            readings[name] = correct(ridge(x, ix, train_y) > 0, label, test)
        votes = np.bincount(residue[ix], weights=2*train_y-1, minlength=P)
        readings["vote"] = correct(votes[residue] > 0, label, test)
        scales = {}
        for name in TIMES:
            rows = table[name]["h"]
            centered = rows - rows[ix].mean(0)
            scale = float(np.sqrt((centered[ix]**2).sum()/n))
            require(scale > 0, "zero rows")
            scales[name] = scale
            readings[name] = correct(ridge(centered / scale, ix, train_y) > 0, label, test)
        require(readings["stop"] == readings["stop_penalty"] == readings["park"], seed, n)
        readers[str(n)] = dict(correct=readings, scale=scales)
    return dict(orientations=orientations, readers=readers)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    setup()
    write_json(args.output, {str(seed): check(args.path, seed) for seed in SEEDS})
