"""Check saved predictions with a second computation. No fitting.

Rebuild each of the three 570-point tests in full. Product abcd fixes i
just when (ab)^-1 and cd agree at i. No block formula or torch in the
score check. import extension only for storing points and constructing
exactly the same out-of-distribution cases.
"""
import gzip
import hashlib
import json
from itertools import product
from pathlib import Path

import numpy as np

from extension import KINDS, NEW, swapped
from worlds import SPLITS, active, cut, generate, mul, put, replay

ROOT = Path(__file__).resolve().parent


def read(root, name):
    f = ROOT / root / name
    if name.endswith(".gz"):
        with gzip.open(f) as stream:
            return json.load(stream)
    return json.loads(f.read_text())


def independent_features(c):
    rows = []
    x, z = c.x, c.z
    for q in c.ks:
        j = mul(x, q)
        roles = (x, *put(c.left, j, z), q)
        pairs = np.array([mul(a, b) for a, b in product(roles, repeat=2)])
        inverse = pairs.argsort(axis=1)
        equal = (inverse[:, None, :] == pairs[None, :, :])
        rows.append(equal.mean(axis=2).flatten())
    return np.stack(rows)


def check_world(c):
    """Also check the actual address and which new product arrived, not just a score."""
    assert replay(c, None) == (False, [])
    expected = c.ks.index(c.target)
    for i, q in enumerate(c.ks):
        proposal = put(c.left, mul(c.x, q), c.z)
        s = cut(c, i)
        assert list(s.offers()) == [proposal]
        # Check all Stage obligations, including noninterference of requests.
        pending = {i for i in s.here if s.notes.get(i) and s.notes[i][0] is not None}
        assert pending == {c.z, c.target}
        for holder in pending:
            left, peer = s.notes[holder]
            out = mul(*put(left, holder, peer))
            assert active(holder, peer) and peer not in pending and out not in pending
        assert mul(c.u, c.target) == c.x
        assert c.x not in s.here and c.u not in s.here
        assert s.notes[c.target] == (False, c.u)
        assert s.notes[c.z] == (not c.left, mul(c.x, q))
        first = mul(*proposal)
        assert first not in s.here and first != c.x
        assert (first == c.u) == (q == c.target)
        # Use the hidden name only to evaluate the separate square equivalence.
        assert (mul(first, q) == c.x) == (mul(q, q) == mul(c.target, c.target))
        should = [first] + ([c.x] if i == expected else [])
        assert replay(c, i) == (i == expected, should)
    return expected


def literal_scores(feats, weights, cases):
    n = feats.shape[1]
    scores = {"first": -np.tile(np.arange(n), (len(cases), 1)),
              "last": np.tile(np.arange(n), (len(cases), 1))}
    scores["equation"] = np.array([[mul(l, mul(r, q)) == x for x, l, r, q in c.local()]
                                    for c in cases])
    for key, params in weights.items():
        w = {k: np.array(v) for k, v in params.items()}
        if key.startswith("walk"):
            a = np.exp(w["logits"] - w["logits"].max(axis=1, keepdims=True))
            a /= a.sum(axis=1, keepdims=True)
            layer = feats.reshape(len(cases), n, 4, 4, 4, 4)
            for prob in reversed(a):
                layer = (layer * prob).sum(axis=-1)
            scores[key] = layer
            idx = np.ravel_multi_index(a.argmax(axis=1), (4, 4, 4, 4))
            scores[key.replace("walk", "word")] = feats[:, :, idx]
        else:
            h = np.maximum(0, feats @ w["0.weight"].T + w["0.bias"])
            scores[key] = (h @ w["2.weight"].T + w["2.bias"])[:, :, 0]
    return scores


def verify(cases, weights, decisions, summary):
    actual = [check_world(c) for c in cases]
    feats = np.stack([independent_features(c) for c in cases])
    scores = literal_scores(feats, weights, cases)
    for name, expected in decisions.items():
        val = scores[name]
        picks = val.argmax(axis=1).tolist()
        assert picks == expected["selected"], name
        missed = [i for i, (a, b) in enumerate(zip(picks, actual, strict=True)) if a != b]
        ties = sum(np.count_nonzero(row == row.max()) > 1 for row in val)
        assert missed == expected["missed"], name
        assert summary[name]["correct"] == len(cases)-len(missed), name
        assert summary[name]["ties"] == ties, name
        if "replaced" in summary[name]:
            assert summary[name]["erased"] == summary[name]["replaced"] == 0
    return actual


def check_digest(cases, info):
    raw = json.dumps([c.key() for c in cases], separators=(",", ":")).encode()
    assert hashlib.sha256(raw).hexdigest() == info["digest"]


def verify_saved():
    weights = read("first", "weights.json.gz")
    first = read("first", "results.json")
    log1 = read("first", "decisions.json.gz")
    for split in SPLITS:
        name = split[0]
        cases, _ = generate(split)
        info = first["splits"][name]
        check_digest(cases, info)
        actual = verify(cases, weights, log1[name]["runs"], info["scores"])
        assert actual == log1[name]["success_indices"]
        print(name, len(cases), "histories verified")
    second = read("second", "results.json")
    log2 = read("second", "decisions.json.gz")
    base, _ = generate(NEW)
    check_digest(base, second["data"])
    for kind in KINDS:
        for t in (0, 1, 8, second["end"]):
            cases = [swapped(c, kind, t) for c in base]
            actual = verify(cases, weights, log2[kind][str(t)], second["runs"][kind][str(t)])
            assert actual == second["data"]["success_indices"]
            print(kind, len(cases[0].x), "points,", len(cases), "histories verified")


if __name__ == "__main__":
    verify_saved()
