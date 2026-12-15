"""A falsifier for perfect finite tests. See EXTENSION.zh.md."""
import argparse
import gzip
import json
import math
from itertools import product
from pathlib import Path

import torch
from torch import nn

from learn import CHANNELS, SEEDS, Walk, baseline, dump, prepare, trace_features
from worlds import SPLITS, Case, extend, replay, valid

NEW = ("stress", 8161, 48, 8, 6)
POINTS = (1, 8, 64, 512, 4096, 32768, 262144, 2097152)
KINDS = ("true", "identity", "other")
WORDS = list(product(range(4), repeat=4))


def swapped(case, kind, pairs):
    size = len(case.x)
    moves = tuple(size + (i ^ 1) for i in range(2 * pairs))
    altered = case.ks.index(case.target) + int(kind == "other")
    altered %= len(case.ks)
    ks = [q + moves if i == altered and kind != "identity" else extend(q, pairs*2)
          for i, q in enumerate(case.ks)]
    x, v, a, b = (extend(p, 2*pairs) for p in (case.x, case.v, case.a, case.b))
    target = ks[case.ks.index(case.target)]
    return Case(x, v, a, b, tuple(ks), target, case.left)


def odd(left):
    child = 1 if left else 2
    row = [sum(i in (child, 3) for i in w) % 2 for w in WORDS]
    return torch.tensor(row, dtype=torch.float64)


def extra_points(cases, kind):
    """Return per-word fixed-point counts per added point."""
    tails = torch.ones(len(cases), len(cases[0].ks), 256)
    if kind != "identity":
        for i, c in enumerate(cases):
            j = (c.ks.index(c.target) + int(kind == "other")) % len(c.ks)
            tails[i, j] -= odd(c.left)
    return tails


def saved(root):
    models = {}
    with gzip.open(root / "weights.json.gz") as fp:
        params = json.load(fp)
    for key, weights in params.items():
        if key.startswith("walk"):
            model = Walk()
        else:
            model = nn.Sequential(nn.Linear(256, 32), nn.ReLU(), nn.Linear(32, 1), nn.Flatten(1))
        model.load_state_dict({k: torch.tensor(v) for k, v in weights.items()})
        model.eval()
        models[key] = model
    return models


def fixed_score(feats, nets):
    scores = {}
    for name, net in nets.items():
        scores[name] = net(feats)
        if isinstance(net, Walk):
            scores[name.replace("walk", "word")] = feats[:, :, net.discrete()[1]]
    scores["equation"] = (feats[:, :, WORDS.index((0, 1, 2, 3))] == 1).double()
    return scores


def outcomes(scores, won):
    assert scores.shape == won.shape
    best = scores.argmax(1)
    ok = won.gather(1, best[:, None]).view(-1)
    ties = (scores == scores.max(1, keepdim=True).values).sum(1) > 1
    return dict(selected=best.tolist(), correct=int(ok.sum()), ties=int(ties.sum()),
                missed=(~ok).nonzero().view(-1).tolist())


def exhaustive(training, won):
    values = training.masked_fill(~won[:, :, None], 0).sum(1)
    competitors = training.masked_fill(won[:, :, None], -1).max(1).values
    return {"".join(CHANNELS[c] for c in word): int(count)
            for word, count in zip(WORDS, (values > competitors).sum(0).tolist(), strict=True)}


@torch.no_grad()
def run(out, root):
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.set_default_dtype(torch.float64)
    torch.use_deterministic_algorithms(True)
    out.mkdir(parents=True, exist_ok=True)
    nets = saved(root)
    probs = {}
    for seed in SEEDS:
        net = nets[f"walk-{seed}"]
        probs[seed] = [float(net(odd(side)) / 24) for side in (True, False)]
    end = 1 + math.floor(8 / min(map(min, probs.values())))
    print("odd mass", probs, "end", end)
    train, train_f, train_w, _ = prepare(SPLITS[0])
    keys = {c.key() for c in train}
    cases, features, won, data = prepare(NEW)
    data["train_duplicates"] = [i for i, c in enumerate(cases) if c.key() in keys]
    assert torch.equal(baseline(cases, "equation").bool(), won)
    listing = exhaustive(train_f, train_w)
    print("perfect on training", [w for w, n in listing.items() if n == len(train)])
    result = {"protocol": "848726888817053b272fea7b06adae095816d998",
              "data": data, "odd_mass": probs, "end": end,
              "runs": {}, "checked": [], "strict_winners_on_train": listing}
    logs = {}
    initial = {k: outcomes(v, won) for k, v in fixed_score(features, nets).items()}
    for kind in KINDS:
        tail = extra_points(cases, kind)
        block, entries = {}, {}
        for t in sorted({0, end, *POINTS}):
            f = (8*features + (2*t)*tail) / (8 + 2*t)
            if t in (1, 8):
                actual = [swapped(c, kind, t) for c in cases]
                assert torch.equal(trace_features(actual), f)
                assert torch.equal(baseline(actual, "equation").bool(), won)
                for i, c in enumerate(actual):
                    assert valid(c.x, c.target, c.a, c.ks)
                    for j in range(len(c.ks)):
                        assert replay(c, j)[0] == bool(won[i, j]), (kind, t, i, j)
                result["checked"].append([kind, t])
            block[t], entries[t] = {}, {}
            for key, scores in fixed_score(f, nets).items():
                record = outcomes(scores, won)
                record["lost"] = len(set(record["missed"]) - set(initial[key]["missed"]))
                entries[t][key] = {k: record.pop(k) for k in ("selected", "missed")}
                block[t][key] = record
            print(kind, t, {k: v["correct"] for k, v in block[t].items()})
        result["runs"][kind] = block
        logs[kind] = entries
    dump(out / "decisions.json.gz", logs)
    (out / "results.json").write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    run(args.output, Path(__file__).resolve().parent / "first")
