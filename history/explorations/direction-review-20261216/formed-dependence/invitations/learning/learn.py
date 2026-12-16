"""Fit the two pre-registered models and archive every decision."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
import torch
from torch import nn

from worlds import SPLITS, cut, generate, mul, replay

SEEDS = (7, 29, 71)
CHANNELS = "XLRK"
PROTOCOL = "6364547841c0f10b212ed2f0536341943d9e6f9b"


def trace_features(cases):
    """All length-four products. Each feature counts fixed points, divided by n."""
    p = np.asarray([c.local() for c in cases], dtype=np.int64)
    count, width, _, n = p.shape

    def square(m):
        return np.take_along_axis(m[:, :, None, :], m[:, None, :, :], axis=-1).reshape(
            len(m), -1, n)

    feats = []
    for chunk in np.array_split(p.reshape(-1, 4, n), count):
        words = square(square(chunk))
        feats.append((words == np.arange(n)).mean(axis=-1))
    return torch.from_numpy(np.stack(feats).reshape(count, width, 256))


class Walk(nn.Module):
    def __init__(self):
        super().__init__()
        self.logits = nn.Parameter(torch.randn(4, 4) * .02)

    def forward(self, features):
        weights = self.logits.softmax(1)
        joint = weights[0]
        for layer in weights[1:]:
            joint = torch.outer(joint, layer).flatten()
        return 24 * (features @ joint)

    def discrete(self):
        layers = self.logits.argmax(1).tolist()
        return "".join(CHANNELS[i] for i in layers), sum(i * 4**(3-t) for t, i in enumerate(layers))


def digest(data):
    return hashlib.sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


def prepare(spec):
    name = spec[0]
    cases, draws = generate(spec)
    outcomes = [[replay(c, i)[0] for i in range(len(c.ks))] for c in cases]
    bad = [i for i, row in enumerate(outcomes) if sum(row) != 1]
    if bad:
        raise RuntimeError(("not one winner", name, [(i, cases[i], outcomes[i]) for i in bad]))
    if name == "twins":
        for pos in range(0, len(cases), 2):
            a, b = cases[pos:pos+2]
            assert a.actions() == b.actions() and a.local() == b.local()
            assert cut(a, 0).here == cut(b, 0).here
            assert outcomes[pos] != outcomes[pos+1]
    info = {**draws, "digest": digest([c.key() for c in cases]), "n": len(cases),
            "width": len(cases[0].ks), "success_indices": [r.index(True) for r in outcomes]}
    return cases, trace_features(cases), torch.tensor(outcomes), info


def fit(kind, seed, features, won):
    torch.manual_seed(seed)
    if kind == "walk":
        model, lr = Walk(), .1
    else:
        model = nn.Sequential(nn.Linear(256, 32), nn.ReLU(), nn.Linear(32, 1), nn.Flatten(1))
        lr = .01
    opt = torch.optim.Adam(model.parameters(), lr=lr)
    for _ in range(400):
        opt.zero_grad()
        scores = model(features)
        logp = scores.log_softmax(1)
        loss = -logp.masked_fill(~won, -torch.inf).logsumexp(1).mean()
        assert torch.isfinite(loss)
        loss.backward()
        opt.step()
    model.eval()
    return model


def baseline(cases, name):
    rows = []
    for c in cases:
        if name == "equation":
            rows.append([int(mul(mul(l, r), k) == x) for x, l, r, k in c.local()])
        else:
            sign = 1 if name == "last" else -1
            rows.append([i * sign for i in range(len(c.ks))])
    return torch.tensor(rows)


def report(cases, scores, won):
    assert scores.shape == won.shape and torch.isfinite(scores).all()
    selected = scores.argmax(1).tolist()
    ties = (scores == scores.max(1, keepdim=True).values).sum(1) > 1
    count = erase = replace = 0
    missed = []
    for i, (c, pick) in enumerate(zip(cases, selected, strict=True)):
        success, _ = replay(c, pick)
        assert success == bool(won[i, pick])
        if not success:
            missed.append(i)
            continue
        count += 1
        erase += int(replay(c, None)[0])
        replace += int(replay(c, (pick + 1) % len(c.ks))[0])
    return {"correct": count, "ties": int(ties.sum()), "erased": erase,
            "replaced": replace, "selected": selected, "missed": missed}


def dump(path, data):
    with path.open("wb") as stream:
        with gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as zipped:
            zipped.write(json.dumps(data, sort_keys=True, separators=(",", ":"),
                                    allow_nan=False).encode())


def run(out):
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.set_default_dtype(torch.float64)
    torch.use_deterministic_algorithms(True)
    out.mkdir(parents=True, exist_ok=True)
    results = {"protocol": PROTOCOL, "python": sys.version.split()[0], "torch": str(torch.__version__),
               "numpy": np.__version__, "splits": {}, "models": {}}
    cases, feats, won, info = prepare(SPLITS[0])
    train_keys = {c.key() for c in cases}
    print("train", info["digest"], info["n"], flush=True)
    models, params, logs = {}, {}, {}
    for kind in ("walk", "mlp"):
        for seed in SEEDS:
            key = f"{kind}-{seed}"
            net = fit(kind, seed, feats, won)
            models[key] = net
            params[key] = {k: t.tolist() for k, t in net.state_dict().items()}
            if kind == "walk":
                word, index = net.discrete()
                results["models"][key] = {"word": word, "column": index}
            else:
                results["models"][key] = {"hidden": 32}
    dump(out / "weights.json.gz", params)
    for spec in SPLITS:
        name = spec[0]
        if name != "train":
            cases, feats, won, info = prepare(spec)
        dup = [i for i, c in enumerate(cases) if c.key() in train_keys] if name != "train" else []
        info["train_duplicates"] = dup
        logs[name] = {"success_indices": info.pop("success_indices"), "runs": {}}
        results["splits"][name] = {**info, "scores": {}}
        scores = {b: baseline(cases, b) for b in ("first", "last", "equation")}
        with torch.no_grad():
            for key, net in models.items():
                scores[key] = net(feats)
                if isinstance(net, Walk):
                    scores[key.replace("walk", "word")] = feats[:, :, net.discrete()[1]]
        print(name, len(cases), "duplicates", len(dup), flush=True)
        for key, value in scores.items():
            result = report(cases, value, won)
            if name == "twins":
                assert all(result["selected"][i] == result["selected"][i+1]
                           for i in range(0, len(cases), 2))
            if dup:
                result["distinct_correct"] = sum(i not in dup and i not in result["missed"]
                                                 for i in range(len(cases)))
            logs[name]["runs"][key] = {k: result.pop(k) for k in ("selected", "missed")}
            results["splits"][name]["scores"][key] = result
            print(f"{key:>10} {result['correct']:>3}/{len(cases)}, ties {result['ties']}, "
                  f"erased {result['erased']}, replaced {result['replaced']}", flush=True)
    dump(out / "decisions.json.gz", logs)
    (out / "results.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(results["models"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True, type=Path)
    run(parser.parse_args().output)
