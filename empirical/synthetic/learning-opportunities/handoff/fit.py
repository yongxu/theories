"""Fresh training runs with matched trunks and per-step training accuracy."""
import argparse
import copy
import json
from pathlib import Path
import sys
import time

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"inward"))
from network import (END, FORK, P, WIDTH, initial, optimizer, questions, read_weights, require,
                     restore, setup, sha, snapshot, step, subset, write_json)
from score import ridge

SEEDS = range(615301, 615307)
SPEC = "c8e521d2faacc6c4b6657fb32bf000da7ae8f3784063862d17895b7f93d8a00e"
ARMS = ("teach", "stop", "never")


def checks():
    setup()
    require(sys.version_info[:3] == (3, 11, 2) and torch.__version__ == "2.11.0"
            and np.__version__ == "2.4.6", "training environment")
    require(sha(HERE/"PLAN.zh.md") == SPEC, "changed plan")
    orig = json.loads((HERE.parent/"fits/fit.json").read_text())
    for name, digest in orig["sources"].items():
        require(sha(HERE.parent/"inward"/name) == digest, "changed original", name)


def center(x):
    return x-x.mean(1, keepdims=True)


def fit_reader(x, labels):
    rows = x[:128]
    targets = labels[:128].astype(float)*2-1
    mu, bias = rows.mean(0), targets.mean()
    z = rows-mu
    beta = np.linalg.solve(z.T@z+np.eye(z.shape[1]), z.T@(targets-bias))
    return beta, float(bias-mu@beta)


@torch.no_grad()
def watch(model, dev, observed, i, fixed):
    model.eval()
    x, m, a = dev
    logits, aux, _ = model(x)
    feat = center(logits.double().numpy())
    y = a.numpy()
    beta, offset = fit_reader(feat, y)
    scores = feat @ beta + offset
    require(np.allclose(scores, ridge(feat, np.arange(128), y[:128])), "unequal reader")
    hit = [(logits.argmax(1)==m).numpy(), (aux.argmax(1)==a).numpy(), (scores>0)==y]
    if fixed is not None:
        hit.append(((feat @ fixed[0] + fixed[1])>0) == y)
    observed[str(i)] = [[int(x[:320].sum()), int(x[320:].sum())] for x in hit]
    return beta, offset


def segment(model, opt, train, dev, arm, start, end, fixed=None):
    observed = {}
    counts = []
    def capture(module, args, output):
        if module.training:
            counts.append(int((output.detach().argmax(1) == train[1]).sum()))
    # Only read logits already computed for the training step. No extra backward pass.
    handle = model.head.register_forward_hook(capture)
    try:
        for i in range(start, end+1):
            if i != start:
                model.train()
                step(model, opt, train, arm)
            if i%100 == 0:
                current = watch(model, dev, observed, i, fixed)
                if i > start:
                    require(counts[-100] == observed[str(i-100)][0][0], "step alignment", arm, i)
        counts.append(observed[str(end)][0][0])
        require(len(counts) == end-start+1, "tracking", arm)
    finally:
        handle.remove()
    return observed, np.array(counts, dtype=np.int16), current


def fit(seed, out):
    now = time.monotonic()
    order, model = initial(seed)
    never = copy.deepcopy(model)
    inputs = questions()
    train, dev = subset(inputs, order[:320]), subset(inputs, order[:400])
    opt = optimizer(model)
    store = {"order": order.numpy()}
    snapshot(model, store, "initial")
    observed = {}
    observed["shared"], store["steps.shared"], old = segment(model, opt, train, dev, "teach", 0, FORK)
    snapshot(model, store, "fork")
    for arm in ARMS:
        print(seed, arm, "after", round(time.monotonic()-now, 1), flush=True)
        if arm == "never":
            branch = never
            opt_b = optimizer(branch)
            start, fixed = 0, None
        else:
            branch, opt_b = copy.deepcopy((model, opt))
            start, fixed = FORK, old
            require(all(p is q and p in opt_b.state for p, q in
                        zip(branch.parameters(), opt_b.param_groups[0]["params"], strict=True)),
                    "optimizer split")
        history, store["steps."+arm], _ = segment(branch, opt_b, train, dev, arm, start, END, fixed)
        if fixed is not None:
            require(history[str(FORK)][:3] == observed["shared"][str(FORK)] and
                    history[str(FORK)][2] == history[str(FORK)][3], "split monitor", seed)
        observed[arm] = history
        snapshot(branch, store, arm)
    require(np.array_equal(store["initial.aux_head.weight"], store["never.aux_head.weight"]),
            "untrained head moved")
    weight_file = out/f"{seed}.npz"
    with weight_file.open("xb") as f:
        np.savez_compressed(f, **store)
    write_json(out/f"{seed}.json", dict(seed=seed, spec=SPEC, weights=sha(weight_file),
                                        columns=["main", "aux", "centered", "old_if_shared"],
                                        samples=["train", "monitor"], observations=observed))
    print(seed, "done", round(time.monotonic()-now, 1), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dest", type=Path)
    args = ap.parse_args()
    checks()
    args.dest.mkdir(parents=True, exist_ok=False)
    write_json(args.dest/"sources.json",
               {k: sha(HERE/k) for k in ("fit.py", "../inward/network.py", "../inward/score.py",
                                         "PLAN.zh.md")})
    for seed in SEEDS:
        fit(seed, args.dest)
