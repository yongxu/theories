"""Fit all registered branches. The 129 score-only rows never enter observe() or step()."""
from __future__ import annotations

import argparse
import copy
from pathlib import Path
import sys
import time

import numpy as np
import torch

from network import (END, FORK, HERE, SEEDS, SPEC, initial, optimizer, questions,
                     require, setup, sha, snapshot, step, subset, write_json)


@torch.no_grad()
def observe(model, train, monitor, fixed=None):
    model.eval()
    x, main, aux = (torch.cat(xs) for xs in zip(train, monitor))
    m, y, h = model(x)
    w = model.aux_head.weight if fixed is None else fixed
    if fixed is not None:
        y = h @ fixed.T
    require(bool(torch.isfinite(m).all() and torch.isfinite(y).all()), "non-finite output")
    record = {"head_norm": float(w.double().norm())}
    for key, part in [("train", slice(0, 320)), ("monitor", slice(320, None))]:
        record[key] = [int((m[part].argmax(1) == main[part]).sum()),
                       int((y[part].argmax(1) == aux[part]).sum())]
    return record


def segment(model, opt, train, monitor, arm, start, end, fixed=None):
    readings = {}
    for i in range(start, end + 1):
        if i != start:
            model.train()
            step(model, opt, train, arm)
        if i % 100 == 0:
            row = observe(model, train, monitor)
            if fixed is not None:
                row["park"] = observe(model, train, monitor, fixed)
            readings[str(i)] = row
    return readings


def fit(seed, out):
    print("start", seed, flush=True)
    now = time.monotonic()
    order, model = initial(seed)
    initial_model = copy.deepcopy(model)
    table = questions()
    train, monitor = subset(table, order[:320]), subset(table, order[320:400])
    states = {"order": order.numpy()}
    snapshot(model, states, "initial")
    opt = optimizer(model)
    history = {"shared": segment(model, opt, train, monitor, "teach", 0, FORK)}
    snapshot(model, states, "fork")
    frozen_head = model.aux_head.weight.detach().clone()
    for arm in ("teach", "teach_penalty", "stop", "stop_penalty", "never"):
        print(seed, arm, "start after", round(time.monotonic()-now, 2), "s", flush=True)
        if arm == "never":
            branch = initial_model
            branch_opt = optimizer(branch)
            start = 0
        else:
            branch, branch_opt = copy.deepcopy((model, opt))
            start = FORK
            require(all(x is y for x, y in zip(branch.parameters(),
                                                branch_opt.param_groups[0]["params"], strict=True)),
                    "disconnected optimizer")
        keep = frozen_head if arm == "stop" else None
        history[arm] = segment(branch, branch_opt, train, monitor, arm, start, END, keep)
        snapshot(branch, states, arm)
    # Park is the unchanged fork reader on the final main-only path.
    states["park.aux_head.weight"] = frozen_head.numpy().copy()
    require(np.array_equal(states["never.aux_head.weight"], states["initial.aux_head.weight"]),
            "never reader moved")
    wt = out / f"{seed}.npz"
    with wt.open("xb") as f:
        np.savez_compressed(f, **states)
    write_json(out / f"{seed}.json", {"seed": seed, "plan": SPEC, "history": history,
                                      "weights": sha(wt)})
    print("done", seed, round(time.monotonic()-now, 2), "s", flush=True)


def run(out):
    setup()
    require(sys.version_info[:3] == (3, 11, 2) and torch.__version__ == "2.11.0"
            and np.__version__ == "2.4.6", "training environment")
    out.mkdir(parents=True, exist_ok=False)
    manifest = {"python": sys.version.split()[0], "torch": torch.__version__, "numpy": np.__version__,
                "threads": [torch.get_num_threads(), torch.get_num_interop_threads()],
                "sources": {f: sha(HERE / f) for f in ["network.py", "train.py", "PLAN.zh.md"]}}
    write_json(out / "fit.json", manifest)
    for seed in SEEDS:
        fit(seed, out)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    run(ap.parse_args().out)
