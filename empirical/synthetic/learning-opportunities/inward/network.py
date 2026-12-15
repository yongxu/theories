"""CPU-only, two causal layers, two separate readers. No cloud imports or requests."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

HERE = Path(__file__).resolve().parent
P, WIDTH, FORK, END = 23, 48, 2000, 6000
SEEDS = tuple(range(615101, 615107))
SPEC = "752c23fa6a34504a9c142a33c978cfa00e1a4507f659a770950378733b244c3a"
COUPLED = "54c10e7c3309b87fbb838cfd9dfbb3e3740ad3834d71b4fd46a487d3ea74b0c3"
TERMINAL = ("teach", "teach_penalty", "stop", "stop_penalty", "park", "never")
TIMES = ("initial", "fork", *TERMINAL)


def require(truth, *details):
    if not truth:
        raise ValueError(details)


def sha(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()


def setup():
    require(sha(HERE / "PLAN.zh.md") == SPEC and sha(HERE.parent / "PLAN.zh.md") == COUPLED,
            "changed preregistration")
    torch.set_num_threads(1)
    if torch.get_num_interop_threads() != 1:
        torch.set_num_interop_threads(1)
    torch.backends.mha.set_fastpath_enabled(False)
    torch.use_deterministic_algorithms(True)


def write_json(path, data):
    with path.open("x", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)
        f.write("\n")


class Model(nn.Module):
    def __init__(self, p=P, width=WIDTH):
        super().__init__()
        self.tok_emb = nn.Embedding(p + 1, width)
        self.pos_emb = nn.Embedding(3, width)
        layer = nn.TransformerEncoderLayer(
            d_model=width, nhead=4, dim_feedforward=4 * width, dropout=0.,
            activation="gelu", batch_first=True, norm_first=True)
        self.blocks = nn.TransformerEncoder(layer, 2, enable_nested_tensor=False)
        self.ln_f = nn.LayerNorm(width)
        self.head = nn.Linear(width, p, bias=False)
        self.aux_head = nn.Linear(width, 2, bias=False)
        self.register_buffer("pos_idx", torch.arange(3).unsqueeze(0), persistent=False)
        self.register_buffer("mask", torch.triu(torch.ones(3, 3, dtype=torch.bool), 1),
                             persistent=False)

    def forward(self, x):
        h = self.tok_emb(x) + self.pos_emb(self.pos_idx)
        h = self.blocks(h, mask=self.mask)
        h = self.ln_f(h[:, -1, :])
        return self.head(h), self.aux_head(h), h


def questions(p=P):
    x = torch.tensor([(a, b, p) for a in range(p) for b in range(p)], dtype=torch.long)
    sums = x[:, 0] + x[:, 1]
    return x, sums % p, sums % 2


def initial(seed):
    torch.manual_seed(seed)
    order = torch.randperm(P * P)
    return order, Model()


def subset(table, rows):
    return tuple(x[rows] for x in table)


def optimizer(model):
    return torch.optim.AdamW(model.parameters(), lr=.002, betas=(.9, .98),
                             eps=1e-8, weight_decay=1., foreach=False)


def step(model, opt, batch, arm):
    x, main, aux = batch
    opt.zero_grad(set_to_none=True)
    m, y, _ = model(x)
    loss = F.cross_entropy(m, main)
    if arm in ("teach", "teach_penalty"):
        loss = loss + .5 * F.cross_entropy(y, aux)
    if arm in ("stop_penalty", "teach_penalty"):
        loss = loss + .05 * model.aux_head.weight.square().sum()
    elif arm == "stop":
        # No data gradient. AdamW's momentum and decay are intentionally still active.
        loss = loss + 0. * model.aux_head.weight.square().sum()
    elif arm not in ("teach", "never"):
        raise ValueError(arm)
    loss.backward()
    opt.step()


@torch.no_grad()
def snapshot(model, weights, name):
    for k, t in model.state_dict().items():
        if name in ("stop_penalty", "park") and k != "aux_head.weight":
            require(np.array_equal(t.numpy(), weights["stop." + k]), name, k)
            continue
        weights[name + "." + k] = t.numpy().copy()


def restore(weights, name):
    require(name in TIMES, name)
    model = Model()
    base = "stop" if name in ("park", "stop_penalty") else name
    values = {}
    for k in model.state_dict():
        prefix = name if k == "aux_head.weight" else base
        values[k] = torch.from_numpy(weights[prefix + "." + k])
    model.load_state_dict(values)
    return model.eval()


def read_weights(path, seed):
    with np.load(path, allow_pickle=False) as z:
        weights = {k: z[k] for k in z.files}
    expected, model = initial(seed)
    require(np.array_equal(weights["order"], expected.numpy()), "split", seed)
    for k, value in model.state_dict().items():
        require(np.array_equal(weights["initial." + k], value.numpy()), "initial", seed, k)
    require(all(np.isfinite(v).all() for v in weights.values()), "nan/inf", seed)
    return weights
