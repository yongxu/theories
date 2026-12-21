"""Exp 3A - Norm x Residual: does abstraction erase an orthogonal nuisance?

Question (Pasted text section 2, REDISCOVERING-CONCEPTS #map row 2): a network
must classify digits (Phase 1) while an 8-dimensional nuisance v, independent
of the class and rotated into the input, carries no Phase-1 information.
After Phase 1 the trunk is frozen and a new head must (a) read v back and
(b) drive a shield decision s = [w.v > 0] under on-manifold interventions on v.

Known priors (not claimed as new): neural collapse discards within-class
variation in plain classifiers (Papyan, Han & Donoho 2020); invertible
residual networks keep all input information (Jacobsen et al. 2018, i-RevNet);
ResidualReadout.lean proves x + F(C(x)) keeps every difference in ker C.

The only informative comparison approved in #10/#11/#15 is F3A-2: does Pre-Norm
residual beat an unnormalised residual network?  F3A-1 (Post-Norm) and the
plain-MLP erasure check are reported as secondary.

Usage (from this directory, with the miniconda python that has torch):
  python3 -B run.py smoke      # 1 seed, timed
  python3 -B run.py dev        # lr selection on dev seeds
  python3 -B run.py freeze     # writes FREEZE-SPEC.json
  python3 -B run.py heldout    # scores held-out seeds once, writes results/
"""

from __future__ import annotations

import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(EXP_DIR.parent))

import json  # noqa: E402

import numpy as np  # noqa: E402

import common  # noqa: E402

torch = common.setup_torch(2)
import torch.nn as nn  # noqa: E402
import torch.nn.functional as Fn  # noqa: E402

PROTOCOL = {
    "id": "RR1-EXP3A-norm-residual-nuisance",
    "stratum": "author-built",
    "data": "sklearn load_digits, per-pixel standardized on fixed split (seed 0, 30% test)",
    "nuisance_dim": 8,
    "nuisance_scale": 1.0,
    "rotation_seed": 12345,
    "width": 96,
    "depths": [4, 8, 12],
    "archs": ["prenorm_res", "postnorm_res", "plain_normmlp", "unconstrained_res"],
    "epochs": 120,
    "batch": 64,
    "optimizer": "Adam",
    "lr_grid": [1e-3, 3e-4],
    "dev_seeds": [1, 2],
    "heldout_seeds": [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
    "probe": {"mlp_hidden": 64, "mlp_steps": 400, "mlp_lr": 3e-3, "ridge": 1e-3, "n_train_draws": 3},
    "primary_depth": 12,
    "thresholds": {
        "F3A2_acc_tie": 0.015,
        "F3A2_control_tie": 0.03,
        "F3A1_control_tie": 0.05,
        "plain_erasure_margin_r2": 0.20,
        "readable_r2": 0.85,
        "collateral_max": 0.05,
        "shield_err_max": 0.10,
        "acc1_min": 0.90,
        "wilcoxon_alpha": 0.05,
    },
    "verdict_rules": {
        "F3A2": "NARROWED (Norm adds no win over unnormalised residual) if at primary depth mean acc1(unc) >= mean acc1(pre) - F3A2_acc_tie AND mean shield(unc) >= mean shield(pre) - F3A2_control_tie; otherwise SUPPORTED only if the paired one-sided Wilcoxon on the failing metric gives p < alpha, else INCONCLUSIVE",
        "F3A1": "TIE recorded if mean shield(post) >= mean shield(pre) - F3A1_control_tie at primary depth",
        "plain_erasure": "CONFIRMED if mean R2_mlp(plain) <= mean R2_mlp(pre) - plain_erasure_margin_r2 at primary depth",
        "readable_not_controllable": "flag per arch/depth if mean R2_lin > readable_r2 but shield error > shield_err_max or collateral > collateral_max",
    },
}

CODE_FILES = [EXP_DIR / "run.py", EXP_DIR.parent / "common.py"]


# ----------------------------------------------------------------- data
def make_data():
    X, y, tr, te = common.load_digits_standardized()
    rng = np.random.default_rng(PROTOCOL["rotation_seed"])
    D = X.shape[1] + PROTOCOL["nuisance_dim"]
    Q, _ = np.linalg.qr(rng.standard_normal((D, D)))
    w_shield = rng.standard_normal(PROTOCOL["nuisance_dim"])
    w_shield /= np.linalg.norm(w_shield)
    return {
        "X": torch.tensor(X, dtype=torch.float32),
        "y": torch.tensor(y),
        "tr": torch.tensor(tr),
        "te": torch.tensor(te),
        "Q": torch.tensor(Q, dtype=torch.float32),
        "w_shield": torch.tensor(w_shield, dtype=torch.float32),
    }


def embed(data, u, v):
    return torch.cat([u, v], dim=1) @ data["Q"].T


def draw_v(n, gen):
    return PROTOCOL["nuisance_scale"] * torch.randn(n, PROTOCOL["nuisance_dim"], generator=gen)


# ----------------------------------------------------------------- models
class RMSNorm(nn.Module):
    def __init__(self, w, eps=1e-6):
        super().__init__()
        self.g = nn.Parameter(torch.ones(w))
        self.eps = eps

    def forward(self, h):
        return self.g * h * torch.rsqrt(h.pow(2).mean(-1, keepdim=True) + self.eps)


class Block(nn.Module):
    def __init__(self, w, arch):
        super().__init__()
        self.arch = arch
        self.f1 = nn.Linear(w, w)
        self.f2 = nn.Linear(w, w)
        self.norm = RMSNorm(w) if arch != "unconstrained_res" else None

    def F(self, h):
        return self.f2(Fn.gelu(self.f1(h)))

    def forward(self, h):
        a = self.arch
        if a == "prenorm_res":
            return h + self.F(self.norm(h))
        if a == "postnorm_res":
            return self.norm(h + self.F(h))
        if a == "plain_normmlp":
            return self.F(self.norm(h))
        if a == "unconstrained_res":
            return h + self.F(h)
        raise ValueError(a)


class Net(nn.Module):
    def __init__(self, d_in, w, depth, arch):
        super().__init__()
        self.inp = nn.Linear(d_in, w)
        self.blocks = nn.ModuleList([Block(w, arch) for _ in range(depth)])
        self.head = nn.Linear(w, 10)

    def trunk(self, x):
        h = self.inp(x)
        for b in self.blocks:
            h = b(h)
        return h

    def forward(self, x):
        return self.head(self.trunk(x))


# ----------------------------------------------------------------- train / eval
def train_phase1(data, arch, depth, lr, seed):
    torch.manual_seed(seed)
    gen = torch.Generator().manual_seed(seed * 7919 + 1)
    d_in = data["X"].shape[1] + PROTOCOL["nuisance_dim"]
    net = Net(d_in, PROTOCOL["width"], depth, arch)
    opt = torch.optim.Adam(net.parameters(), lr=lr)
    tr = data["tr"]
    n = len(tr)
    B = PROTOCOL["batch"]
    diverged = False
    for _ in range(PROTOCOL["epochs"]):
        perm = tr[torch.randperm(n, generator=gen)]
        for i in range(0, n, B):
            idx = perm[i : i + B]
            x = embed(data, data["X"][idx], draw_v(len(idx), gen))
            loss = Fn.cross_entropy(net(x), data["y"][idx])
            if not torch.isfinite(loss):
                diverged = True
                break
            opt.zero_grad()
            loss.backward()
            opt.step()
        if diverged:
            break
    return net, diverged


def r2_score(pred, target):
    ss_res = ((pred - target) ** 2).sum(0)
    ss_tot = ((target - target.mean(0)) ** 2).sum(0)
    return float((1 - ss_res / ss_tot).mean())


@torch.no_grad()
def features(net, x):
    return net.trunk(x)


def probe_metrics(net, data, seed):
    """Frozen trunk.  All probes see only (features, v) or (features, shield)."""
    P = PROTOCOL["probe"]
    gen = torch.Generator().manual_seed(seed * 104729 + 3)
    tr, te = data["tr"], data["te"]
    # training features: several fresh nuisance draws per training image
    Htr, Vtr = [], []
    for _ in range(P["n_train_draws"]):
        v = draw_v(len(tr), gen)
        Htr.append(features(net, embed(data, data["X"][tr], v)))
        Vtr.append(v)
    Htr = torch.cat(Htr)
    Vtr = torch.cat(Vtr)
    # test: original draw and an independent intervention draw (u held fixed)
    v_te = draw_v(len(te), gen)
    v_int = draw_v(len(te), gen)
    x_te = embed(data, data["X"][te], v_te)
    x_int = embed(data, data["X"][te], v_int)
    H_te = features(net, x_te)
    H_int = features(net, x_int)
    if not (torch.isfinite(Htr).all() and torch.isfinite(H_te).all()):
        return None
    mu, sd = Htr.mean(0), Htr.std(0) + 1e-6
    Z = lambda H: (H - mu) / sd  # noqa: E731

    # linear ridge probe for v
    A = torch.cat([Z(Htr), torch.ones(len(Htr), 1)], 1).double()
    W = torch.linalg.solve(A.T @ A + P["ridge"] * len(A) * torch.eye(A.shape[1], dtype=torch.float64), A.T @ Vtr.double())
    pred_lin = (torch.cat([Z(H_int), torch.ones(len(H_int), 1)], 1).double() @ W).float()
    r2_lin = r2_score(pred_lin, v_int)

    # MLP probe for v and MLP shield head (trained on training features only)
    s_tr = (Vtr @ data["w_shield"] > 0).float()
    s_int = (v_int @ data["w_shield"] > 0).float()
    torch.manual_seed(seed * 31 + 5)
    w = Htr.shape[1]
    mlp_v = nn.Sequential(nn.Linear(w, P["mlp_hidden"]), nn.GELU(), nn.Linear(P["mlp_hidden"], PROTOCOL["nuisance_dim"]))
    mlp_s = nn.Sequential(nn.Linear(w, P["mlp_hidden"]), nn.GELU(), nn.Linear(P["mlp_hidden"], 1))
    opt = torch.optim.Adam(list(mlp_v.parameters()) + list(mlp_s.parameters()), lr=P["mlp_lr"])
    Ztr = Z(Htr)
    for step in range(P["mlp_steps"]):
        idx = torch.randint(0, len(Ztr), (256,), generator=gen)
        loss = Fn.mse_loss(mlp_v(Ztr[idx]), Vtr[idx]) + Fn.binary_cross_entropy_with_logits(mlp_s(Ztr[idx]).squeeze(1), s_tr[idx])
        opt.zero_grad()
        loss.backward()
        opt.step()
    with torch.no_grad():
        r2_mlp = r2_score(mlp_v(Z(H_int)), v_int)
        shield_pred = (mlp_s(Z(H_int)).squeeze(1) > 0).float()
        shield_acc = float((shield_pred == s_int).float().mean())
        # Phase-1 digit head: accuracy and collateral flips under the v intervention
        logits_te = net.head(H_te)
        logits_int = net.head(H_int)
        y_te = data["y"][te]
        acc1 = float((logits_te.argmax(1) == y_te).float().mean())
        collateral = float((logits_te.argmax(1) != logits_int.argmax(1)).float().mean())
        # fraction of stream variance aligned with the nuisance (linear R2 is the summary)
    return {
        "acc1": acc1,
        "collateral_flip": collateral,
        "r2_lin": r2_lin,
        "r2_mlp": r2_mlp,
        "shield_acc": shield_acc,
    }


def run_one(data, arch, depth, lr, seed, with_init=True):
    out = {"arch": arch, "depth": depth, "lr": lr, "seed": seed}
    if with_init:
        torch.manual_seed(seed)
        d_in = data["X"].shape[1] + PROTOCOL["nuisance_dim"]
        init_net = Net(d_in, PROTOCOL["width"], depth, arch)
        m0 = probe_metrics(init_net, data, seed)
        out["init"] = {k: m0[k] for k in ("r2_lin", "r2_mlp", "shield_acc")} if m0 else None
    t = common.Timer()
    net, diverged = train_phase1(data, arch, depth, lr, seed)
    out["train_seconds"] = t.elapsed()
    out["diverged"] = diverged
    m = None if diverged else probe_metrics(net, data, seed)
    if m is None:
        out["diverged"] = True
        m = {"acc1": 0.1, "collateral_flip": float("nan"), "r2_lin": 0.0, "r2_mlp": 0.0, "shield_acc": 0.5}
    out.update(m)
    return out


# ----------------------------------------------------------------- modes
def mode_smoke():
    data = make_data()
    t = common.Timer()
    rows = []
    for arch in PROTOCOL["archs"]:
        r = run_one(data, arch, 12, 1e-3, seed=0)
        rows.append(r)
        print(json.dumps(r))
    total = t.elapsed()
    n_models = len(PROTOCOL["archs"]) * len(PROTOCOL["depths"]) * (len(PROTOCOL["dev_seeds"]) * len(PROTOCOL["lr_grid"]) + len(PROTOCOL["heldout_seeds"]))
    est = total / 4 * n_models * (8 / 12) * 1.1
    print(json.dumps({"smoke_seconds_depth12_4archs": total, "estimated_total_seconds": est, "n_models": n_models}))
    common.save_json(EXP_DIR / "results" / "smoke.json", {"rows": rows, "seconds": total, "estimate_total_seconds": est, "env": common.env_record()})


def mode_dev():
    data = make_data()
    rows = []
    for arch in PROTOCOL["archs"]:
        for depth in PROTOCOL["depths"]:
            for lr in PROTOCOL["lr_grid"]:
                for seed in PROTOCOL["dev_seeds"]:
                    r = run_one(data, arch, depth, lr, seed, with_init=False)
                    rows.append(r)
                    print(json.dumps({k: r[k] for k in ("arch", "depth", "lr", "seed", "acc1", "diverged", "train_seconds")}), flush=True)
    selection = {}
    for arch in PROTOCOL["archs"]:
        for depth in PROTOCOL["depths"]:
            best = max(
                PROTOCOL["lr_grid"],
                key=lambda lr: np.mean([r["acc1"] for r in rows if r["arch"] == arch and r["depth"] == depth and r["lr"] == lr]),
            )
            selection[f"{arch}@{depth}"] = best
    common.save_json(EXP_DIR / "results" / "dev.json", {"rows": rows, "selection": selection, "rule": "lr maximising mean dev Phase-1 accuracy only (no probe metric used)"})
    print(json.dumps(selection, indent=1))


def mode_freeze():
    dev = json.loads((EXP_DIR / "results" / "dev.json").read_text())
    common.write_freeze_spec(
        EXP_DIR,
        PROTOCOL,
        CODE_FILES,
        extra={"lr_selection": dev["selection"], "dev_json_sha256": common.sha256_file(EXP_DIR / "results" / "dev.json")},
    )
    print("frozen")


def summarize(rows):
    th = PROTOCOL["thresholds"]
    agg = {}
    for arch in PROTOCOL["archs"]:
        for depth in PROTOCOL["depths"]:
            rs = [r for r in rows if r["arch"] == arch and r["depth"] == depth]
            key = f"{arch}@{depth}"
            agg[key] = {
                m: float(np.nanmean([r[m] for r in rs]))
                for m in ("acc1", "collateral_flip", "r2_lin", "r2_mlp", "shield_acc", "train_seconds")
            }
            agg[key]["init_r2_mlp"] = float(np.nanmean([r["init"]["r2_mlp"] for r in rs if r.get("init")]))
            agg[key]["init_shield_acc"] = float(np.nanmean([r["init"]["shield_acc"] for r in rs if r.get("init")]))
            agg[key]["n_diverged"] = int(sum(r["diverged"] for r in rs))
            agg[key]["n"] = len(rs)
            a = agg[key]
            a["readable_not_controllable"] = bool(
                a["r2_lin"] > th["readable_r2"] and ((1 - a["shield_acc"]) > th["shield_err_max"] or a["collateral_flip"] > th["collateral_max"])
            )
    D = PROTOCOL["primary_depth"]

    def per_seed(arch, metric):
        rs = sorted([r for r in rows if r["arch"] == arch and r["depth"] == D], key=lambda r: r["seed"])
        return np.array([r[metric] for r in rs])

    pre_acc, unc_acc = per_seed("prenorm_res", "acc1"), per_seed("unconstrained_res", "acc1")
    pre_sh, unc_sh = per_seed("prenorm_res", "shield_acc"), per_seed("unconstrained_res", "shield_acc")
    acc_match = unc_acc.mean() >= pre_acc.mean() - th["F3A2_acc_tie"]
    ctl_match = unc_sh.mean() >= pre_sh.mean() - th["F3A2_control_tie"]
    p_acc = common.wilcoxon_one_sided(pre_acc, unc_acc)
    p_ctl = common.wilcoxon_one_sided(pre_sh, unc_sh)
    if acc_match and ctl_match:
        f3a2 = "NARROWED"
    else:
        failing_ps = ([p_acc] if not acc_match else []) + ([p_ctl] if not ctl_match else [])
        f3a2 = "SUPPORTED" if min(failing_ps) < th["wilcoxon_alpha"] else "INCONCLUSIVE"
    post_sh = per_seed("postnorm_res", "shield_acc")
    f3a1 = "TIE" if post_sh.mean() >= pre_sh.mean() - th["F3A1_control_tie"] else "PRENORM_BETTER"
    plain_r2 = agg[f"plain_normmlp@{D}"]["r2_mlp"]
    pre_r2 = agg[f"prenorm_res@{D}"]["r2_mlp"]
    erasure = "CONFIRMED" if plain_r2 <= pre_r2 - th["plain_erasure_margin_r2"] else "NOT_CONFIRMED"
    return agg, {
        "F3A2": {
            "verdict": f3a2,
            "acc1_pre": pre_acc.mean(), "acc1_unc": unc_acc.mean(),
            "shield_pre": pre_sh.mean(), "shield_unc": unc_sh.mean(),
            "acc_match": bool(acc_match), "control_match": bool(ctl_match),
            "wilcoxon_p_acc_pre_gt_unc": p_acc, "wilcoxon_p_shield_pre_gt_unc": p_ctl,
        },
        "F3A1": {"verdict": f3a1, "shield_post": post_sh.mean(), "shield_pre": pre_sh.mean()},
        "plain_erasure": {"verdict": erasure, "r2_mlp_plain": plain_r2, "r2_mlp_pre": pre_r2},
    }


def mode_heldout():
    common.check_freeze_spec(EXP_DIR, PROTOCOL, CODE_FILES)
    spec = json.loads((EXP_DIR / "FREEZE-SPEC.json").read_text())
    sel = spec["lr_selection"]
    data = make_data()
    t = common.Timer()
    rows = []
    for arch in PROTOCOL["archs"]:
        for depth in PROTOCOL["depths"]:
            lr = sel[f"{arch}@{depth}"]
            for seed in PROTOCOL["heldout_seeds"]:
                r = run_one(data, arch, depth, lr, seed)
                rows.append(r)
                print(json.dumps({k: r[k] for k in ("arch", "depth", "seed", "acc1", "r2_mlp", "shield_acc", "collateral_flip", "diverged")}), flush=True)
    agg, verdicts = summarize(rows)
    common.save_json(
        EXP_DIR / "results" / "heldout.json",
        {"rows": rows, "aggregate": agg, "verdicts": verdicts, "seconds": t.elapsed(), "freeze_spec_sha256": common.sha256_file(EXP_DIR / "FREEZE-SPEC.json"), "env": common.env_record()},
    )
    print(json.dumps(verdicts, indent=1, default=float))


if __name__ == "__main__":
    {"smoke": mode_smoke, "dev": mode_dev, "freeze": mode_freeze, "heldout": mode_heldout}[sys.argv[1]]()
