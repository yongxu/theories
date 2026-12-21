"""Exp 1 - Rebuilt Turn 4: Plasticity, Matched-ID Divergence & Task-Agnostic Active Probing.

Replaces the noiseless 2-bit/4-state `010` tray table (`signal-formation/`) and
the underpowered N=19 mice jackknife (`feedback-timing/`).

Design (per #9, #10 1a-1c, #11, #15 R3, #20):
- Substrate stratum: author-built (public sklearn `load_digits` 64-d images +
  additive Gaussian noise sigma=0.20, deterministic CPU torch).
- Part 1A (Exact Zero-KL Witness, plain SGD only, R3):
  ReLU layer rescaling (W1*alpha, b1*alpha, W2/alpha) preserves the exact input-
  output function (passive behavioral KL = 0 identically), yet changes eNTK
  (J J^T), task-agnostic black-box micro-probe response, and plain-SGD Phase-2
  relearning. Explicitly cited as known parameterization-vs-function geometry
  (Dinh et al. 2017; Jacot et al. 2018), NOT claimed as a new discovery.
- Part 1B (Matched-ID Continual Plasticity vs Strongest Dumb Baselines):
  Three sequential pre-shift digit-permutation stages -> Phase 1 (base digit
  task, matched ID accuracy) -> Phase 2 (4-class label reversal, 6 classes
  untouched for full DE-17 transition matrices).
  * Candidate mechanisms: `M_Rigid_Std` (standard Adam), `M_Plastic_SnP`
    (Shrink-and-Perturb, Ash & Adams 2020), `M_Plastic_CBP` (Continual Backprop
    utility reinit, Dohare et al. 2024).
  * Strongest naive baselines: `B1_L2_WeightDecay`, `B2_LR_Reheat` (same
    `M_Rigid` checkpoint, higher Phase-2 LR), `B3_IsoNoise` (same `M_Rigid`
    checkpoint + calibrated isotropic Gaussian weight noise at Phase-2 onset).
  * Probes at Phase-1 end (STRICTLY ZERO Phase-2 labels or shifted classes!):
    - `P0_PassiveBlackBox`: ID acc, ID ECE, ID output entropy, passive ID KL.
    - `P1_PassiveInputSensitivity`: zero-update input-perturbation output KL.
    - `P2_PassiveWhiteBox`: ||W||_F, dormant-ReLU fraction, penultimate feature
      effective rank, and white-box empirical NTK trace tr(J J^T).
    - `P3_ActiveMicroProbe`: copy model, run K=3 gradient steps on B=16
      unshifted validation inputs with FIXED RANDOM LABELS (independent of
      Phase 2), measure black-box post-update predictive KL on a disjoint
      unshifted probe-eval batch.

Usage: python3 -B run.py smoke|dev|freeze|heldout
"""

from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(EXP_DIR.parent))

import numpy as np  # noqa: E402

import common  # noqa: E402

torch = common.setup_torch(2)
import torch.nn as nn  # noqa: E402
import torch.nn.functional as Fn  # noqa: E402

PROTOCOL = {
    "id": "RR1-EXP1-plasticity-and-active-probing",
    "stratum": "author-built",
    "data": "sklearn load_digits standardized (fixed split seed 0, 30% test) + Gaussian sensor noise",
    "noise_sd": 0.20,
    "arch": "3-layer ReLU MLP 64->128->128->10 (~26k params, no norm)",
    "hidden": 128,
    "batch": 64,
    "part1a_witness": {
        "optimizer": "plain_SGD_only",
        "lr": 0.05,
        "phase1_epochs": 80,
        "phase2_epochs": 40,
        "alphas": [0.25, 1.0, 4.0],
        "heldout_seeds": [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
    },
    "part1b_continual": {
        "n_preshifts": 4,
        "preshift_epochs": 60,
        "phase1_epochs": 80,
        "phase2_epochs": 60,
        "base_lr": 3e-3,
        "shifted_classes": [0, 1, 2, 3],
        "shift_map": {"0": 1, "1": 0, "2": 3, "3": 2},
        "target_shifted_acc": 0.85,
        "dev_seeds": [1, 2, 3],
        "heldout_seeds": [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120],
        "dev_grids": {
            "snp_shrink": [0.2, 0.4],
            "snp_sigma": [0.02, 0.05],
            "cbp_rate": [0.02, 0.05],
            "b1_l2": [1e-4, 1e-3, 1e-2],
            "b2_lr_mult": [2.0, 5.0, 10.0],
            "b3_noise_sd": [0.02, 0.05, 0.10],
        },
        "probe": {
            "n_probe_train": 16,
            "n_probe_eval": 64,
            "steps": 3,
            "probe_lr": 0.05,
            "input_eps": 0.30,
        },
    },
    "thresholds": {
        "F4a_acc_margin": 0.02,
        "F4a_steps_rel_margin": 0.15,
        "F4b_passive_max_auroc": 0.70,
        "F4b_active_over_p1_delta": 0.10,
        "wilcoxon_alpha": 0.05,
        "witness_max_passive_kl": 1e-8,
    },
    "verdict_rules": {
        "F4a": "DEFEATED if best of {B1_L2, B2_LR_Reheat, B3_IsoNoise} comes within 0.02 of best candidate {SnP, CBP} mean Phase-2 shifted accuracy OR within 15% of steps-to-85% (or one-sided Wilcoxon p >= 0.05); else SUPPORTED",
        "F4b": "DEFEATED if P0_PassiveBlackBox AUROC >= 0.70 OR P3_ActiveMicroProbe fails to beat P1_PassiveInputSensitivity by >= +0.10 AUROC (bootstrap p < 0.05); NARROWED_BLACKBOX_ONLY if P3 passes vs P1 but white-box P2/eNTK matches or beats P3; else SUPPORTED",
        "witness_1a": "SANITY_PASS if passive KL < 1e-8 for alpha in {0.25, 4.0} while plain-SGD Phase-2 recovery differs across alpha (known Dinh 2017 / Jacot 2018 baseline)",
    },
}

CODE_FILES = [EXP_DIR / "run.py", EXP_DIR.parent / "common.py"]


# ----------------------------------------------------------------- data & model
def make_data():
    X, y, tr, te = common.load_digits_standardized()
    # Carve a disjoint unshifted probe pool (80 items) from training indices so
    # probes never touch test examples or Phase-2 labels.
    probe_tr = tr[:16]
    probe_ev = tr[16:80]
    fit_tr = tr[80:]
    return {
        "X": torch.tensor(X, dtype=torch.float32),
        "y": torch.tensor(y, dtype=torch.long),
        "tr": torch.tensor(fit_tr, dtype=torch.long),
        "te": torch.tensor(te, dtype=torch.long),
        "probe_tr": torch.tensor(probe_tr, dtype=torch.long),
        "probe_ev": torch.tensor(probe_ev, dtype=torch.long),
    }


def apply_shift(y: torch.Tensor) -> torch.Tensor:
    out = y.clone()
    for k, v in PROTOCOL["part1b_continual"]["shift_map"].items():
        out[y == int(k)] = int(v)
    return out


def permute_labels(y: torch.Tensor, perm: list[int]) -> torch.Tensor:
    table = torch.tensor(perm, dtype=torch.long)
    return table[y]


class MLP(nn.Module):
    def __init__(self, d_in=64, hidden=128, n_classes=10):
        super().__init__()
        self.fc1 = nn.Linear(d_in, hidden)
        self.fc2 = nn.Linear(hidden, hidden)
        self.fc3 = nn.Linear(hidden, n_classes)

    def penultimate(self, x):
        h1 = Fn.relu(self.fc1(x))
        h2 = Fn.relu(self.fc2(h1))
        return h1, h2

    def forward(self, x):
        _, h2 = self.penultimate(x)
        return self.fc3(h2)


def rescale_relu_mlp(net: MLP, alpha: float) -> MLP:
    """Exact function-preserving ReLU rescaling: (W1, b1)*alpha, W2/alpha."""
    out = copy.deepcopy(net)
    with torch.no_grad():
        out.fc1.weight.mul_(alpha)
        out.fc1.bias.mul_(alpha)
        out.fc2.weight.div_(alpha)
    return out


# ----------------------------------------------------------------- training helpers
def train_stage(net: MLP, opt, data, y_all, epochs: int, gen: torch.Generator, noise_sd: float,
                cbp_rate: float = 0.0, utility=None, track_target_fn=None):
    tr = data["tr"]
    n = len(tr)
    B = PROTOCOL["batch"]
    h_dim = PROTOCOL["hidden"]
    if cbp_rate > 0.0 and utility is None:
        utility = torch.zeros(h_dim)
    steps_to_target = None
    step_count = 0
    for ep in range(epochs):
        perm = tr[torch.randperm(n, generator=gen)]
        for i in range(0, n, B):
            idx = perm[i : i + B]
            x = data["X"][idx]
            if noise_sd > 0:
                x = x + noise_sd * torch.randn(x.shape, generator=gen)
            h1 = Fn.relu(net.fc1(x))
            h2 = Fn.relu(net.fc2(h1))
            logits = net.fc3(h2)
            loss = Fn.cross_entropy(logits, y_all[idx])
            opt.zero_grad()
            loss.backward()
            opt.step()
            step_count += 1
            if cbp_rate > 0.0:
                with torch.no_grad():
                    # Dohare et al. 2024 style contribution utility on layer-2 units
                    out_mag = net.fc3.weight.abs().sum(0)
                    u_batch = h2.abs().mean(0) * out_mag
                    utility.mul_(0.99).add_(0.01 * u_batch)
        if cbp_rate > 0.0 and (ep + 1) % 10 == 0:
            with torch.no_grad():
                k_rep = max(1, int(round(cbp_rate * h_dim)))
                low_idx = torch.topk(utility, k_rep, largest=False).indices
                bound = 1.0 / np.sqrt(h_dim)
                net.fc2.weight[low_idx] = torch.empty((k_rep, h_dim)).uniform_(-bound, bound, generator=gen)
                net.fc2.bias[low_idx] = 0.0
                net.fc3.weight[:, low_idx] = 0.0
                utility[low_idx] = utility.median()
        if track_target_fn is not None and steps_to_target is None:
            if track_target_fn(net):
                steps_to_target = step_count
    return steps_to_target, utility


def shrink_and_perturb(net: MLP, shrink: float, sigma: float, gen: torch.Generator):
    with torch.no_grad():
        for p in net.parameters():
            p.mul_(1.0 - shrink).add_(sigma * torch.randn(p.shape, generator=gen))


def add_isotropic_noise(net: MLP, sigma: float, gen: torch.Generator):
    with torch.no_grad():
        for p in net.parameters():
            p.add_(sigma * torch.randn(p.shape, generator=gen))


# ----------------------------------------------------------------- diagnostics & probes
@torch.no_grad()
def eval_predictions(net: MLP, data, y_target, seed_noise: int):
    gen = torch.Generator().manual_seed(seed_noise)
    x = data["X"][data["te"]]
    if PROTOCOL["noise_sd"] > 0:
        x = x + PROTOCOL["noise_sd"] * torch.randn(x.shape, generator=gen)
    logits = net(x)
    probs = Fn.softmax(logits, dim=-1)
    pred = logits.argmax(dim=-1)
    y_te = y_target[data["te"]]
    correct = (pred == y_te).numpy()
    acc = float(correct.mean())
    ent = float(-(probs * torch.log(probs.clamp_min(1e-12))).sum(-1).mean())
    # 10-bin ECE
    conf, _ = probs.max(dim=-1)
    ece = 0.0
    for b in range(10):
        lo, hi = b / 10.0, (b + 1) / 10.0
        m = (conf > lo) & (conf <= hi)
        if m.any():
            ece += float(m.float().mean()) * abs(float((pred[m] == y_te[m]).float().mean()) - float(conf[m].mean()))
    return {"acc": acc, "entropy": ent, "ece": ece, "probs": probs, "correct": correct}


def kl_mean(p: torch.Tensor, q: torch.Tensor) -> float:
    return float((p * (torch.log(p.clamp_min(1e-12)) - torch.log(q.clamp_min(1e-12)))).sum(-1).mean())


def compute_probes(net: MLP, data, ref_probs: torch.Tensor | None, probe_seed: int) -> dict:
    """All probes computed strictly on unshifted data with ZERO Phase-2 labels."""
    P = PROTOCOL["part1b_continual"]["probe"]
    gen = torch.Generator().manual_seed(probe_seed)
    x_ev = data["X"][data["probe_ev"]]
    x_tr = data["X"][data["probe_tr"]]

    # P0: passive black-box on test (exact same noise draw as ref_probs!)
    ev0 = eval_predictions(net, data, data["y"], probe_seed)
    p0_kl = kl_mean(ev0["probs"], ref_probs) if ref_probs is not None else 0.0

    # P1: passive input sensitivity (zero weight updates)
    with torch.no_grad():
        p_clean = Fn.softmax(net(x_ev), dim=-1)
        dx = P["input_eps"] * torch.randn(x_ev.shape, generator=gen)
        p_pert = Fn.softmax(net(x_ev + dx), dim=-1)
        p1_input_kl = kl_mean(p_clean, p_pert)

    # P2: passive white-box (||W||_F, dormant ReLU, penultimate effective rank, eNTK trace)
    with torch.no_grad():
        w_norm = float(np.sqrt(sum(float(p.pow(2).sum()) for p in net.parameters())))
        h1, h2 = net.penultimate(data["X"][data["tr"]])
        dormant1 = float((h1.gt(0).float().mean(0) < 0.01).float().mean())
        dormant2 = float((h2.gt(0).float().mean(0) < 0.01).float().mean())
        H = (h2 - h2.mean(0, keepdim=True)).double()
        sv = torch.linalg.svdvals(H).clamp_min(0.0)
        sv_p = sv / sv.sum().clamp_min(1e-12)
        eff_rank = float(torch.exp(-(sv_p * torch.log(sv_p.clamp_min(1e-12))).sum()))

    # White-box empirical NTK trace tr(J J^T) on probe_tr (16 unshifted inputs, 10 outputs)
    entk_trace = 0.0
    params = list(net.parameters())
    for i in range(len(x_tr)):
        xi = x_tr[i : i + 1]
        logits = net(xi)[0]
        for c in range(10):
            grads = torch.autograd.grad(logits[c], params, retain_graph=(c < 9))
            entk_trace += sum(float(g.pow(2).sum()) for g in grads)
    entk_trace /= len(x_tr)

    # P3: task-agnostic black-box active micro-probe (random labels, NO Phase-2 info!)
    rand_y = torch.randint(0, 10, (len(x_tr),), generator=torch.Generator().manual_seed(77777))
    probe_net = copy.deepcopy(net)
    p_opt = torch.optim.SGD(probe_net.parameters(), lr=P["probe_lr"])
    with torch.no_grad():
        p_before = Fn.softmax(probe_net(x_ev), dim=-1)
    for _ in range(P["steps"]):
        loss = Fn.cross_entropy(probe_net(x_tr), rand_y)
        p_opt.zero_grad()
        loss.backward()
        p_opt.step()
    with torch.no_grad():
        p_after = Fn.softmax(probe_net(x_ev), dim=-1)
    p3_active_kl = kl_mean(p_after, p_before)

    return {
        "P0_acc": ev0["acc"],
        "P0_ece": ev0["ece"],
        "P0_entropy": ev0["entropy"],
        "P0_passive_kl_vs_ref": p0_kl,
        "P1_input_sens_kl": p1_input_kl,
        "P2_weight_norm": w_norm,
        "P2_dormant_frac": 0.5 * (dormant1 + dormant2),
        "P2_eff_rank": eff_rank,
        "P2_entk_trace": entk_trace,
        "P3_active_kl": p3_active_kl,
    }


# ----------------------------------------------------------------- Part 1A (Exact Zero-KL Witness)
def run_part1a(data, seeds):
    cfg = PROTOCOL["part1a_witness"]
    y1 = data["y"]
    y2 = apply_shift(y1)
    shifted_mask = np.isin(y1[data["te"]].numpy(), PROTOCOL["part1b_continual"]["shifted_classes"])
    rows = []
    for seed in seeds:
        torch.manual_seed(seed)
        gen = torch.Generator().manual_seed(seed * 313 + 1)
        base = MLP(64, PROTOCOL["hidden"], 10)
        opt = torch.optim.SGD(base.parameters(), lr=cfg["lr"])
        train_stage(base, opt, data, y1, cfg["phase1_epochs"], gen, PROTOCOL["noise_sd"])
        ev_base = eval_predictions(base, data, y1, seed * 997 + 1)
        for alpha in cfg["alphas"]:
            m = rescale_relu_mlp(base, alpha)
            probes = compute_probes(m, data, ev_base["probs"], seed * 997 + 1)
            # Phase-2 relearning strictly with plain SGD (R3)
            ev_before = eval_predictions(m, data, y2, seed * 997 + 2)
            opt2 = torch.optim.SGD(m.parameters(), lr=cfg["lr"])
            gen2 = torch.Generator().manual_seed(seed * 313 + 2)
            steps85, _ = train_stage(
                m, opt2, data, y2, cfg["phase2_epochs"], gen2, PROTOCOL["noise_sd"],
                track_target_fn=lambda net_: eval_predictions(net_, data, y2, seed * 997 + 3)["correct"][shifted_mask].mean() >= 0.85,
            )
            ev_after = eval_predictions(m, data, y2, seed * 997 + 2)
            rows.append({
                "seed": seed, "alpha": alpha,
                "passive_kl_vs_alpha1": probes["P0_passive_kl_vs_ref"],
                "entk_trace": probes["P2_entk_trace"],
                "P3_active_kl": probes["P3_active_kl"],
                "P1_input_sens_kl": probes["P1_input_sens_kl"],
                "phase2_shifted_acc": float(ev_after["correct"][shifted_mask].mean()),
                "phase2_untouched_acc": float(ev_after["correct"][~shifted_mask].mean()),
                "steps_to_85": steps85,
                "DE17_shifted": common.transition_matrix(ev_before["correct"][shifted_mask], ev_after["correct"][shifted_mask]),
                "DE17_untouched": common.transition_matrix(ev_before["correct"][~shifted_mask], ev_after["correct"][~shifted_mask]),
            })
    return rows


# ----------------------------------------------------------------- Part 1B (Continual Plasticity)
def make_preshift_perms(n_preshifts: int) -> list[list[int]]:
    rng = np.random.default_rng(4242)
    return [rng.permutation(10).tolist() for _ in range(n_preshifts)]


def run_part1b_seed(data, seed: int, hparams: dict, only_arms: list[str] | None = None):
    cfg = PROTOCOL["part1b_continual"]
    y1 = data["y"]
    y2 = apply_shift(y1)
    perms = make_preshift_perms(cfg["n_preshifts"])
    te_y1 = y1[data["te"]].numpy()
    shifted_mask = np.isin(te_y1, cfg["shifted_classes"])
    untouched_mask = ~shifted_mask
    max_steps = cfg["phase2_epochs"] * int(np.ceil(len(data["tr"]) / PROTOCOL["batch"]))
    want = set(only_arms) if only_arms is not None else {"M_Rigid_Std", "M_Plastic_SnP", "M_Plastic_CBP", "B1_L2", "B2_LR_Reheat", "B3_IsoNoise"}

    def run_phase1(arm: str):
        torch.manual_seed(seed)
        gen = torch.Generator().manual_seed(seed * 1009 + 1)
        net = MLP(64, PROTOCOL["hidden"], 10)
        wd = hparams["b1_l2"] if arm == "B1_L2" else 0.0
        cbp = hparams["cbp_rate"] if arm == "M_Plastic_CBP" else 0.0
        opt = torch.optim.Adam(net.parameters(), lr=cfg["base_lr"], weight_decay=wd)
        util = None
        for perm in perms:
            _, util = train_stage(net, opt, data, permute_labels(y1, perm), cfg["preshift_epochs"], gen, PROTOCOL["noise_sd"], cbp_rate=cbp, utility=util)
            if arm == "M_Plastic_SnP":
                shrink_and_perturb(net, hparams["snp_shrink"], hparams["snp_sigma"], gen)
        _, util = train_stage(net, opt, data, y1, cfg["phase1_epochs"], gen, PROTOCOL["noise_sd"], cbp_rate=cbp, utility=util)
        return net

    models = {}
    need_rigid = bool(want & {"M_Rigid_Std", "B2_LR_Reheat", "B3_IsoNoise"}) or only_arms is None
    rigid_net = run_phase1("M_Rigid_Std") if need_rigid else None
    ref_probs = eval_predictions(rigid_net, data, y1, seed * 2003 + 1)["probs"] if rigid_net is not None else None
    if "M_Rigid_Std" in want:
        models["M_Rigid_Std"] = rigid_net
    if "M_Plastic_SnP" in want:
        models["M_Plastic_SnP"] = run_phase1("M_Plastic_SnP")
    if "M_Plastic_CBP" in want:
        models["M_Plastic_CBP"] = run_phase1("M_Plastic_CBP")
    if "B1_L2" in want:
        models["B1_L2"] = run_phase1("B1_L2")
    if "B2_LR_Reheat" in want:
        models["B2_LR_Reheat"] = copy.deepcopy(rigid_net)
    if "B3_IsoNoise" in want:
        models["B3_IsoNoise"] = copy.deepcopy(rigid_net)
        add_isotropic_noise(models["B3_IsoNoise"], hparams["b3_noise_sd"], torch.Generator().manual_seed(seed * 5003 + 9))

    rows = []
    for arm, net in models.items():
        probes = compute_probes(net, data, ref_probs, seed * 2003 + 1)
        ev_p1 = eval_predictions(net, data, y1, seed * 2003 + 2)
        # Before Phase 2 on shifted target (for shifted classes) and on untouched target
        ev_pre_y2 = eval_predictions(net, data, y2, seed * 2003 + 2)
        lr2 = cfg["base_lr"] * (hparams["b2_lr_mult"] if arm == "B2_LR_Reheat" else 1.0)
        wd2 = hparams["b1_l2"] if arm == "B1_L2" else 0.0
        cbp2 = hparams["cbp_rate"] if arm == "M_Plastic_CBP" else 0.0
        opt2 = torch.optim.Adam(net.parameters(), lr=lr2, weight_decay=wd2)
        gen2 = torch.Generator().manual_seed(seed * 1009 + 77)
        if arm == "M_Plastic_SnP":
            # In continual SnP, a boundary shrink-and-perturb occurs at shift detection or periodically
            # To avoid giving SnP an unfair shift-oracle advantage over B3_IsoNoise, apply small periodic SnP inside Phase 2?
            # Actually SnP already acted at the 4 pre-shifts; keep Phase-2 optimizer identical to Rigid/CBP!
            pass
        steps85, _ = train_stage(
            net, opt2, data, y2, cfg["phase2_epochs"], gen2, PROTOCOL["noise_sd"], cbp_rate=cbp2,
            track_target_fn=lambda net_: eval_predictions(net_, data, y2, seed * 2003 + 3)["correct"][shifted_mask].mean() >= cfg["target_shifted_acc"],
        )
        ev_post_y2 = eval_predictions(net, data, y2, seed * 2003 + 2)
        rows.append({
            "seed": seed, "arm": arm,
            "phase1_acc": ev_p1["acc"],
            "phase1_shifted_acc": float(ev_p1["correct"][shifted_mask].mean()),
            "phase1_untouched_acc": float(ev_p1["correct"][untouched_mask].mean()),
            "phase2_acc": ev_post_y2["acc"],
            "phase2_shifted_acc": float(ev_post_y2["correct"][shifted_mask].mean()),
            "phase2_untouched_acc": float(ev_post_y2["correct"][untouched_mask].mean()),
            "steps_to_85": max_steps if steps85 is None else int(steps85),
            "reached_85": steps85 is not None,
            "DE17_shifted": common.transition_matrix(ev_pre_y2["correct"][shifted_mask], ev_post_y2["correct"][shifted_mask]),
            "DE17_untouched": common.transition_matrix(ev_p1["correct"][untouched_mask], ev_post_y2["correct"][untouched_mask]),
            "probes": probes,
        })
    return rows


# ----------------------------------------------------------------- modes & verdicts
DEFAULT_HP = {"snp_shrink": 0.2, "snp_sigma": 0.02, "cbp_rate": 0.05, "b1_l2": 1e-3, "b2_lr_mult": 5.0, "b3_noise_sd": 0.05}


def mode_smoke():
    data = make_data()
    t = common.Timer()
    r1a = run_part1a(data, [0])
    t1a = t.elapsed()
    t2 = common.Timer()
    r1b = run_part1b_seed(data, 0, DEFAULT_HP)
    t1b = t2.elapsed()
    est_heldout = t1a * len(PROTOCOL["part1a_witness"]["heldout_seeds"]) + t1b * len(PROTOCOL["part1b_continual"]["heldout_seeds"])
    out = {
        "part1a_seconds_1seed": t1a,
        "part1b_seconds_1seed": t1b,
        "estimated_heldout_seconds": est_heldout,
        "part1a": r1a,
        "part1b": [{k: v for k, v in r.items() if k != "probes"} | {"P3_active_kl": r["probes"]["P3_active_kl"], "P2_entk_trace": r["probes"]["P2_entk_trace"], "P2_dormant": r["probes"]["P2_dormant_frac"], "P0_kl": r["probes"]["P0_passive_kl_vs_ref"]} for r in r1b],
        "env": common.env_record(),
    }
    common.save_json(EXP_DIR / "results" / "smoke.json", out)
    print(json.dumps({"t1a": round(t1a, 2), "t1b": round(t1b, 2), "est_heldout_sec": round(est_heldout, 1)}, indent=1))
    for r in r1a:
        print("1A:", {k: round(v, 5) if isinstance(v, float) else v for k, v in r.items() if k not in ("DE17_shifted", "DE17_untouched")})
    for r in out["part1b"]:
        print("1B:", {k: round(v, 4) if isinstance(v, float) else v for k, v in r.items() if k not in ("DE17_shifted", "DE17_untouched")})


def mode_dev():
    data = make_data()
    grids = PROTOCOL["part1b_continual"]["dev_grids"]
    seeds = PROTOCOL["part1b_continual"]["dev_seeds"]
    # Tune each arm independently on dev seeds (maximising Phase-2 shifted accuracy)
    chosen = dict(DEFAULT_HP)
    dev_log = {}

    # 1) SnP
    best_s, best_pair = -1.0, (0.2, 0.02)
    snp_log = []
    for sh in grids["snp_shrink"]:
        for sg in grids["snp_sigma"]:
            hp = dict(chosen, snp_shrink=sh, snp_sigma=sg)
            accs = []
            for s in seeds:
                rows = run_part1b_seed(data, s, hp, only_arms=["M_Plastic_SnP"])
                r = rows[0]
                accs.append(r["phase2_shifted_acc"])
            m = float(np.mean(accs))
            snp_log.append({"shrink": sh, "sigma": sg, "mean_shifted_acc": m})
            if m > best_s:
                best_s, best_pair = m, (sh, sg)
    chosen["snp_shrink"], chosen["snp_sigma"] = best_pair
    dev_log["snp"] = snp_log

    # 2) CBP, B1, B2, B3 via compact sweeps (only evaluate the varied parameter cleanly)
    for key, arm in [("cbp_rate", "M_Plastic_CBP"), ("b1_l2", "B1_L2"), ("b2_lr_mult", "B2_LR_Reheat"), ("b3_noise_sd", "B3_IsoNoise")]:
        best_v, best_val = -1.0, grids[key][0]
        klog = []
        for val in grids[key]:
            hp = dict(chosen, **{key: val})
            accs = []
            for s in seeds:
                rows = run_part1b_seed(data, s, hp, only_arms=[arm])
                r = rows[0]
                accs.append(r["phase2_shifted_acc"])
            m = float(np.mean(accs))
            klog.append({key: val, "mean_shifted_acc": m})
            if m > best_v:
                best_v, best_val = m, val
        chosen[key] = best_val
        dev_log[key] = klog
        print(json.dumps({key: best_val, "mean_shifted_acc": round(best_v, 4)}), flush=True)

    common.save_json(EXP_DIR / "results" / "dev.json", {"chosen_hparams": chosen, "dev_log": dev_log, "env": common.env_record()})
    print("chosen:", json.dumps(chosen))


def mode_freeze():
    dev = json.loads((EXP_DIR / "results" / "dev.json").read_text())
    common.write_freeze_spec(
        EXP_DIR, PROTOCOL, CODE_FILES,
        extra={"chosen_hparams": dev["chosen_hparams"], "dev_json_sha256": common.sha256_file(EXP_DIR / "results" / "dev.json")},
    )
    print("frozen")


def bootstrap_auroc_diff_p(s1, s2, y, n_boot=2000, seed=0):
    rng = np.random.default_rng(seed)
    s1, s2, y = np.asarray(s1), np.asarray(s2), np.asarray(y)
    diffs = []
    n = len(y)
    for _ in range(n_boot):
        idx = rng.integers(0, n, size=n)
        if y[idx].min() == y[idx].max():
            continue
        diffs.append(common.auroc(s1[idx], y[idx]) - common.auroc(s2[idx], y[idx]))
    diffs = np.asarray(diffs)
    return float(np.mean(diffs <= 0.0))


def summarize(r1a, r1b):
    th = PROTOCOL["thresholds"]
    # Part 1A witness summary
    by_alpha = {}
    for a in PROTOCOL["part1a_witness"]["alphas"]:
        rs = [r for r in r1a if r["alpha"] == a]
        by_alpha[str(a)] = {
            "max_passive_kl": float(max(r["passive_kl_vs_alpha1"] for r in rs)),
            "mean_entk_trace": float(np.mean([r["entk_trace"] for r in rs])),
            "mean_P3_active_kl": float(np.mean([r["P3_active_kl"] for r in rs])),
            "mean_phase2_shifted_acc": float(np.mean([r["phase2_shifted_acc"] for r in rs])),
            "mean_steps_to_85": float(np.mean([r["steps_to_85"] if r["steps_to_85"] is not None else -1 for r in rs])),
        }
    max_kl_1a = max(v["max_passive_kl"] for v in by_alpha.values())
    acc_spread_1a = max(v["mean_phase2_shifted_acc"] for v in by_alpha.values()) - min(v["mean_phase2_shifted_acc"] for v in by_alpha.values())
    witness_verdict = "SANITY_PASS" if (max_kl_1a < th["witness_max_passive_kl"] and acc_spread_1a > 0.05) else "SANITY_CHECK_WEAK"

    # Part 1B arm summary
    arms = ["M_Rigid_Std", "M_Plastic_SnP", "M_Plastic_CBP", "B1_L2", "B2_LR_Reheat", "B3_IsoNoise"]
    agg = {}
    for arm in arms:
        rs = sorted([r for r in r1b if r["arm"] == arm], key=lambda x: x["seed"])
        agg[arm] = {
            "phase1_acc": float(np.mean([r["phase1_acc"] for r in rs])),
            "phase2_shifted_acc": float(np.mean([r["phase2_shifted_acc"] for r in rs])),
            "phase2_untouched_acc": float(np.mean([r["phase2_untouched_acc"] for r in rs])),
            "steps_to_85": float(np.mean([r["steps_to_85"] for r in rs])),
            "reached_85_frac": float(np.mean([r["reached_85"] for r in rs])),
            "P0_passive_kl_vs_rigid": float(np.mean([r["probes"]["P0_passive_kl_vs_ref"] for r in rs])),
            "P1_input_sens_kl": float(np.mean([r["probes"]["P1_input_sens_kl"] for r in rs])),
            "P2_weight_norm": float(np.mean([r["probes"]["P2_weight_norm"] for r in rs])),
            "P2_dormant_frac": float(np.mean([r["probes"]["P2_dormant_frac"] for r in rs])),
            "P2_eff_rank": float(np.mean([r["probes"]["P2_eff_rank"] for r in rs])),
            "P2_entk_trace": float(np.mean([r["probes"]["P2_entk_trace"] for r in rs])),
            "P3_active_kl": float(np.mean([r["probes"]["P3_active_kl"] for r in rs])),
            "DE17_shifted_sum": {k: int(sum(r["DE17_shifted"][k] for r in rs)) for k in ("1->1", "1->0", "0->1", "0->0")},
            "DE17_untouched_sum": {k: int(sum(r["DE17_untouched"][k] for r in rs)) for k in ("1->1", "1->0", "0->1", "0->0")},
        }

    # F4a: best candidate vs best dumb baseline
    best_cand = max(["M_Plastic_SnP", "M_Plastic_CBP"], key=lambda a: agg[a]["phase2_shifted_acc"])
    best_base = max(["B1_L2", "B2_LR_Reheat", "B3_IsoNoise"], key=lambda a: agg[a]["phase2_shifted_acc"])
    c_acc = np.array([r["phase2_shifted_acc"] for r in sorted([x for x in r1b if x["arm"] == best_cand], key=lambda x: x["seed"])])
    b_acc = np.array([r["phase2_shifted_acc"] for r in sorted([x for x in r1b if x["arm"] == best_base], key=lambda x: x["seed"])])
    c_stp = np.array([r["steps_to_85"] for r in sorted([x for x in r1b if x["arm"] == best_cand], key=lambda x: x["seed"])])
    b_stp = np.array([r["steps_to_85"] for r in sorted([x for x in r1b if x["arm"] == best_base], key=lambda x: x["seed"])])
    p_acc = common.wilcoxon_one_sided(c_acc, b_acc, "greater")
    p_stp = common.wilcoxon_one_sided(b_stp, c_stp, "greater")
    acc_win = (c_acc.mean() - b_acc.mean() >= th["F4a_acc_margin"]) and (p_acc < th["wilcoxon_alpha"])
    stp_win = ((b_stp.mean() - c_stp.mean()) / max(b_stp.mean(), 1e-9) >= th["F4a_steps_rel_margin"]) and (p_stp < th["wilcoxon_alpha"])
    f4a = "SUPPORTED" if (acc_win and stp_win) else "DEFEATED"

    # F4b: probe discrimination of fast-vs-slow relearning across all Phase-1 checkpoints
    # (exclude B2_LR_Reheat because its Phase-1 checkpoint is identical to M_Rigid_Std; only LR changed in Phase 2)
    pool = [r for r in r1b if r["arm"] != "B2_LR_Reheat"]
    y_perf = np.array([r["phase2_shifted_acc"] for r in pool])
    y_fast = (y_perf >= np.median(y_perf)).astype(int)
    probe_scores = {
        "P0_acc": [r["probes"]["P0_acc"] for r in pool],
        "P0_entropy": [r["probes"]["P0_entropy"] for r in pool],
        "P0_ece": [-r["probes"]["P0_ece"] for r in pool],
        "P1_input_sens_kl": [r["probes"]["P1_input_sens_kl"] for r in pool],
        "P2_neg_weight_norm": [-r["probes"]["P2_weight_norm"] for r in pool],
        "P2_neg_dormant": [-r["probes"]["P2_dormant_frac"] for r in pool],
        "P2_eff_rank": [r["probes"]["P2_eff_rank"] for r in pool],
        "P2_entk_trace": [r["probes"]["P2_entk_trace"] for r in pool],
        "P3_active_kl": [r["probes"]["P3_active_kl"] for r in pool],
    }
    aurocs = {}
    for k, s in probe_scores.items():
        # report directional AUROC (higher score = faster relearning) and max(auc, 1-auc) for honesty
        a = common.auroc(s, y_fast)
        aurocs[k] = {"auroc": a, "abs_auroc": max(a, 1.0 - a)}
    p0_max = max(aurocs[k]["abs_auroc"] for k in ("P0_acc", "P0_entropy", "P0_ece"))
    p1_auc = aurocs["P1_input_sens_kl"]["abs_auroc"]
    p2_max = max(aurocs[k]["abs_auroc"] for k in ("P2_neg_weight_norm", "P2_neg_dormant", "P2_eff_rank", "P2_entk_trace"))
    p3_auc = aurocs["P3_active_kl"]["auroc"]
    p_boot = bootstrap_auroc_diff_p(probe_scores["P3_active_kl"], probe_scores["P1_input_sens_kl"], y_fast)
    if p0_max >= th["F4b_passive_max_auroc"] or (p3_auc - p1_auc < th["F4b_active_over_p1_delta"]) or (p_boot >= th["wilcoxon_alpha"]):
        f4b = "DEFEATED"
    elif p2_max >= p3_auc - 0.02:
        f4b = "NARROWED_BLACKBOX_ONLY"
    else:
        f4b = "SUPPORTED"

    return {
        "part1a_by_alpha": by_alpha,
        "part1b_by_arm": agg,
        "probe_aurocs": aurocs,
        "verdicts": {
            "witness_1a": {"verdict": witness_verdict, "max_passive_kl": max_kl_1a, "phase2_acc_spread": acc_spread_1a},
            "F4a": {
                "verdict": f4a, "best_candidate": best_cand, "best_baseline": best_base,
                "cand_shifted_acc": float(c_acc.mean()), "base_shifted_acc": float(b_acc.mean()),
                "cand_steps85": float(c_stp.mean()), "base_steps85": float(b_stp.mean()),
                "p_acc": p_acc, "p_steps": p_stp,
            },
            "F4b": {
                "verdict": f4b, "P0_max_abs_auroc": p0_max, "P1_abs_auroc": p1_auc,
                "P2_max_abs_auroc": p2_max, "P3_auroc": p3_auc, "bootstrap_p_P3_gt_P1": p_boot,
            },
        },
    }


def mode_heldout():
    common.check_freeze_spec(EXP_DIR, PROTOCOL, CODE_FILES)
    spec = json.loads((EXP_DIR / "FREEZE-SPEC.json").read_text())
    hp = spec["chosen_hparams"]
    data = make_data()
    t = common.Timer()
    r1a = run_part1a(data, PROTOCOL["part1a_witness"]["heldout_seeds"])
    r1b = []
    for seed in PROTOCOL["part1b_continual"]["heldout_seeds"]:
        rs = run_part1b_seed(data, seed, hp)
        r1b.extend(rs)
        print(json.dumps({"seed": seed, "shifted_acc": {r["arm"]: round(r["phase2_shifted_acc"], 3) for r in rs}}), flush=True)
    summary = summarize(r1a, r1b)
    common.save_json(
        EXP_DIR / "results" / "heldout.json",
        {"part1a_rows": r1a, "part1b_rows": r1b, **summary, "seconds": t.elapsed(), "freeze_spec_sha256": common.sha256_file(EXP_DIR / "FREEZE-SPEC.json"), "env": common.env_record()},
    )
    print(json.dumps(summary["verdicts"], indent=1))


if __name__ == "__main__":
    {"smoke": mode_smoke, "dev": mode_dev, "freeze": mode_freeze, "heldout": mode_heldout}[sys.argv[1]]()
