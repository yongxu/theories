#!/usr/bin/env python3
"""Pre-registered CPU Boundary Lab for Experiments 1 & 2 (LAB12-GROKKING-SCALING-v1).

Exp 1: Grokking coherence-ratio trajectories rho_wc(t) vs rho_rms(t) and dual walls
       (wd=1.0, wd=0.0, wd=15.0) on p=17 modular addition with Gromov quadratic MLP.
Exp 2: (d, f, lambda) scaling phase diagram across d in {4, 8, 16, 32, 64} and
       f in {0.20, 0.35, 0.50, 0.70}, plus d=64 wd=0.0 memorization reference.

Hygiene: torch.set_num_threads(2), zero bare asserts (-B -O safe), deterministic CPU.
"""

from __future__ import annotations

import hashlib
import json
import math
import random
import statistics
import time
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(2)

LAB_DIR = Path(__file__).resolve().parent
PROTOCOL_VERSION = "LAB12-GROKKING-SCALING-v1"

PRIME_P = 17
NUM_FREQS = (PRIME_P - 1) // 2  # K = 8
TOTAL_PAIRS = PRIME_P * PRIME_P  # 289
INPUT_DIM = 2 * PRIME_P  # 34
NUM_DICT_ATOMS = 2 * (PRIME_P - 1)  # M = 32 non-DC 1D Fourier atoms

LR = 2e-2
BETAS = (0.9, 0.98)
T_STEPS = 3000
EVAL_EVERY = 50
TAU = 1.0
GROK_THRESH = 0.95

EXP1_SEEDS: Tuple[int, ...] = tuple(range(40001, 40013))
EXP1_WIDTH = 64
EXP1_FRAC = 0.50
EXP1_WDS: Tuple[float, ...] = (1.0, 0.0, 15.0)

EXP2_SEEDS: Tuple[int, ...] = tuple(range(41001, 41006))
EXP2_WIDTHS: Tuple[int, ...] = (4, 8, 16, 32, 64)
EXP2_FRACS: Tuple[float, ...] = (0.20, 0.35, 0.50, 0.70)
EXP2_WD = 1.0


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LAB12 ERROR: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


class QuadraticMLP(nn.Module):
    def __init__(self, in_dim: int, hidden_dim: int, out_dim: int) -> None:
        super().__init__()
        self.fc1 = nn.Linear(in_dim, hidden_dim, bias=False)
        self.fc2 = nn.Linear(hidden_dim, out_dim, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        z = self.fc1(x)
        return self.fc2(z * z)


def build_fourier_bases(p: int = PRIME_P) -> Dict[str, torch.Tensor]:
    """Construct orthonormal 1D Z_p Fourier basis F and 2D sum/nuisance basis Psi."""
    ks = (p - 1) // 2
    f_mat = torch.zeros((p, p), dtype=torch.float32)
    f_mat[:, 0] = 1.0 / math.sqrt(float(p))
    idx = torch.arange(p, dtype=torch.float32)
    for k in range(1, ks + 1):
        angle = 2.0 * math.pi * float(k) * idx / float(p)
        f_mat[:, 2 * k - 1] = math.sqrt(2.0 / float(p)) * torch.cos(angle)
        f_mat[:, 2 * k] = math.sqrt(2.0 / float(p)) * torch.sin(angle)

    all_pairs = [(a, b) for a in range(p) for b in range(p)]
    x_all = torch.zeros((p * p, 2 * p), dtype=torch.float32)
    for i, (a, b) in enumerate(all_pairs):
        x_all[i, a] = 1.0
        x_all[i, p + b] = 1.0

    ab_sum = torch.tensor([(a + b) % p for a, b in all_pairs], dtype=torch.long)
    ab_diff = torch.tensor([(a - b) % p for a, b in all_pairs], dtype=torch.long)
    a_idx = torch.tensor([a for a, _ in all_pairs], dtype=torch.long)
    b_idx = torch.tensor([b for _, b in all_pairs], dtype=torch.long)

    psi_sum = torch.zeros((p * p, p - 1), dtype=torch.float32)
    psi_diff = torch.zeros((p * p, p - 1), dtype=torch.float32)
    for k in range(1, ks + 1):
        ang_s = 2.0 * math.pi * float(k) * ab_sum.float() / float(p)
        ang_d = 2.0 * math.pi * float(k) * ab_diff.float() / float(p)
        psi_sum[:, 2 * k - 2] = (math.sqrt(2.0) / float(p)) * torch.cos(ang_s)
        psi_sum[:, 2 * k - 1] = (math.sqrt(2.0) / float(p)) * torch.sin(ang_s)
        psi_diff[:, 2 * k - 2] = (math.sqrt(2.0) / float(p)) * torch.cos(ang_d)
        psi_diff[:, 2 * k - 1] = (math.sqrt(2.0) / float(p)) * torch.sin(ang_d)

    dc = torch.ones((p * p, 1), dtype=torch.float32) / float(p)
    psi_marg = torch.stack(
        [f_mat[a_idx, j] / math.sqrt(float(p)) for j in range(1, p)]
        + [f_mat[b_idx, j] / math.sqrt(float(p)) for j in range(1, p)],
        dim=1,
    )
    psi_cross = torch.stack(
        [
            f_mat[a_idx, ia] * f_mat[b_idx, ib]
            for ka in range(1, ks + 1)
            for kb in range(1, ks + 1)
            if ka != kb
            for ia in (2 * ka - 1, 2 * ka)
            for ib in (2 * kb - 1, 2 * kb)
        ],
        dim=1,
    )
    psi = torch.cat([psi_sum, dc, psi_diff, psi_marg, psi_cross], dim=1)
    ortho_err = float((psi.T @ psi - torch.eye(p * p)).abs().max().item())
    require(ortho_err < 1e-4, f"2D Fourier basis not orthonormal: err={ortho_err}")

    return {
        "F": f_mat,
        "Psi": psi,
        "x_all": x_all,
        "ab_sum": ab_sum,
    }


def make_dataset(seed: int, frac: float, p: int = PRIME_P) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    rng = random.Random(seed * 7919 + 41)
    pairs = [(a, b) for a in range(p) for b in range(p)]
    rng.shuffle(pairs)
    n_tr = int(round(frac * len(pairs)))
    require(1 <= n_tr < len(pairs), f"Invalid n_tr={n_tr}")

    def _encode(subset: Sequence[Tuple[int, int]]) -> Tuple[torch.Tensor, torch.Tensor]:
        x = torch.zeros((len(subset), 2 * p), dtype=torch.float32)
        y = torch.zeros((len(subset),), dtype=torch.long)
        for i, (a, b) in enumerate(subset):
            x[i, a] = 1.0
            x[i, p + b] = 1.0
            y[i] = (a + b) % p
        return x, y

    x_tr, y_tr = _encode(pairs[:n_tr])
    x_va, y_va = _encode(pairs[n_tr:])
    return x_tr, y_tr, x_va, y_va


def measure_dictionary_and_coherence(
    model: QuadraticMLP,
    x_tr: torch.Tensor,
    y_tr: torch.Tensor,
    x_va: torch.Tensor,
    y_va: torch.Tensor,
    bases: Dict[str, torch.Tensor],
    p: int = PRIME_P,
) -> Dict[str, float]:
    """Extract 1D Fourier concentration/coherence and 2D readout interference ratios."""
    ks = (p - 1) // 2
    f_mat = bases["F"]
    psi = bases["Psi"]
    x_all = bases["x_all"]
    ab_sum = bases["ab_sum"]

    with torch.no_grad():
        tr_logits = model(x_tr)
        va_logits = model(x_va)
        train_acc = float((tr_logits.argmax(dim=-1) == y_tr).float().mean().item())
        val_acc = float((va_logits.argmax(dim=-1) == y_va).float().mean().item())

        w1 = model.fc1.weight
        w2 = model.fc2.weight
        l2_norm = float(((w1 * w1).sum() + (w2 * w2).sum()).item())
        w1_sq = float((w1 * w1).sum().item())

        # 1D Fourier decomposition of hidden neuron weights
        wa_hat = w1[:, :p] @ f_mat  # (d, p)
        wb_hat = w1[:, p:] @ f_mat  # (d, p)
        d_hidden = w1.shape[0]
        e_nr = torch.zeros((d_hidden, ks), dtype=torch.float32)
        for k in range(1, ks + 1):
            e_nr[:, k - 1] = (
                wa_hat[:, 2 * k - 1 : 2 * k + 1] ** 2
                + wb_hat[:, 2 * k - 1 : 2 * k + 1] ** 2
            ).sum(dim=1)
        f_conc = float(e_nr.max(dim=1).values.sum().item() / (w1_sq + 1e-12))

        # 1D Fourier dictionary D_1D in R^d with M = 2*(p-1) = 32 atoms
        d1d = torch.cat([wa_hat[:, 1:], wb_hat[:, 1:]], dim=1)  # (d, M)
        m_atoms = d1d.shape[1]
        col_norms = d1d.norm(dim=0)  # (M,)
        gram_abs = (d1d.T @ d1d).abs()
        norm_outer = col_norms.unsqueeze(1) * col_norms.unsqueeze(0)
        off_mask = ~torch.eye(m_atoms, dtype=torch.bool)
        mu_eff = float(gram_abs[off_mask].sum().item() / (norm_outer[off_mask].sum().item() + 1e-12))

        d1d_unit = d1d / (col_norms.unsqueeze(0) + 1e-12)
        gram_unit = d1d_unit.T @ d1d_unit
        mu_raw = float(gram_unit[off_mask].abs().mean().item())
        mu_rms = float(torch.sqrt((gram_unit[off_mask] ** 2).mean()).item())

        # 2D Fourier readout dictionary D_2D on Z_p x Z_p
        h_all = (model.fc1(x_all)) ** 2  # (289, d)
        logits_all = model.fc2(h_all)  # (289, p)
        logits_c = logits_all - logits_all.mean(dim=-1, keepdim=True)
        l_hat = psi.T @ logits_c  # (289, p)

        l_sig_hat = l_hat[: p - 1, :]
        l_nuis_hat = l_hat[p - 1 :, :]

        l_sig_grid = psi[:, : p - 1] @ l_sig_hat
        sig_by_delta = torch.stack([l_sig_grid[ab_sum == delta].mean(dim=0) for delta in range(p)], dim=0)
        margins: List[float] = []
        for delta in range(p):
            true_s = sig_by_delta[delta, delta]
            other_s = torch.cat([sig_by_delta[delta, :delta], sig_by_delta[delta, delta + 1 :]]).max()
            margins.append(float((true_s - other_s).item()))
        s_margin = sum(margins) / float(len(margins))

        delta_rms = float(torch.sqrt((l_nuis_hat * l_nuis_hat).sum() / float(p * p * p)).item()) * math.sqrt(2.0)
        delta_wc = float(l_nuis_hat.abs().sum(dim=0).mean().item()) / float(p) * math.sqrt(2.0)

        denom = max(s_margin, 1e-3) * TAU
        rho_rms = 2.0 * delta_rms / denom
        rho_wc = 2.0 * delta_wc / denom

        sig_energy = float((l_sig_hat * l_sig_hat).sum().item())
        nuis_energy = float((l_nuis_hat * l_nuis_hat).sum().item())
        sig_logit_frac = sig_energy / (sig_energy + nuis_energy + 1e-12)

    return {
        "train_acc": round(train_acc, 6),
        "val_acc": round(val_acc, 6),
        "l2_norm": round(l2_norm, 4),
        "f_conc": round(f_conc, 6),
        "mu_eff": round(mu_eff, 6),
        "mu_raw": round(mu_raw, 6),
        "mu_rms": round(mu_rms, 6),
        "S": round(s_margin, 6),
        "delta_rms": round(delta_rms, 6),
        "delta_wc": round(delta_wc, 6),
        "rho_rms": round(rho_rms, 6),
        "rho_wc": round(rho_wc, 6),
        "sig_logit_frac": round(sig_logit_frac, 6),
    }


def pearson_corr(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    require(n == len(ys) and n >= 2, "pearson_corr requires matching sequences of len >= 2")
    mx = sum(xs) / float(n)
    my = sum(ys) / float(n)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    denom = math.sqrt(dx * dy)
    if denom <= 1e-12:
        return 0.0
    return num / denom


def run_single_training(
    seed: int,
    d_hidden: int,
    frac: float,
    wd: float,
    bases: Dict[str, torch.Tensor],
    *,
    track_trajectory: bool,
) -> Dict[str, Any]:
    x_tr, y_tr, x_va, y_va = make_dataset(seed, frac)
    torch.manual_seed(seed * 131 + d_hidden)
    model = QuadraticMLP(INPUT_DIM, d_hidden, PRIME_P)
    opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=wd, betas=BETAS)

    trajectory: List[Dict[str, float]] = []
    t_grok = -1
    t_cross_rms = -1
    t_cross_wc = -1
    at_grok_metrics: Dict[str, float] = {}

    for step in range(1, T_STEPS + 1):
        opt.zero_grad()
        loss = F.cross_entropy(model(x_tr), y_tr)
        loss.backward()
        opt.step()

        if track_trajectory and (step % EVAL_EVERY == 0 or step == T_STEPS):
            m = measure_dictionary_and_coherence(model, x_tr, y_tr, x_va, y_va, bases)
            m["step"] = float(step)
            trajectory.append(m)
            if t_cross_rms < 0 and m["rho_rms"] < 1.0:
                t_cross_rms = step
            if t_cross_wc < 0 and m["rho_wc"] < 1.0:
                t_cross_wc = step
            if t_grok < 0 and m["val_acc"] >= GROK_THRESH:
                t_grok = step
                at_grok_metrics = dict(m)

    final_metrics = (
        trajectory[-1]
        if track_trajectory
        else measure_dictionary_and_coherence(model, x_tr, y_tr, x_va, y_va, bases)
    )

    out: Dict[str, Any] = {
        "seed": seed,
        "d": d_hidden,
        "f": frac,
        "wd": wd,
        "final": final_metrics,
    }
    if track_trajectory:
        val_series = [pt["val_acc"] for pt in trajectory]
        rms_series = [pt["rho_rms"] for pt in trajectory]
        wc_series = [pt["rho_wc"] for pt in trajectory]
        out["t_grok"] = t_grok
        out["t_cross_rms"] = t_cross_rms
        out["t_cross_wc"] = t_cross_wc
        out["lead_time"] = (t_grok - t_cross_rms) if (t_grok > 0 and t_cross_rms > 0) else None
        out["corr_val_rho_rms"] = round(pearson_corr(val_series, rms_series), 6)
        out["corr_val_rho_wc"] = round(pearson_corr(val_series, wc_series), 6)
        out["at_grok"] = at_grok_metrics
        out["trajectory"] = trajectory
    return out


def summarize_mean_std(vals: Sequence[float]) -> Dict[str, float]:
    n = len(vals)
    require(n >= 1, "Empty values for summary")
    mean_v = sum(vals) / float(n)
    std_v = statistics.stdev(vals) if n >= 2 else 0.0
    return {
        "n": n,
        "mean": round(mean_v, 6),
        "std": round(std_v, 6),
        "min": round(min(vals), 6),
        "max": round(max(vals), 6),
    }


def run_exp1(bases: Dict[str, torch.Tensor]) -> Dict[str, Any]:
    by_wd: Dict[str, List[Dict[str, Any]]] = {}
    for wd in EXP1_WDS:
        runs = [
            run_single_training(seed, EXP1_WIDTH, EXP1_FRAC, wd, bases, track_trajectory=True)
            for seed in EXP1_SEEDS
        ]
        by_wd[f"wd_{wd:.1f}"] = runs

    r_grok = by_wd["wd_1.0"]
    r_zero = by_wd["wd_0.0"]
    r_over = by_wd["wd_15.0"]

    grok_seeds = [r for r in r_grok if r["t_grok"] > 0]
    n_grokked = len(grok_seeds)
    mean_final_va_1 = sum(r["final"]["val_acc"] for r in r_grok) / float(len(r_grok))
    mean_corr_1 = sum(r["corr_val_rho_rms"] for r in r_grok) / float(len(r_grok))
    all_grokked_rms_lt_1 = (
        n_grokked > 0
        and all(r["t_cross_rms"] > 0 and r["at_grok"]["rho_rms"] < 1.0 for r in grok_seeds)
    )
    lead_times = [r["lead_time"] for r in grok_seeds if r["lead_time"] is not None]

    h1_pass = (
        mean_final_va_1 >= 0.90
        and n_grokked >= 10
        and all_grokked_rms_lt_1
        and mean_corr_1 <= -0.80
    )

    h2_hits = [
        r for r in grok_seeds
        if r["at_grok"]["rho_rms"] < 1.0 and r["at_grok"]["rho_wc"] > 1.0
    ]
    h2_pass = len(h2_hits) >= 10

    mean_tr_0 = sum(r["final"]["train_acc"] for r in r_zero) / float(len(r_zero))
    mean_va_0 = sum(r["final"]["val_acc"] for r in r_zero) / float(len(r_zero))
    mean_rho_rms_0 = sum(r["final"]["rho_rms"] for r in r_zero) / float(len(r_zero))
    w_zero_pass = mean_tr_0 >= 0.99 and mean_va_0 < 0.25 and mean_rho_rms_0 > 1.0

    mean_tr_15 = sum(r["final"]["train_acc"] for r in r_over) / float(len(r_over))
    mean_va_15 = sum(r["final"]["val_acc"] for r in r_over) / float(len(r_over))
    mean_s_15 = sum(r["final"]["S"] for r in r_over) / float(len(r_over))
    w_over_pass = mean_tr_15 < 0.25 and mean_va_15 < 0.25 and mean_s_15 < 0.10

    wd_summaries: Dict[str, Any] = {}
    for key, runs in by_wd.items():
        wd_summaries[key] = {
            "final_train_acc": summarize_mean_std([r["final"]["train_acc"] for r in runs]),
            "final_val_acc": summarize_mean_std([r["final"]["val_acc"] for r in runs]),
            "final_l2_norm": summarize_mean_std([r["final"]["l2_norm"] for r in runs]),
            "final_f_conc": summarize_mean_std([r["final"]["f_conc"] for r in runs]),
            "final_S": summarize_mean_std([r["final"]["S"] for r in runs]),
            "final_rho_rms": summarize_mean_std([r["final"]["rho_rms"] for r in runs]),
            "final_rho_wc": summarize_mean_std([r["final"]["rho_wc"] for r in runs]),
        }

    # Compact representative mean trajectory for wd=1.0 and wd=0.0 at every tick
    tick_steps = [int(pt["step"]) for pt in r_grok[0]["trajectory"]]
    mean_traj: Dict[str, List[Dict[str, float]]] = {}
    for key, runs in by_wd.items():
        pts: List[Dict[str, float]] = []
        for idx_t, step_val in enumerate(tick_steps):
            pts.append(
                {
                    "step": float(step_val),
                    "train_acc": round(sum(r["trajectory"][idx_t]["train_acc"] for r in runs) / len(runs), 6),
                    "val_acc": round(sum(r["trajectory"][idx_t]["val_acc"] for r in runs) / len(runs), 6),
                    "l2_norm": round(sum(r["trajectory"][idx_t]["l2_norm"] for r in runs) / len(runs), 4),
                    "f_conc": round(sum(r["trajectory"][idx_t]["f_conc"] for r in runs) / len(runs), 6),
                    "S": round(sum(r["trajectory"][idx_t]["S"] for r in runs) / len(runs), 6),
                    "rho_rms": round(sum(r["trajectory"][idx_t]["rho_rms"] for r in runs) / len(runs), 6),
                    "rho_wc": round(sum(r["trajectory"][idx_t]["rho_wc"] for r in runs) / len(runs), 6),
                }
            )
        mean_traj[key] = pts

    # Drop raw per-seed trajectory arrays from top-level summary? Keep per-seed summaries + mean_traj
    per_seed_compact: Dict[str, List[Dict[str, Any]]] = {}
    for key, runs in by_wd.items():
        per_seed_compact[key] = [
            {k: v for k, v in r.items() if k != "trajectory"} for r in runs
        ]

    verdicts = {
        "H1_rms_tracks_grokking": {
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "n_grokked": n_grokked,
            "n_total": len(r_grok),
            "mean_final_val_acc": round(mean_final_va_1, 6),
            "mean_corr_val_rho_rms": round(mean_corr_1, 6),
            "t_grok": summarize_mean_std([float(r["t_grok"]) for r in grok_seeds]) if grok_seeds else None,
            "t_cross_rms": summarize_mean_std([float(r["t_cross_rms"]) for r in grok_seeds if r["t_cross_rms"] > 0]) if grok_seeds else None,
            "lead_time_steps": summarize_mean_std([float(x) for x in lead_times]) if lead_times else None,
            "geometric_crossing_leads": (sum(lead_times) / len(lead_times) > 0) if lead_times else False,
        },
        "H2_wc_vs_rms_tightness": {
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "n_hits": len(h2_hits),
            "n_grokked": n_grokked,
            "rho_rms_at_grok": summarize_mean_std([r["at_grok"]["rho_rms"] for r in grok_seeds]) if grok_seeds else None,
            "rho_wc_at_grok": summarize_mean_std([r["at_grok"]["rho_wc"] for r in grok_seeds]) if grok_seeds else None,
            "t_cross_wc_count": sum(1 for r in r_grok if r["t_cross_wc"] > 0),
        },
        "W_ZERO_WD": {
            "verdict": "PASS" if w_zero_pass else "DEFEATED",
            "mean_final_train_acc": round(mean_tr_0, 6),
            "mean_final_val_acc": round(mean_va_0, 6),
            "mean_final_rho_rms": round(mean_rho_rms_0, 6),
        },
        "W_OVER_WD": {
            "verdict": "PASS" if w_over_pass else "DEFEATED",
            "mean_final_train_acc": round(mean_tr_15, 6),
            "mean_final_val_acc": round(mean_va_15, 6),
            "mean_final_S": round(mean_s_15, 6),
        },
    }

    return {
        "config": {
            "p": PRIME_P,
            "d": EXP1_WIDTH,
            "f": EXP1_FRAC,
            "wds": list(EXP1_WDS),
            "seeds": list(EXP1_SEEDS),
            "t_steps": T_STEPS,
            "eval_every": EVAL_EVERY,
            "tau": TAU,
        },
        "summaries": wd_summaries,
        "verdicts": verdicts,
        "mean_trajectories": mean_traj,
        "per_seed": per_seed_compact,
    }


def run_exp2(bases: Dict[str, torch.Tensor]) -> Dict[str, Any]:
    grid_cells: Dict[str, Any] = {}
    for d_hidden in EXP2_WIDTHS:
        welch_lb = math.sqrt(max(0.0, float(NUM_DICT_ATOMS - d_hidden)) / float(d_hidden * (NUM_DICT_ATOMS - 1)))
        for frac in EXP2_FRACS:
            cell_key = f"d{d_hidden}_f{frac:.2f}"
            runs = [
                run_single_training(seed, d_hidden, frac, EXP2_WD, bases, track_trajectory=False)
                for seed in EXP2_SEEDS
            ]
            grid_cells[cell_key] = {
                "d": d_hidden,
                "f": frac,
                "wd": EXP2_WD,
                "welch_rms_lower_bound_M32": round(welch_lb, 6),
                "train_acc": summarize_mean_std([r["final"]["train_acc"] for r in runs]),
                "val_acc": summarize_mean_std([r["final"]["val_acc"] for r in runs]),
                "l2_norm": summarize_mean_std([r["final"]["l2_norm"] for r in runs]),
                "mu_eff": summarize_mean_std([r["final"]["mu_eff"] for r in runs]),
                "mu_raw": summarize_mean_std([r["final"]["mu_raw"] for r in runs]),
                "mu_rms": summarize_mean_std([r["final"]["mu_rms"] for r in runs]),
                "f_conc": summarize_mean_std([r["final"]["f_conc"] for r in runs]),
                "rho_rms": summarize_mean_std([r["final"]["rho_rms"] for r in runs]),
                "runs": runs,
            }

    # Matched wd=0.0 memorization reference at d=64 across f
    ref_wd0: Dict[str, Any] = {}
    for frac in EXP2_FRACS:
        cell_key = f"d64_f{frac:.2f}_wd0.0"
        runs = [
            run_single_training(seed, 64, frac, 0.0, bases, track_trajectory=False)
            for seed in EXP2_SEEDS
        ]
        ref_wd0[cell_key] = {
            "d": 64,
            "f": frac,
            "wd": 0.0,
            "train_acc": summarize_mean_std([r["final"]["train_acc"] for r in runs]),
            "val_acc": summarize_mean_std([r["final"]["val_acc"] for r in runs]),
            "l2_norm": summarize_mean_std([r["final"]["l2_norm"] for r in runs]),
            "mu_eff": summarize_mean_std([r["final"]["mu_eff"] for r in runs]),
            "f_conc": summarize_mean_std([r["final"]["f_conc"] for r in runs]),
            "runs": runs,
        }

    # Evaluate H3_width_scaling_phase
    va_d4_f50 = grid_cells["d4_f0.50"]["val_acc"]["mean"]
    va_d8_f50 = grid_cells["d8_f0.50"]["val_acc"]["mean"]
    va_d64_f50 = grid_cells["d64_f0.50"]["val_acc"]["mean"]
    mu_d4_f50 = grid_cells["d4_f0.50"]["mu_eff"]["mean"]
    mu_d64_f50 = grid_cells["d64_f0.50"]["mu_eff"]["mean"]
    jump_f50 = va_d64_f50 - va_d8_f50

    d_crit_f70 = None
    for d_hidden in EXP2_WIDTHS:
        if grid_cells[f"d{d_hidden}_f0.70"]["val_acc"]["mean"] >= 0.80:
            d_crit_f70 = d_hidden
            break
    d_crit_f50 = None
    for d_hidden in EXP2_WIDTHS:
        if grid_cells[f"d{d_hidden}_f0.50"]["val_acc"]["mean"] >= 0.80:
            d_crit_f50 = d_hidden
            break

    h3_pass = (
        va_d4_f50 < 0.35
        and va_d8_f50 < 0.35
        and va_d64_f50 >= 0.90
        and jump_f50 >= 0.55
        and mu_d4_f50 > 0.25
        and mu_d64_f50 < 0.12
    )

    # Evaluate H4_data_fraction_flip
    tr_d64_f20 = grid_cells["d64_f0.20"]["train_acc"]["mean"]
    va_d64_f20 = grid_cells["d64_f0.20"]["val_acc"]["mean"]
    va_d64_f70 = grid_cells["d64_f0.70"]["val_acc"]["mean"]
    h4_acc_pass = tr_d64_f20 >= 0.99 and va_d64_f20 < 0.25 and va_d64_f50 >= 0.90 and va_d64_f70 >= 0.95

    l2_wd1_f20 = grid_cells["d64_f0.20"]["l2_norm"]["mean"]
    l2_wd1_f50 = grid_cells["d64_f0.50"]["l2_norm"]["mean"]
    l2_wd1_f70 = grid_cells["d64_f0.70"]["l2_norm"]["mean"]
    l2_wd0_f50 = ref_wd0["d64_f0.50_wd0.0"]["l2_norm"]["mean"]
    l2_wd0_f70 = ref_wd0["d64_f0.70_wd0.0"]["l2_norm"]["mean"]

    h4a_pass = l2_wd1_f50 < l2_wd0_f50 and l2_wd1_f70 < l2_wd0_f70
    h4b_pass = l2_wd1_f50 < l2_wd1_f20

    verdicts = {
        "H3_width_scaling_phase": {
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "val_acc_d4_f50": round(va_d4_f50, 6),
            "val_acc_d8_f50": round(va_d8_f50, 6),
            "val_acc_d64_f50": round(va_d64_f50, 6),
            "jump_d8_to_d64_f50": round(jump_f50, 6),
            "mu_eff_d4_f50": round(mu_d4_f50, 6),
            "mu_eff_d64_f50": round(mu_d64_f50, 6),
            "d_crit_f0.70": d_crit_f70,
            "d_crit_f0.50": d_crit_f50,
        },
        "H4_data_fraction_flip": {
            "verdict": "PASS" if (h4_acc_pass and h4a_pass) else "DEFEATED",
            "H4_acc_flip": "PASS" if h4_acc_pass else "DEFEATED",
            "H4a_gen_beats_matched_wd0_mem": "PASS" if h4a_pass else "DEFEATED",
            "H4b_gen_beats_low_f_wd1_mem": "PASS" if h4b_pass else "DEFEATED",
            "d64_f0.20_train_acc": round(tr_d64_f20, 6),
            "d64_f0.20_val_acc": round(va_d64_f20, 6),
            "d64_f0.50_val_acc": round(va_d64_f50, 6),
            "d64_f0.70_val_acc": round(va_d64_f70, 6),
            "l2_d64_wd1_f0.20": round(l2_wd1_f20, 4),
            "l2_d64_wd1_f0.50": round(l2_wd1_f50, 4),
            "l2_d64_wd1_f0.70": round(l2_wd1_f70, 4),
            "l2_d64_wd0_f0.50": round(l2_wd0_f50, 4),
            "l2_d64_wd0_f0.70": round(l2_wd0_f70, 4),
        },
    }

    return {
        "config": {
            "p": PRIME_P,
            "widths": list(EXP2_WIDTHS),
            "fracs": list(EXP2_FRACS),
            "wd": EXP2_WD,
            "seeds": list(EXP2_SEEDS),
            "t_steps": T_STEPS,
            "num_dict_atoms_M": NUM_DICT_ATOMS,
        },
        "grid_cells": grid_cells,
        "ref_wd0_d64": ref_wd0,
        "verdicts": verdicts,
    }


def verify_freeze_spec_if_present() -> Dict[str, Any]:
    freeze_path = LAB_DIR / "FREEZE-SPEC.json"
    require(freeze_path.exists(), "FREEZE-SPEC.json must exist before running held-out seeds")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    require(spec.get("protocol_version") == PROTOCOL_VERSION, "Protocol version mismatch in FREEZE-SPEC.json")
    digests = spec.get("code_sha256", {})
    for fname in ("PROTOCOL.md", "run_lab12.py"):
        fpath = LAB_DIR / fname
        require(fpath.exists(), f"Missing frozen file {fname}")
        actual = sha256_file(fpath)
        expected = digests.get(fname)
        require(actual == expected, f"SHA-256 mismatch for {fname}: actual={actual} expected={expected}")
    return spec


def main() -> None:
    t_start = time.time()
    spec = verify_freeze_spec_if_present()
    bases = build_fourier_bases(PRIME_P)

    t1 = time.time()
    exp1 = run_exp1(bases)
    exp1_sec = round(time.time() - t1, 2)

    t2 = time.time()
    exp2 = run_exp2(bases)
    exp2_sec = round(time.time() - t2, 2)

    total_sec = round(time.time() - t_start, 2)

    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_sha256": spec["code_sha256"],
        "runtime_seconds": {
            "exp1": exp1_sec,
            "exp2": exp2_sec,
            "total": total_sec,
        },
        "exp1": exp1,
        "exp2": exp2,
    }

    out_path = LAB_DIR / "results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Completed {PROTOCOL_VERSION} in {total_sec:.2f}s (exp1={exp1_sec:.2f}s, exp2={exp2_sec:.2f}s)")
    print("Exp 1 verdicts:", json.dumps(exp1["verdicts"], indent=2))
    print("Exp 2 verdicts:", json.dumps(exp2["verdicts"], indent=2))


if __name__ == "__main__":
    main()
