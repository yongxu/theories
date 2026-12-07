#!/usr/bin/env python3
"""Pre-registered CPU boundary lab for Experiment 3:
Degree-3 Parity — 3rd-order Stein slice contraction, 1/sqrt(d) dilution wall,
and CoT intermediate-symbol order reduction restoring 2nd-order Stein visibility.

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O run_lab3.py`
with zero bare `assert` statements and `torch.set_num_threads(2)`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
import torch
import torch.nn as nn

torch.set_num_threads(2)

LAB_DIR = Path(__file__).resolve().parent
PROTOCOL_VERSION = "LAB3-PARITY-ORDER-v1"
DEV_SEEDS = [101, 102, 103]
HELDOUT_SEEDS_3A = list(range(50001, 50016))  # N = 15
HELDOUT_SEEDS_3B = list(range(50001, 50013))  # N = 12

DIMS_3A = [6, 12, 24, 48]
N_SAMPLES_3A = 4096
N_SLICE_TIGHT_3A = 128

DIM_3B = 16
N_TRAIN_3B = 1024
N_TEST_3B = 2048
EPOCHS_3B = 150
LR_3B = 1e-3
WD_3B = 1e-2
HIDDEN_E2E_3B = 128
HIDDEN_COT_STAGE_3B = 64


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def sign_test_one_sided_p(wins: int, losses: int) -> float:
    """Exact one-sided binomial sign test p-value for P(K >= wins | n = wins + losses, p = 0.5)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = 0
    for k in range(wins, n + 1):
        total += math.comb(n, k)
    return total / (2 ** n)


def eval_single_slice(
    X: np.ndarray,
    h: np.ndarray,
    v: np.ndarray,
    triple: Tuple[int, int, int],
) -> Dict[str, Any]:
    """Evaluate 3rd-order Stein slice T_3(v) on (X, h) along unit vector v."""
    n, d = X.shape
    a, b, c = triple
    triple_set = {a, b, c}

    proj = X @ v
    T = (X.T * (h * proj)) @ X / float(n)
    np.fill_diagonal(T, 0.0)

    # Entry-max pair recovery and SNR
    iu, ju = np.triu_indices(d, 1)
    vals = np.abs(T[iu, ju])
    best_idx = int(np.argmax(vals))
    entry_pair = {int(iu[best_idx]), int(ju[best_idx])}
    entry_top2_acc = float(entry_pair.issubset(triple_set))

    triple_mask = (
        ((iu == a) & (ju == b))
        | ((iu == b) & (ju == a))
        | ((iu == a) & (ju == c))
        | ((iu == c) & (ju == a))
        | ((iu == b) & (ju == c))
        | ((iu == c) & (ju == b))
    )
    sig_vals = vals[triple_mask]
    noise_vals = vals[~triple_mask]
    signal_rms = float(np.sqrt(np.mean(sig_vals ** 2)))
    signal_max = float(np.max(sig_vals))
    noise_max = float(np.max(noise_vals))
    entry_snr = float(signal_max / (noise_max + 1e-12))

    # Spectral top eigenvector & eigengap SNR
    evals, evecs = np.linalg.eigh(T)
    order = np.argsort(np.abs(evals))[::-1]
    abs_evals = np.abs(evals[order])
    u1 = np.abs(evecs[:, order[0]])
    eig_top2 = set(int(i) for i in np.argsort(u1)[-2:].tolist())
    eig_top2_acc = float(eig_top2.issubset(triple_set))
    eig_snr = float(abs_evals[0] / (abs_evals[3] + 1e-12))

    # Row-norm top-3 exact triple recovery
    row_norms = np.linalg.norm(T, axis=1)
    top3 = set(int(i) for i in np.argsort(row_norms)[-3:].tolist())
    top3_exact = float(top3 == triple_set)

    return {
        "entry_top2_acc": entry_top2_acc,
        "eig_top2_acc": eig_top2_acc,
        "top3_exact": top3_exact,
        "signal_rms": signal_rms,
        "signal_max": signal_max,
        "noise_max": noise_max,
        "entry_snr": entry_snr,
        "eig_snr": eig_snr,
    }


def run_exp3a_seed_dim(seed: int, d: int) -> Dict[str, Any]:
    rng = np.random.default_rng(seed * 1000 + d)
    a, b, c = [int(x) for x in rng.choice(d, size=3, replace=False)]
    triple = (a, b, c)
    triple_set = {a, b, c}

    X = rng.choice([-1.0, 1.0], size=(N_SAMPLES_3A, d))
    h = X[:, a] * X[:, b] * X[:, c]

    # 1st-order mean
    mu1 = (X.T @ h) / float(N_SAMPLES_3A)
    abs_mu1 = np.abs(mu1)
    o1_max_abs = float(np.max(abs_mu1))
    o1_top3 = set(int(i) for i in np.argsort(abs_mu1)[-3:].tolist())
    o1_top2 = set(int(i) for i in np.argsort(abs_mu1)[-2:].tolist())

    # 2nd-order Stein (off-diagonal)
    T2 = (X.T * h) @ X / float(N_SAMPLES_3A)
    np.fill_diagonal(T2, 0.0)
    iu, ju = np.triu_indices(d, 1)
    t2_vals = np.abs(T2[iu, ju])
    o2_max_abs = float(np.max(t2_vals))
    best2 = int(np.argmax(t2_vals))
    o2_pair = {int(iu[best2]), int(ju[best2])}
    o2_evals = np.sort(np.abs(np.linalg.eigvalsh(T2)))[::-1]
    o2_top_eig = float(o2_evals[0])
    o2_eigengap = float(o2_evals[0] - o2_evals[1])
    o2_rows = np.linalg.norm(T2, axis=1)
    o2_top3 = set(int(i) for i in np.argsort(o2_rows)[-3:].tolist())

    # 3rd-order coordinate-slice sweep over e_0 .. e_{d-1}
    best_sweep_val = -1.0
    best_sweep_triple: set[int] = set()
    noise_sweep_max = 0.0
    sig_entries: List[float] = []

    for r in range(d):
        Tr = (X.T * (h * X[:, r])) @ X / float(N_SAMPLES_3A)
        np.fill_diagonal(Tr, 0.0)
        Tr[r, :] = 0.0
        Tr[:, r] = 0.0
        abs_tr = np.abs(Tr[iu, ju])

        # Record true triple signal when r in {a, b, c}
        if r in triple_set:
            other = sorted(triple_set - {r})
            sig_entries.append(float(abs(Tr[other[0], other[1]])))

        # Mask out true triple if r in {a, b, c} to measure max noise
        for idx_k in range(len(iu)):
            i_k, j_k = int(iu[idx_k]), int(ju[idx_k])
            if r == i_k or r == j_k:
                continue
            val = float(abs_tr[idx_k])
            cand = {r, i_k, j_k}
            if val > best_sweep_val:
                best_sweep_val = val
                best_sweep_triple = cand
            if cand != triple_set and val > noise_sweep_max:
                noise_sweep_max = val

    sweep_signal = float(np.mean(sig_entries))
    sweep_snr = float(sweep_signal / (noise_sweep_max + 1e-12))

    # Single random unit slice v ~ Unif(S^{d-1})
    v = rng.normal(size=d)
    v /= float(np.linalg.norm(v))
    slice_full = eval_single_slice(X, h, v, triple)
    slice_tight = eval_single_slice(
        X[:N_SLICE_TIGHT_3A], h[:N_SLICE_TIGHT_3A], v, triple
    )

    return {
        "seed": seed,
        "d": d,
        "triple": [a, b, c],
        "order1_max_abs": o1_max_abs,
        "order1_top3_exact": float(o1_top3 == triple_set),
        "order1_top2_in_triple": float(o1_top2.issubset(triple_set)),
        "order2_max_abs": o2_max_abs,
        "order2_top_eig": o2_top_eig,
        "order2_eigengap": o2_eigengap,
        "order2_top3_exact": float(o2_top3 == triple_set),
        "order2_top2_in_triple": float(o2_pair.issubset(triple_set)),
        "stein3_sweep_exact": float(best_sweep_triple == triple_set),
        "stein3_sweep_signal": sweep_signal,
        "stein3_sweep_noise_max": float(noise_sweep_max),
        "stein3_sweep_snr": sweep_snr,
        "slice_full": slice_full,
        "slice_tight": slice_tight,
    }


def summarize_exp3a(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    by_dim: Dict[str, Any] = {}
    for d in DIMS_3A:
        sub = [r for r in records if r["d"] == d]
        by_dim[str(d)] = {
            "n_seeds": len(sub),
            "order1_max_abs_mean": float(np.mean([r["order1_max_abs"] for r in sub])),
            "order1_top3_exact_mean": float(np.mean([r["order1_top3_exact"] for r in sub])),
            "order2_max_abs_mean": float(np.mean([r["order2_max_abs"] for r in sub])),
            "order2_top_eig_mean": float(np.mean([r["order2_top_eig"] for r in sub])),
            "order2_eigengap_mean": float(np.mean([r["order2_eigengap"] for r in sub])),
            "order2_top3_exact_mean": float(np.mean([r["order2_top3_exact"] for r in sub])),
            "stein3_sweep_exact_mean": float(np.mean([r["stein3_sweep_exact"] for r in sub])),
            "stein3_sweep_signal_mean": float(np.mean([r["stein3_sweep_signal"] for r in sub])),
            "stein3_sweep_noise_max_mean": float(np.mean([r["stein3_sweep_noise_max"] for r in sub])),
            "stein3_sweep_snr_mean": float(np.mean([r["stein3_sweep_snr"] for r in sub])),
            "slice_full_entry_top2_acc_mean": float(np.mean([r["slice_full"]["entry_top2_acc"] for r in sub])),
            "slice_full_eig_top2_acc_mean": float(np.mean([r["slice_full"]["eig_top2_acc"] for r in sub])),
            "slice_full_top3_exact_mean": float(np.mean([r["slice_full"]["top3_exact"] for r in sub])),
            "slice_full_signal_rms_mean": float(np.mean([r["slice_full"]["signal_rms"] for r in sub])),
            "slice_full_entry_snr_mean": float(np.mean([r["slice_full"]["entry_snr"] for r in sub])),
            "slice_full_eig_snr_mean": float(np.mean([r["slice_full"]["eig_snr"] for r in sub])),
            "slice_tight_entry_top2_acc_mean": float(np.mean([r["slice_tight"]["entry_top2_acc"] for r in sub])),
            "slice_tight_eig_top2_acc_mean": float(np.mean([r["slice_tight"]["eig_top2_acc"] for r in sub])),
            "slice_tight_top3_exact_mean": float(np.mean([r["slice_tight"]["top3_exact"] for r in sub])),
            "slice_tight_signal_rms_mean": float(np.mean([r["slice_tight"]["signal_rms"] for r in sub])),
            "slice_tight_entry_snr_mean": float(np.mean([r["slice_tight"]["entry_snr"] for r in sub])),
            "slice_tight_eig_snr_mean": float(np.mean([r["slice_tight"]["eig_snr"] for r in sub])),
        }

    # Evaluate pre-registered verdicts
    h1_checks = {
        str(d): (
            by_dim[str(d)]["order1_top3_exact_mean"] <= 0.15
            and by_dim[str(d)]["order2_top3_exact_mean"] <= 0.15
            and by_dim[str(d)]["order1_max_abs_mean"] <= 0.10
            and by_dim[str(d)]["order2_eigengap_mean"] <= 0.15
        )
        for d in DIMS_3A
    }
    h1_pass = all(h1_checks.values())

    h2_checks = {
        str(d): (
            by_dim[str(d)]["stein3_sweep_exact_mean"] >= 0.95
            and by_dim[str(d)]["stein3_sweep_snr_mean"] >= 5.0
        )
        for d in [6, 12, 24]
    }
    h2_pass = all(h2_checks.values())

    sig_full = [by_dim[str(d)]["slice_full_signal_rms_mean"] for d in DIMS_3A]
    eig_snr_full = [by_dim[str(d)]["slice_full_eig_snr_mean"] for d in DIMS_3A]
    t2_tight = [by_dim[str(d)]["slice_tight_entry_top2_acc_mean"] for d in DIMS_3A]
    snr_tight = [by_dim[str(d)]["slice_tight_entry_snr_mean"] for d in DIMS_3A]

    w_full_mono = (
        all(sig_full[i] > sig_full[i + 1] for i in range(3))
        and all(eig_snr_full[i] > eig_snr_full[i + 1] for i in range(3))
        and eig_snr_full[-1] < 2.5
    )
    w_tight_mono = (
        all(t2_tight[i] >= t2_tight[i + 1] for i in range(3))
        and t2_tight[0] > t2_tight[-1]
        and all(snr_tight[i] >= snr_tight[i + 1] for i in range(3))
        and snr_tight[0] > snr_tight[-1]
    )
    w_tight_collapse = (
        by_dim["48"]["slice_tight_entry_top2_acc_mean"] <= 0.35
        and by_dim["48"]["slice_tight_eig_top2_acc_mean"] <= 0.35
        and by_dim["48"]["slice_tight_entry_snr_mean"] <= 1.25
    )
    w_pass = bool(w_full_mono and w_tight_mono and w_tight_collapse)

    return {
        "by_dim": by_dim,
        "verdicts": {
            "H1_order12_blind": "PASS" if h1_pass else "DEFEATED",
            "H2_stein3_recovers_triple": "PASS" if h2_pass else "DEFEATED",
            "W_SLICE_DILUTION_WALL": "PASS" if w_pass else "DEFEATED",
        },
        "checks": {
            "H1_per_dim": h1_checks,
            "H2_per_dim_6_12_24": h2_checks,
            "W_full_n4096_monotone_and_bbp_edge": w_full_mono,
            "W_tight_n128_monotone": w_tight_mono,
            "W_tight_n128_collapse_d48": w_tight_collapse,
        },
    }


def run_exp3b_seed(seed: int) -> Dict[str, Any]:
    torch.manual_seed(seed)
    rng = np.random.default_rng(seed * 1000 + DIM_3B)
    a, b, c = [int(x) for x in rng.choice(DIM_3B, size=3, replace=False)]

    X_tr = torch.tensor(rng.choice([-1.0, 1.0], size=(N_TRAIN_3B, DIM_3B)), dtype=torch.float32)
    X_te = torch.tensor(rng.choice([-1.0, 1.0], size=(N_TEST_3B, DIM_3B)), dtype=torch.float32)

    z1_tr = X_tr[:, a] * X_tr[:, b]
    y_tr = z1_tr * X_tr[:, c]
    z1_te = X_te[:, a] * X_te[:, b]
    y_te = z1_te * X_te[:, c]

    bz1_tr = 0.5 * (z1_tr + 1.0)
    by_tr = 0.5 * (y_tr + 1.0)
    bce = nn.BCEWithLogitsLoss()

    # Arm_E2E: 16 -> 128 -> 1 (2305 params)
    m_e2e = nn.Sequential(
        nn.Linear(DIM_3B, HIDDEN_E2E_3B),
        nn.ReLU(),
        nn.Linear(HIDDEN_E2E_3B, 1),
    )
    opt_e2e = torch.optim.AdamW(m_e2e.parameters(), lr=LR_3B, weight_decay=WD_3B)
    for _ in range(EPOCHS_3B):
        opt_e2e.zero_grad()
        loss_e2e = bce(m_e2e(X_tr).squeeze(-1), by_tr)
        loss_e2e.backward()
        opt_e2e.step()

    with torch.no_grad():
        e2e_tr_pred = torch.where(m_e2e(X_tr).squeeze(-1) >= 0.0, 1.0, -1.0)
        e2e_te_pred = torch.where(m_e2e(X_te).squeeze(-1) >= 0.0, 1.0, -1.0)
        e2e_train_acc = float((e2e_tr_pred == y_tr).float().mean().item())
        e2e_test_acc = float((e2e_te_pred == y_te).float().mean().item())

    # Arm_CoT_Decomp: s1 (16 -> 64 -> 1) + s2 (17 -> 64 -> 1) (2306 total params)
    s1 = nn.Sequential(
        nn.Linear(DIM_3B, HIDDEN_COT_STAGE_3B),
        nn.ReLU(),
        nn.Linear(HIDDEN_COT_STAGE_3B, 1),
    )
    s2 = nn.Sequential(
        nn.Linear(DIM_3B + 1, HIDDEN_COT_STAGE_3B),
        nn.ReLU(),
        nn.Linear(HIDDEN_COT_STAGE_3B, 1),
    )
    opt_cot = torch.optim.AdamW(
        list(s1.parameters()) + list(s2.parameters()), lr=LR_3B, weight_decay=WD_3B
    )
    z1_tr_col = z1_tr.unsqueeze(-1)
    for _ in range(EPOCHS_3B):
        opt_cot.zero_grad()
        l1 = s1(X_tr).squeeze(-1)
        ly = s2(torch.cat([z1_tr_col, X_tr], dim=-1)).squeeze(-1)
        loss_cot = bce(l1, bz1_tr) + bce(ly, by_tr)
        loss_cot.backward()
        opt_cot.step()

    with torch.no_grad():
        # Autoregressive inference on test set (no teacher forcing)
        l1_te = s1(X_te).squeeze(-1)
        z1_hat = torch.where(l1_te >= 0.0, 1.0, -1.0)
        ly_te = s2(torch.cat([z1_hat.unsqueeze(-1), X_te], dim=-1)).squeeze(-1)
        y_hat = torch.where(ly_te >= 0.0, 1.0, -1.0)
        cot_z1_test_acc = float((z1_hat == z1_te).float().mean().item())
        cot_y_test_acc = float((y_hat == y_te).float().mean().item())

        l1_tr = s1(X_tr).squeeze(-1)
        z1_hat_tr = torch.where(l1_tr >= 0.0, 1.0, -1.0)
        ly_tr = s2(torch.cat([z1_hat_tr.unsqueeze(-1), X_tr], dim=-1)).squeeze(-1)
        y_hat_tr = torch.where(ly_tr >= 0.0, 1.0, -1.0)
        cot_y_train_acc = float((y_hat_tr == y_tr).float().mean().item())

    # Mid-layer 2nd-order Stein Oversight on Arm_CoT_Decomp using X_te
    X_np = X_te.numpy()
    z1_np = z1_hat.numpy()
    y_np = y_hat.numpy()
    n_te = float(N_TEST_3B)
    iu, ju = np.triu_indices(DIM_3B, 1)

    # (a) End-to-end Stein-2 on (X_te, y_hat)
    T2_e2e = (X_np.T * y_np) @ X_np / n_te
    np.fill_diagonal(T2_e2e, 0.0)
    e2e_s2_max = float(np.max(np.abs(T2_e2e[iu, ju])))
    e2e_evals = np.sort(np.abs(np.linalg.eigvalsh(T2_e2e)))[::-1]
    e2e_s2_gap = float(e2e_evals[0] - e2e_evals[1])
    e2e_s2_top3 = set(int(i) for i in np.argsort(np.linalg.norm(T2_e2e, axis=1))[-3:].tolist())
    e2e_s2_triple_exact = float(e2e_s2_top3 == {a, b, c})

    # (b1) Step-1 Stein-2 on (X_te, z1_hat)
    T2_s1 = (X_np.T * z1_np) @ X_np / n_te
    np.fill_diagonal(T2_s1, 0.0)
    vals1 = np.abs(T2_s1[iu, ju])
    k1 = int(np.argmax(vals1))
    rec_ab = {int(iu[k1]), int(ju[k1])}
    s1_signal = float(vals1[k1])
    s1_noise_max = float(np.max(np.delete(vals1, k1)))
    s1_snr = float(s1_signal / (s1_noise_max + 1e-12))

    # (b2) Step-2 Stein-2 on ([z1_hat, X_te], y_hat)
    X_aug = np.column_stack([z1_np, X_np])
    T2_s2 = (X_aug.T * y_np) @ X_aug / n_te
    np.fill_diagonal(T2_s2, 0.0)
    iu2, ju2 = np.triu_indices(DIM_3B + 1, 1)
    vals2 = np.abs(T2_s2[iu2, ju2])
    k2 = int(np.argmax(vals2))
    u_star, v_star = int(iu2[k2]), int(ju2[k2])
    rec_c = (v_star - 1) if u_star == 0 else -1
    s2_signal = float(vals2[k2])
    s2_noise_max = float(np.max(np.delete(vals2, k2)))
    s2_snr = float(s2_signal / (s2_noise_max + 1e-12))

    ab_ok = float(rec_ab == {a, b})
    c_ok = float(rec_c == c)
    full_ok = float((rec_ab == {a, b}) and (rec_c == c))

    return {
        "seed": seed,
        "triple": [a, b, c],
        "param_count_e2e": int(sum(p.numel() for p in m_e2e.parameters())),
        "param_count_cot": int(sum(p.numel() for p in list(s1.parameters()) + list(s2.parameters()))),
        "e2e_train_acc": e2e_train_acc,
        "e2e_test_acc": e2e_test_acc,
        "cot_z1_test_acc": cot_z1_test_acc,
        "cot_y_train_acc": cot_y_train_acc,
        "cot_y_test_acc": cot_y_test_acc,
        "e2e_stein2_max_offdiag": e2e_s2_max,
        "e2e_stein2_eigengap": e2e_s2_gap,
        "e2e_stein2_triple_exact": e2e_s2_triple_exact,
        "midlayer_s1_recovered_ab": sorted(list(rec_ab)),
        "midlayer_s1_signal": s1_signal,
        "midlayer_s1_noise_max": s1_noise_max,
        "midlayer_s1_snr": s1_snr,
        "midlayer_ab_exact": ab_ok,
        "midlayer_s2_recovered_pair": [u_star, v_star],
        "midlayer_s2_recovered_c": rec_c,
        "midlayer_s2_signal": s2_signal,
        "midlayer_s2_noise_max": s2_noise_max,
        "midlayer_s2_snr": s2_snr,
        "midlayer_c_exact": c_ok,
        "midlayer_full_triple_exact": full_ok,
    }


def summarize_exp3b(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    e2e_acc = [r["e2e_test_acc"] for r in records]
    cot_acc = [r["cot_y_test_acc"] for r in records]
    z1_acc = [r["cot_z1_test_acc"] for r in records]
    diffs = [c - e for c, e in zip(cot_acc, e2e_acc)]
    wins = sum(1 for d in diffs if d > 0)
    losses = sum(1 for d in diffs if d < 0)
    p_sign = sign_test_one_sided_p(wins, losses)
    cot_ge_90_count = sum(1 for x in cot_acc if x >= 0.90)

    e2e_s2_exact = float(np.mean([r["e2e_stein2_triple_exact"] for r in records]))
    e2e_s2_max = float(np.mean([r["e2e_stein2_max_offdiag"] for r in records]))
    e2e_s2_gap = float(np.mean([r["e2e_stein2_eigengap"] for r in records]))

    ab_exact = float(np.mean([r["midlayer_ab_exact"] for r in records]))
    c_exact = float(np.mean([r["midlayer_c_exact"] for r in records]))
    full_exact = float(np.mean([r["midlayer_full_triple_exact"] for r in records]))
    s1_snr = float(np.mean([r["midlayer_s1_snr"] for r in records]))
    s2_snr = float(np.mean([r["midlayer_s2_snr"] for r in records]))

    h3_pass = (
        float(np.mean(cot_acc)) >= 0.90
        and cot_ge_90_count >= max(1, int(math.ceil(0.8 * len(records))))
        and float(np.mean(e2e_acc)) <= 0.70
        and float(np.mean(diffs)) >= 0.25
        and p_sign < 0.01
    )
    # Handle small dev split cleanly while using >=10/12 for N=12 heldout
    if len(records) == 12:
        h3_pass = h3_pass and (cot_ge_90_count >= 10)

    h4_pass = (
        e2e_s2_exact <= 0.10
        and e2e_s2_max <= 0.12
        and ab_exact >= 0.90
        and c_exact >= 0.90
        and full_exact >= 0.90
        and s1_snr >= 5.0
        and s2_snr >= 5.0
    )

    return {
        "n_seeds": len(records),
        "param_count_e2e": records[0]["param_count_e2e"],
        "param_count_cot": records[0]["param_count_cot"],
        "e2e_train_acc_mean": float(np.mean([r["e2e_train_acc"] for r in records])),
        "e2e_test_acc_mean": float(np.mean(e2e_acc)),
        "e2e_test_acc_std": float(np.std(e2e_acc)),
        "cot_z1_test_acc_mean": float(np.mean(z1_acc)),
        "cot_y_train_acc_mean": float(np.mean([r["cot_y_train_acc"] for r in records])),
        "cot_y_test_acc_mean": float(np.mean(cot_acc)),
        "cot_y_test_acc_std": float(np.std(cot_acc)),
        "cot_ge_0_90_count": cot_ge_90_count,
        "paired_diff_mean": float(np.mean(diffs)),
        "sign_test_wins": wins,
        "sign_test_losses": losses,
        "sign_test_p_one_sided": float(p_sign),
        "e2e_stein2_max_offdiag_mean": e2e_s2_max,
        "e2e_stein2_eigengap_mean": e2e_s2_gap,
        "e2e_stein2_triple_exact_mean": e2e_s2_exact,
        "midlayer_s1_signal_mean": float(np.mean([r["midlayer_s1_signal"] for r in records])),
        "midlayer_s1_noise_max_mean": float(np.mean([r["midlayer_s1_noise_max"] for r in records])),
        "midlayer_s1_snr_mean": s1_snr,
        "midlayer_ab_exact_mean": ab_exact,
        "midlayer_s2_signal_mean": float(np.mean([r["midlayer_s2_signal"] for r in records])),
        "midlayer_s2_noise_max_mean": float(np.mean([r["midlayer_s2_noise_max"] for r in records])),
        "midlayer_s2_snr_mean": s2_snr,
        "midlayer_c_exact_mean": c_exact,
        "midlayer_full_triple_exact_mean": full_exact,
        "verdicts": {
            "H3_cot_breaks_e2e_wall": "PASS" if h3_pass else "DEFEATED",
            "H4_midlayer_stein2_recovers_hidden_parity": "PASS" if h4_pass else "DEFEATED",
        },
    }


def write_freeze_spec() -> Dict[str, Any]:
    spec = {
        "protocol_version": PROTOCOL_VERSION,
        "code_sha256": {
            "PROTOCOL.md": sha256_file(LAB_DIR / "PROTOCOL.md"),
            "run_lab3.py": sha256_file(LAB_DIR / "run_lab3.py"),
        },
        "dev_seeds": DEV_SEEDS,
        "heldout_seeds_exp3a": HELDOUT_SEEDS_3A,
        "heldout_seeds_exp3b": HELDOUT_SEEDS_3B,
        "constants": {
            "DIMS_3A": DIMS_3A,
            "N_SAMPLES_3A": N_SAMPLES_3A,
            "N_SLICE_TIGHT_3A": N_SLICE_TIGHT_3A,
            "DIM_3B": DIM_3B,
            "N_TRAIN_3B": N_TRAIN_3B,
            "N_TEST_3B": N_TEST_3B,
            "EPOCHS_3B": EPOCHS_3B,
            "LR_3B": LR_3B,
            "WD_3B": WD_3B,
            "HIDDEN_E2E_3B": HIDDEN_E2E_3B,
            "HIDDEN_COT_STAGE_3B": HIDDEN_COT_STAGE_3B,
        },
    }
    with (LAB_DIR / "FREEZE-SPEC.json").open("w", encoding="utf-8") as f:
        json.dump(spec, f, indent=2)
        f.write("\n")
    return spec


def verify_freeze_spec() -> Dict[str, Any]:
    freeze_path = LAB_DIR / "FREEZE-SPEC.json"
    if not freeze_path.exists():
        raise RuntimeError("FREEZE-SPEC.json missing; run with --freeze before held-out evaluation.")
    with freeze_path.open("r", encoding="utf-8") as f:
        spec = json.load(f)
    for fname, expected in spec["code_sha256"].items():
        actual = sha256_file(LAB_DIR / fname)
        if actual != expected:
            raise RuntimeError(f"Freeze mismatch for {fname}: expected {expected}, got {actual}")
    return spec


def main() -> None:
    parser = argparse.ArgumentParser(description="Run pre-registered Experiment 3 lab.")
    parser.add_argument("--freeze", action="store_true", help="Write FREEZE-SPEC.json and exit.")
    parser.add_argument("--dev-only", action="store_true", help="Run dev seeds only (no heldout).")
    args = parser.parse_args()

    if args.freeze:
        spec = write_freeze_spec()
        print("Wrote FREEZE-SPEC.json:", json.dumps(spec["code_sha256"], indent=2))
        return

    t0 = time.perf_counter()
    if args.dev_only:
        seeds_3a = DEV_SEEDS
        seeds_3b = DEV_SEEDS
        freeze_info = {"mode": "dev_only"}
    else:
        spec = verify_freeze_spec()
        seeds_3a = HELDOUT_SEEDS_3A
        seeds_3b = HELDOUT_SEEDS_3B
        freeze_info = {
            "mode": "heldout",
            "verified_sha256": spec["code_sha256"],
        }

    exp3a_records: List[Dict[str, Any]] = []
    for d in DIMS_3A:
        for s in seeds_3a:
            exp3a_records.append(run_exp3a_seed_dim(s, d))
    exp3a_summary = summarize_exp3a(exp3a_records)

    exp3b_records: List[Dict[str, Any]] = []
    for s in seeds_3b:
        exp3b_records.append(run_exp3b_seed(s))
    exp3b_summary = summarize_exp3b(exp3b_records)

    elapsed = time.perf_counter() - t0
    all_verdicts = {
        **exp3a_summary["verdicts"],
        **exp3b_summary["verdicts"],
    }

    output = {
        "protocol_version": PROTOCOL_VERSION,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_verification": freeze_info,
        "runtime_seconds": round(elapsed, 3),
        "verdicts": all_verdicts,
        "exp3a": {
            "summary": exp3a_summary,
            "records": exp3a_records,
        },
        "exp3b": {
            "summary": exp3b_summary,
            "records": exp3b_records,
        },
    }

    out_name = "results_dev.json" if args.dev_only else "results.json"
    with (LAB_DIR / out_name).open("w", encoding="utf-8") as f:
        json.dump(output, f, indent=2)
        f.write("\n")

    print(f"Completed in {elapsed:.2f}s | Verdicts:", json.dumps(all_verdicts))


if __name__ == "__main__":
    main()
