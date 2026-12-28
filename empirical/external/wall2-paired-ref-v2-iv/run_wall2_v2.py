#!/usr/bin/env python3
"""WALL2-PAIRED-REF-V2-IV: 2-reference IV & balanced-block paired-reference benchmark.

Standing: external-world single-host macOS CPU/OS hardware timing benchmark ($0 GPU).
NOT datacenter GPU power telemetry or FlexHEG power/thermal data.

Pure Python 3.11+ standard library only; ZERO bare `assert` statements;
ZERO floats in fitting, estimator, or verdict logic (exact `fractions.Fraction`).

Usage:
  python3 -B -O empirical/external/wall2-paired-ref-v2-iv/run_wall2_v2.py --freeze
  formal/scripts/in_slot.sh python3 -B -O empirical/external/wall2-paired-ref-v2-iv/run_wall2_v2.py
"""
from __future__ import annotations

import datetime as dt
import gc
import hashlib
import json
import os
import platform
import random
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

EXPERIMENT_ID = "WALL2-PAIRED-REF-V2-IV"
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
REL_DIR = "empirical/external/wall2-paired-ref-v2-iv"

FREEZE_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_JSON_PATH = HERE / "status.json"

FROZEN_FILES: Tuple[str, ...] = (
    "PROTOCOL.md",
    "run_wall2_v2.py",
    "test_wall2_v2.py",
)

# Pre-registered constants (exact Fractions / ints only — ZERO floats)
C_VALUES_ALL: Tuple[int, ...] = (1, 2, 4, 8, 16, 32, 64, 128)
C_FIT_VALUES: Tuple[int, ...] = (4, 8, 16, 32, 64, 128)
KAPPA_GRID: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 50),
    Fraction(1, 20),
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(1, 1),
    Fraction(2, 1),
    Fraction(5, 1),
    Fraction(10, 1),
)
SIGNAL_BAND_LO = Fraction(4, 5)
SIGNAL_BAND_HI = Fraction(6, 5)
B_KILL = Fraction(1, 2500)  # Exact same threshold as V1 (0.0004 CV^2)
IV_MIN_R12_SQ = Fraction(1, 100)  # |corr(R1, R2)| >= 0.1 guard
SHRINK_TAU_SQ = Fraction(1, 4)  # Empirical-Bayes prior var (SD = 0.5 around 1.0)
QUIET_LOAD_PER_CPU = Fraction(1, 1)  # load_1m_max <= cpu_count
STRICT_QUIET_LOAD = Fraction(2, 1)  # Diagnostic only (load_1m_max <= 2.0)
MAD_CONSISTENCY_SCALE = Fraction(14826, 10000)  # 1 / Phi^-1(3/4) approx 1.4826

SEED = 20261229
PERM_SEED = 20261229 + 101
N_TRAIN = 96
N_HELDOUT = 128
N_SIG = 48
SIG_C = 16
INTER_REPEAT_SLEEP_S = 0.001  # 1 ms decorrelation gap
DELAYED_BLOCK_PAUSE_S = 1.0   # 1.0 s pause before asynchronous delayed burst
LOAD_SAMPLE_EVERY_BLOCKS = 16

# Exact same 2 workloads as V1
W1_BASE_ITERS = 600
W1_SIGNAL_EXTRA_ITERS = 150

W2_BUF_SIZE = 524288  # 512 KiB
W2_STRIDE = 256       # 2048 cache lines per pass
W2_BASE_PASSES = 2
W2_SIGNAL_EXTRA_PASSES = 1

WORKLOAD_ORDER: Tuple[str, ...] = ("int_hash_mix", "mem_stream_checksum")
PRIMARY_ESTIMATOR = "iv_two_ref"
ESTIMATOR_ORDER: Tuple[str, ...] = (
    "iv_two_ref",
    "shrunk_per_depth",
    "unit_sub",
    "ratio_baseline",
    "c1_ols_v1",
)
MODES: Tuple[str, ...] = ("paired", "delayed", "permuted")

# All 6 permutations of (0=T, 1=R1, 2=R2) for exact position & adjacency balance
TRIPLET_PERMS: Tuple[Tuple[int, int, int], ...] = (
    (0, 1, 2),
    (1, 2, 0),
    (2, 0, 1),
    (2, 1, 0),
    (1, 0, 2),
    (0, 2, 1),
)

V1_FREEZE_SPEC_REL = "empirical/external/wall2-paired-ref-v1/FREEZE-SPEC.json"
V1_RESULTS_JSON_REL = "empirical/external/wall2-paired-ref-v1/RESULTS.json"


# ---------------------------------------------------------------------------
# Exact Fraction math utilities (ZERO floats, ZERO bare asserts!)
# ---------------------------------------------------------------------------

def quantize_frac(x: Fraction, scale: int = 10**12) -> Fraction:
    """Pure-integer nearest-grid rational quantization (ZERO floats)."""
    if x >= 0:
        return Fraction((x.numerator * scale + x.denominator // 2) // x.denominator, scale)
    neg = -x
    return -Fraction((neg.numerator * scale + neg.denominator // 2) // neg.denominator, scale)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def frac_mean(xs: Sequence[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("frac_mean on empty sequence")
    return sum(xs, Fraction(0)) / len(xs)


def frac_median(xs: Sequence[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("frac_median on empty sequence")
    s = sorted(xs)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return s[mid]
    return (s[mid - 1] + s[mid]) / 2


def frac_trimmed_slice(xs: Sequence[Fraction], trim_num: int = 1, trim_den: int = 10) -> List[Fraction]:
    s = sorted(xs)
    n = len(s)
    k = (n * trim_num) // trim_den
    if k <= 0 or (n - 2 * k) < 2:
        return s
    return s[k : n - k]


def frac_trimmed_mean(xs: Sequence[Fraction], trim_num: int = 1, trim_den: int = 10) -> Fraction:
    return frac_mean(frac_trimmed_slice(xs, trim_num, trim_den))


def frac_mad_sq_scaled(xs: Sequence[Fraction]) -> Fraction:
    med = frac_median(xs)
    devs = [abs(x - med) for x in xs]
    mad = frac_median(devs)
    scaled = MAD_CONSISTENCY_SCALE * mad
    return scaled * scaled


def frac_hodges_lehmann(xs: Sequence[Fraction]) -> Fraction:
    """Exact Hodges-Lehmann location estimator (median of Walsh averages)."""
    n = len(xs)
    if n == 0:
        raise ValueError("frac_hodges_lehmann on empty sequence")
    s = sorted(xs)
    walsh: List[Fraction] = []
    for i in range(n):
        xi = s[i]
        for j in range(i, n):
            walsh.append((xi + s[j]) / 2)
    return frac_median(walsh)


def frac_sample_var(xs: Sequence[Fraction]) -> Fraction:
    n = len(xs)
    if n < 2:
        raise ValueError("frac_sample_var requires >= 2 samples")
    mu = frac_mean(xs)
    ss = sum((x - mu) * (x - mu) for x in xs)
    return ss / (n - 1)


def frac_sample_cov(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    n = len(xs)
    if n != len(ys) or n < 2:
        raise ValueError("frac_sample_cov requires equal length >= 2")
    mx = frac_mean(xs)
    my = frac_mean(ys)
    sp = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return sp / (n - 1)


def frac_r2(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    vx = frac_sample_var(xs)
    vy = frac_sample_var(ys)
    if vx <= 0 or vy <= 0:
        return Fraction(0)
    cov = frac_sample_cov(xs, ys)
    return (cov * cov) / (vx * vy)


def compute_robust_summary(xs: Sequence[Fraction], norm_denom: Fraction) -> Dict[str, Any]:
    mu = frac_mean(xs)
    var = frac_sample_var(xs)
    med = frac_median(xs)
    tmean = frac_trimmed_mean(xs, 1, 10)
    hl = frac_hodges_lehmann(xs)
    mad_sq = frac_mad_sq_scaled(xs)
    tslice = frac_trimmed_slice(xs, 1, 10)
    tvar = frac_sample_var(tslice) if len(tslice) >= 2 else var
    return {
        "mean": frac_str(mu),
        "mean_float": round(float(mu), 6),
        "median": frac_str(med),
        "median_float": round(float(med), 6),
        "trimmed_mean_10": frac_str(tmean),
        "trimmed_mean_10_float": round(float(tmean), 6),
        "hodges_lehmann": frac_str(hl),
        "hodges_lehmann_float": round(float(hl), 6),
        "var_norm": var / norm_denom,
        "mad_sq_scaled_norm": mad_sq / norm_denom,
        "trimmed_var_10_norm": tvar / norm_denom,
    }


def solve_linear_exact(
    mat: Sequence[Sequence[Fraction]],
    rhs: Sequence[Fraction],
) -> Optional[List[Fraction]]:
    """Gaussian elimination in exact Fraction arithmetic. Returns None if singular."""
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= d
        for row in range(n):
            if row != col and aug[row][col] != 0:
                factor = aug[row][col]
                for j in range(col, n + 1):
                    aug[row][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def fit_nnls_linear_basis(
    basis_rows: Sequence[Sequence[Fraction]],
    y_vals: Sequence[Fraction],
    weights: Sequence[Fraction],
) -> Tuple[Tuple[Fraction, ...], Fraction]:
    """Exact non-negative weighted least squares via active-subset enumeration."""
    p = len(basis_rows[0])
    n = len(y_vals)
    best_params: Optional[Tuple[Fraction, ...]] = None
    best_loss: Optional[Fraction] = None
    best_key: Optional[Tuple[Any, ...]] = None

    for mask in range(1 << p):
        cols = [k for k in range(p) if (mask >> k) & 1]
        if not cols:
            cand = tuple(Fraction(0) for _ in range(p))
        else:
            m = len(cols)
            ata = [[Fraction(0) for _ in range(m)] for _ in range(m)]
            aty = [Fraction(0) for _ in range(m)]
            for i in range(n):
                w = weights[i]
                row = basis_rows[i]
                yi = y_vals[i]
                for r_idx, rc in enumerate(cols):
                    wr = w * row[rc]
                    aty[r_idx] += wr * yi
                    for c_idx, cc in enumerate(cols):
                        ata[r_idx][c_idx] += wr * row[cc]
            sol = solve_linear_exact(ata, aty)
            if sol is None:
                continue
            if any(v < 0 for v in sol):
                continue
            full = [Fraction(0) for _ in range(p)]
            for idx, col in enumerate(cols):
                full[col] = sol[idx]
            cand = tuple(full)

        loss = Fraction(0)
        for i in range(n):
            pred = sum(basis_rows[i][k] * cand[k] for k in range(p))
            diff = pred - y_vals[i]
            loss += weights[i] * diff * diff

        key = (loss,) + tuple(reversed(cand))
        if best_key is None or key < best_key:
            best_key = key
            best_params = cand
            best_loss = loss

    if best_params is None or best_loss is None:
        raise RuntimeError("fit_nnls_linear_basis found no feasible active subset")
    return best_params, best_loss


def fit_three_param_model(
    c_to_var: Dict[int, Fraction],
    kappa_grid: Sequence[Fraction] = KAPPA_GRID,
) -> Dict[str, Any]:
    """Exact Fraction weighted NNLS fit of V(C) = a/C + s/(1+kappa*C) + b."""
    cs = sorted(c_to_var.keys())
    y_vals = [c_to_var[c] for c in cs]
    if any(v <= 0 for v in y_vals):
        weights = [Fraction(1) for _ in cs]
    else:
        weights = [Fraction(1) / (v * v) for v in y_vals]

    best: Optional[Tuple[Any, ...]] = None
    profile: List[Dict[str, Any]] = []
    for kappa in kappa_grid:
        basis = [
            (Fraction(1, c), Fraction(1) / (Fraction(1) + kappa * c), Fraction(1))
            for c in cs
        ]
        (a, s, b), loss = fit_nnls_linear_basis(basis, y_vals, weights)
        profile.append({
            "kappa": frac_str(kappa),
            "a": frac_str(a),
            "s": frac_str(s),
            "b": frac_str(b),
            "weighted_sse": frac_str(loss),
        })
        key = (loss, b, s, a, kappa)
        if best is None or key < best:
            best = (loss, b, s, a, kappa)

    if best is None:
        raise RuntimeError("fit_three_param_model evaluated empty kappa grid")
    loss, b, s, a, kappa = best

    basis2 = [(Fraction(1, c), Fraction(1)) for c in cs]
    (a2, b2), loss2 = fit_nnls_linear_basis(basis2, y_vals, weights)

    return {
        "a": a,
        "s": s,
        "b": b,
        "kappa": kappa,
        "weighted_sse": loss,
        "two_param": {
            "a": a2,
            "b": b2,
            "weighted_sse": loss2,
        },
        "profile": profile,
    }


def in_signal_band(ratio: Fraction) -> bool:
    return SIGNAL_BAND_LO <= ratio <= SIGNAL_BAND_HI


def ratio_v64_over_v4(c_to_var: Dict[int, Fraction]) -> Fraction:
    return c_to_var[64] / c_to_var[4] if c_to_var[4] > 0 else Fraction(0)


def ratio_v128_over_v4(c_to_var: Dict[int, Fraction]) -> Fraction:
    return c_to_var[128] / c_to_var[4] if c_to_var[4] > 0 else Fraction(0)


# ---------------------------------------------------------------------------
# Estimators (exact Fraction, ZERO floats!)
# ---------------------------------------------------------------------------

def fit_iv_two_ref_beta(
    ys: Sequence[Fraction],
    r1s: Sequence[Fraction],
    r2s: Sequence[Fraction],
    min_r12_sq: Fraction = IV_MIN_R12_SQ,
) -> Dict[str, Any]:
    """Opus 2-reference IV slope: beta = cov(y, R2) / cov(R1, R2).

    Guarded against near-zero or non-positive denominator: falls back to beta=0
    and sets guarded_fallback=True when Var(R1)==0, Var(R2)==0, Cov(R1,R2)<=0,
    or r12^2 < min_r12_sq. Raw diagnostics are always returned.
    """
    v1 = frac_sample_var(r1s)
    v2 = frac_sample_var(r2s)
    cov_12 = frac_sample_cov(r1s, r2s)
    cov_y2 = frac_sample_cov(ys, r2s)
    r12_sq = (cov_12 * cov_12) / (v1 * v2) if (v1 > 0 and v2 > 0) else Fraction(0)
    raw_beta = (cov_y2 / cov_12) if cov_12 != 0 else None

    if v1 <= 0 or v2 <= 0 or cov_12 <= 0 or r12_sq < min_r12_sq:
        return {
            "beta": Fraction(0),
            "guarded_fallback": True,
            "raw_beta": raw_beta,
            "cov_r1_r2": cov_12,
            "cov_y_r2": cov_y2,
            "r12_sq": r12_sq,
        }
    return {
        "beta": cov_y2 / cov_12,
        "guarded_fallback": False,
        "raw_beta": raw_beta,
        "cov_r1_r2": cov_12,
        "cov_y_r2": cov_y2,
        "r12_sq": r12_sq,
    }


def fit_shrunk_ols_beta(
    ys: Sequence[Fraction],
    r1s: Sequence[Fraction],
    tau_sq: Fraction = SHRINK_TAU_SQ,
) -> Dict[str, Any]:
    """Astra empirical-Bayes per-depth OLS slope shrunk toward prior beta0 = 1.

    beta_ols = cov(y, R1) / var(R1)
    se^2     = var(y - beta_ols * R1) / ((n - 2) * var(R1))
    w        = tau^2 / (tau^2 + se^2)
    beta     = w * beta_ols + (1 - w) * 1
    """
    n = len(ys)
    v1 = frac_sample_var(r1s)
    if v1 <= 0 or n < 3:
        return {
            "beta": Fraction(0),
            "beta_ols": Fraction(0),
            "se_sq": Fraction(0),
            "shrink_weight": Fraction(0),
            "guarded_fallback": True,
        }
    cov_y1 = frac_sample_cov(ys, r1s)
    beta_ols = cov_y1 / v1
    res = [y - beta_ols * r for y, r in zip(ys, r1s)]
    v_res = frac_sample_var(res)
    se_sq = v_res / ((n - 2) * v1)
    w = tau_sq / (tau_sq + se_sq) if (tau_sq + se_sq) > 0 else Fraction(1)
    beta = w * beta_ols + (Fraction(1) - w) * Fraction(1)
    return {
        "beta": beta,
        "beta_ols": beta_ols,
        "se_sq": se_sq,
        "shrink_weight": w,
        "guarded_fallback": False,
    }


def fit_ols_beta(ys: Sequence[Fraction], r1s: Sequence[Fraction]) -> Fraction:
    v1 = frac_sample_var(r1s)
    if v1 <= 0:
        return Fraction(0)
    return frac_sample_cov(ys, r1s) / v1


def eval_ratio_residuals(ys: Sequence[Fraction], r1s: Sequence[Fraction]) -> List[Fraction]:
    out: List[Fraction] = []
    for y, r in zip(ys, r1s):
        if r <= 0:
            raise ValueError("ratio_baseline encountered non-positive reference timing")
        out.append(quantize_frac(y / r, 10**12))
    return out


def eval_linear_residuals(
    ys: Sequence[Fraction],
    r1s: Sequence[Fraction],
    beta: Fraction,
) -> List[Fraction]:
    return [y - beta * r for y, r in zip(ys, r1s)]


def crossfit_linear_series(
    estimator: str,
    ys: Sequence[Fraction],
    r1s: Sequence[Fraction],
    r2s: Sequence[Fraction],
    fixed_beta: Optional[Fraction] = None,
) -> Dict[str, Any]:
    """2-fold interleaved cross-fitting (even vs odd indices) for zero in-sample optimism."""
    n = len(ys)
    even_idx = [i for i in range(n) if (i & 1) == 0]
    odd_idx = [i for i in range(n) if (i & 1) == 1]

    def _fit_subset(idxs: Sequence[int]) -> Dict[str, Any]:
        sy = [ys[i] for i in idxs]
        s1 = [r1s[i] for i in idxs]
        s2 = [r2s[i] for i in idxs]
        if estimator == "iv_two_ref":
            return fit_iv_two_ref_beta(sy, s1, s2)
        if estimator == "shrunk_per_depth":
            return fit_shrunk_ols_beta(sy, s1)
        b = Fraction(0) if fixed_beta is None else fixed_beta
        return {"beta": b, "guarded_fallback": False}

    fold0_fit = _fit_subset(even_idx)  # trained on even, applied to odd
    fold1_fit = _fit_subset(odd_idx)   # trained on odd, applied to even
    full_fit = _fit_subset(list(range(n)))

    b_for_odd = fold0_fit["beta"]
    b_for_even = fold1_fit["beta"]
    oof_res: List[Fraction] = []
    for i in range(n):
        b = b_for_even if (i & 1) == 0 else b_for_odd
        oof_res.append(ys[i] - b * r1s[i])

    return {
        "residuals": oof_res,
        "full_fit": full_fit,
        "fold0_beta": fold0_fit["beta"],
        "fold1_beta": fold1_fit["beta"],
        "fold0_fallback": bool(fold0_fit.get("guarded_fallback", False)),
        "fold1_fallback": bool(fold1_fit.get("guarded_fallback", False)),
        "full_fallback": bool(full_fit.get("guarded_fallback", False)),
    }


def eval_additive_signal_ratio(
    base_res: Sequence[Fraction],
    sig_res: Sequence[Fraction],
    delta: Fraction,
) -> Fraction:
    return (frac_mean(sig_res) - frac_mean(base_res)) / delta


def eval_additive_signal_ratio_median(
    base_res: Sequence[Fraction],
    sig_res: Sequence[Fraction],
    delta: Fraction,
) -> Fraction:
    return (frac_median(sig_res) - frac_median(base_res)) / delta


def eval_ratio_signal_recovery(
    base_q: Sequence[Fraction],
    sig_q: Sequence[Fraction],
    delta: Fraction,
    mu_train: Fraction,
) -> Fraction:
    return ((frac_mean(sig_q) - frac_mean(base_q)) * mu_train) / delta


def eval_ratio_signal_recovery_median(
    base_q: Sequence[Fraction],
    sig_q: Sequence[Fraction],
    delta: Fraction,
    mu_train: Fraction,
) -> Fraction:
    return ((frac_median(sig_q) - frac_median(base_q)) * mu_train) / delta


# ---------------------------------------------------------------------------
# Analytical checks (exact Fraction, ZERO floats!)
# ---------------------------------------------------------------------------

def run_analytical_checks() -> Dict[str, Any]:
    # 1. Shock residual non-false-kill on C_FIT = {4, 8, 16, 32, 64, 128}
    tg_values = (Fraction(1, 1), Fraction(1, 10), Fraction(1, 20), Fraction(1, 100))
    shock_rows = []
    shock_ok = True
    for tg in tg_values:
        c_vars = {c: Fraction(1) / (Fraction(1) + tg * c) for c in C_FIT_VALUES}
        fit = fit_three_param_model(c_vars)
        r_old = ratio_v64_over_v4(c_vars)
        ok = fit["b"] == Fraction(0) and fit["b"] <= B_KILL and fit["weighted_sse"] == Fraction(0)
        if not ok:
            shock_ok = False
        shock_rows.append({
            "theta_gamma": frac_str(tg),
            "r_v64_v4": frac_str(r_old),
            "fit_b": frac_str(fit["b"]),
            "fit_kappa": frac_str(fit["kappa"]),
            "weighted_sse": frac_str(fit["weighted_sse"]),
            "ok": ok,
        })

    # 2. Pure 1/C recovery, pure floor kill, mixed recovery on C_FIT
    pure_1c = {c: Fraction(1, c) for c in C_FIT_VALUES}
    fit_1c = fit_three_param_model(pure_1c)
    indep_ok = fit_1c["b"] == Fraction(0) and fit_1c["b"] <= B_KILL and fit_1c["weighted_sse"] == Fraction(0)

    floor_vars = {c: Fraction(1, 100) for c in C_FIT_VALUES}
    fit_floor = fit_three_param_model(floor_vars)
    floor_ok = fit_floor["b"] == Fraction(1, 100) and fit_floor["b"] > B_KILL and fit_floor["weighted_sse"] == Fraction(0)

    mixed_vars = {
        c: Fraction(1, 200) / c + Fraction(1, 50) / (Fraction(1) + Fraction(1, 20) * c) + Fraction(1, 1000)
        for c in C_FIT_VALUES
    }
    fit_mixed = fit_three_param_model(mixed_vars)
    mixed_ok = fit_mixed["b"] == Fraction(1, 1000) and fit_mixed["b"] > B_KILL and fit_mixed["weighted_sse"] == Fraction(0)

    # 3. Exact algebraic EIV consistency: IV recovers 1 while OLS attenuates (< 1)
    # Construct mutually orthogonal zero-mean factors Z, e_y, e_1, e_2 on 8 points (Hadamard rows)
    z8 = [Fraction(x) for x in (1, 1, 1, 1, -1, -1, -1, -1)]
    e1_8 = [Fraction(x) for x in (1, 1, -1, -1, 1, 1, -1, -1)]
    e2_8 = [Fraction(x) for x in (1, -1, 1, -1, 1, -1, 1, -1)]
    ey_8 = [Fraction(x) for x in (1, -1, -1, 1, -1, 1, 1, -1)]
    y_eiv = [a + b for a, b in zip(z8, ey_8)]
    r1_eiv = [a + b for a, b in zip(z8, e1_8)]
    r2_eiv = [a + b for a, b in zip(z8, e2_8)]
    iv_eiv = fit_iv_two_ref_beta(y_eiv, r1_eiv, r2_eiv)
    ols_eiv = fit_ols_beta(y_eiv, r1_eiv)
    eiv_ok = (
        (not iv_eiv["guarded_fallback"])
        and iv_eiv["beta"] == Fraction(1)
        and ols_eiv == Fraction(1, 2)
        and ols_eiv < Fraction(1)
    )

    # 4. Finite-tau OU collapse cap (continuity with V1)
    ou_cap = Fraction(1) * (1 + Fraction(10)) ** 2 / (4 * Fraction(10))
    m0 = Fraction(1, 2)
    ou_ok = ou_cap == Fraction(121, 40)
    prev_j: Optional[Fraction] = None
    for c_val in (100, 1000, 10000, 1000000, 1000000000):
        cf = Fraction(c_val)
        jv = (cf * m0 * ou_cap) / (cf * m0 + ou_cap)
        if not (jv < ou_cap and (prev_j is None or jv > prev_j)):
            ou_ok = False
        prev_j = jv

    gate_b = bool(shock_ok and indep_ok and floor_ok and mixed_ok and eiv_ok and ou_ok)
    return {
        "gate_b_analytical_pass": gate_b,
        "shock_residual_checks": shock_rows,
        "pure_1_over_c_ok": indep_ok,
        "pure_floor_ok": floor_ok,
        "mixed_model_ok": mixed_ok,
        "eiv_consistency_check": {
            "iv_beta": frac_str(iv_eiv["beta"]),
            "iv_r12_sq": frac_str(iv_eiv["r12_sq"]),
            "iv_guarded_fallback": bool(iv_eiv["guarded_fallback"]),
            "ols_beta_attenuated": frac_str(ols_eiv),
            "ok": eiv_ok,
        },
        "ou_finite_tau_cap": {
            "exact_cap": frac_str(ou_cap),
            "exact_cap_float": round(float(ou_cap), 6),
            "ok": ou_ok,
        },
    }


# ---------------------------------------------------------------------------
# Deterministic CPU workloads (identical to V1)
# ---------------------------------------------------------------------------

def make_workloads() -> Dict[str, Tuple[Callable[[int], int], int, int]]:
    def int_hash_mix(iters: int) -> int:
        x = 0x9E3779B97F4A7C15
        mask = 0xFFFFFFFFFFFFFFFF
        for i in range(iters):
            x = (x ^ ((x << 13) & mask)) ^ (x >> 7)
            x = ((x * 0xBF58476D1CE4E5B9) & mask) + i
            x &= mask
        return x

    buf = bytearray((i * 131 + 17) & 0xFF for i in range(W2_BUF_SIZE))
    mv = memoryview(buf)
    buf_len = len(mv)

    def mem_stream_checksum(passes: int) -> int:
        acc = 0
        for p in range(passes):
            start = (p * 37) & (W2_STRIDE - 1)
            for idx in range(start, buf_len, W2_STRIDE):
                acc = (acc + mv[idx]) & 0xFFFFFFFF
        return acc

    return {
        "int_hash_mix": (int_hash_mix, W1_BASE_ITERS, W1_SIGNAL_EXTRA_ITERS),
        "mem_stream_checksum": (mem_stream_checksum, W2_BASE_PASSES, W2_SIGNAL_EXTRA_PASSES),
    }


def time_triplet_sum_ns(
    fn: Callable[[int], int],
    target_arg: int,
    ref1_arg: int,
    ref2_arg: int,
    count: int,
    perm_offset: int,
) -> Tuple[int, int, int, int]:
    """Collect `count` balanced interleaved (T, R1, R2) triplets in integer ns."""
    args = (target_arg, ref1_arg, ref2_arg)
    sums = [0, 0, 0]
    sink = 0
    pc = time.perf_counter_ns
    for j in range(count):
        perm = TRIPLET_PERMS[(j + perm_offset) % 6]
        t0 = pc()
        sink ^= fn(args[perm[0]])
        t1 = pc()
        sink ^= fn(args[perm[1]])
        t2 = pc()
        sink ^= fn(args[perm[2]])
        t3 = pc()
        sums[perm[0]] += t1 - t0
        sums[perm[1]] += t2 - t1
        sums[perm[2]] += t3 - t2
    return sums[0], sums[1], sums[2], sink


def time_ref_pair_sum_ns(
    fn: Callable[[int], int],
    ref_arg: int,
    count: int,
) -> Tuple[int, int, int]:
    """Collect `count` interleaved (R1, R2) asynchronous delayed reference pairs."""
    sum1 = 0
    sum2 = 0
    sink = 0
    pc = time.perf_counter_ns
    for j in range(count):
        if (j & 1) == 0:
            t0 = pc()
            sink ^= fn(ref_arg)
            t1 = pc()
            sink ^= fn(ref_arg)
            t2 = pc()
            sum1 += t1 - t0
            sum2 += t2 - t1
        else:
            t0 = pc()
            sink ^= fn(ref_arg)
            t1 = pc()
            sink ^= fn(ref_arg)
            t2 = pc()
            sum2 += t1 - t0
            sum1 += t2 - t1
    return sum1, sum2, sink


def time_single_sum_ns(fn: Callable[[int], int], arg: int, count: int) -> Tuple[int, int]:
    total = 0
    sink = 0
    pc = time.perf_counter_ns
    for _ in range(count):
        t0 = pc()
        sink ^= fn(arg)
        t1 = pc()
        total += t1 - t0
    return total, sink


# ---------------------------------------------------------------------------
# Verdict logic (exact Fraction, ZERO floats!)
# ---------------------------------------------------------------------------

def load_sample_to_hundredths(raw_load_1m: float) -> int:
    """Convert boundary OS load-average reading to integer hundredths."""
    return int(round(raw_load_1m * 100.0))


def sample_load_record(stage: str) -> Dict[str, Any]:
    vals = os.getloadavg() if hasattr(os, "getloadavg") else (0.0, 0.0, 0.0)
    return {
        "stage": stage,
        "ts_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "load_1m": round(vals[0], 2),
        "load_5m": round(vals[1], 2),
        "load_15m": round(vals[2], 2),
        "load_1m_hundredths": load_sample_to_hundredths(vals[0]),
    }


def compute_unconditional_verdict(
    gate_a_pass: bool,
    gate_b_pass: bool,
    gate_c_by_workload: Dict[str, bool],
) -> str:
    passes = [bool(gate_c_by_workload[w]) for w in WORKLOAD_ORDER]
    if gate_a_pass and gate_b_pass and all(passes):
        return "PASS"
    if gate_a_pass and gate_b_pass and any(passes):
        return "MIXED"
    return "DEFEATED"


def compute_study_verdicts(
    unconditional_verdict: str,
    max_load_1m_hundredths: int,
    cpu_count: int,
) -> Dict[str, Any]:
    max_load_frac = Fraction(max_load_1m_hundredths, 100)
    quiet_limit = QUIET_LOAD_PER_CPU * cpu_count
    host_load_confounded = max_load_frac > quiet_limit
    strictly_quiet = max_load_frac <= STRICT_QUIET_LOAD
    if host_load_confounded:
        study_verdict = "HOST_LOAD_CONFOUNDED"
        status_manifest_verdict = "INCONCLUSIVE"
    else:
        study_verdict = unconditional_verdict
        status_manifest_verdict = unconditional_verdict
    return {
        "host_load_confounded": host_load_confounded,
        "strictly_quiet_le_2": strictly_quiet,
        "max_load_1m": frac_str(max_load_frac),
        "quiet_limit": frac_str(quiet_limit),
        "unconditional_gate_verdict": unconditional_verdict,
        "study_verdict": study_verdict,
        "status_manifest_verdict": status_manifest_verdict,
    }


# ---------------------------------------------------------------------------
# Serialization helpers
# ---------------------------------------------------------------------------

def serialize_fit(fit: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "a": frac_str(fit["a"]),
        "s": frac_str(fit["s"]),
        "b": frac_str(fit["b"]),
        "kappa": frac_str(fit["kappa"]),
        "weighted_sse": frac_str(fit["weighted_sse"]),
        "a_float": round(float(fit["a"]), 9),
        "s_float": round(float(fit["s"]), 9),
        "b_float": round(float(fit["b"]), 9),
        "kappa_float": round(float(fit["kappa"]), 6),
        "weighted_sse_float": round(float(fit["weighted_sse"]), 9),
        "two_param_b": frac_str(fit["two_param"]["b"]),
        "two_param_b_float": round(float(fit["two_param"]["b"]), 9),
    }


def serialize_mode_eval(
    v_norm: Dict[int, Fraction],
    v_norm_mad: Dict[int, Fraction],
    v_norm_trim10: Dict[int, Fraction],
    depth_meta: Dict[int, Dict[str, Any]],
) -> Dict[str, Any]:
    fit_map = {c: quantize_frac(v_norm[c], 10**12) for c in C_FIT_VALUES}
    mad_fit_map = {c: quantize_frac(v_norm_mad[c], 10**12) for c in C_FIT_VALUES}
    fit3 = fit_three_param_model(fit_map)
    fit_mad = fit_three_param_model(mad_fit_map)
    return {
        "v_norm": {str(c): frac_str(fit_map[c] if c in fit_map else quantize_frac(v_norm[c], 10**12)) for c in C_VALUES_ALL},
        "v_norm_float": {str(c): round(float(v_norm[c]), 9) for c in C_VALUES_ALL},
        "v_norm_mad_sq_float": {str(c): round(float(v_norm_mad[c]), 9) for c in C_VALUES_ALL},
        "v_norm_trim10_float": {str(c): round(float(v_norm_trim10[c]), 9) for c in C_VALUES_ALL},
        "r_v64_v4_float": round(float(ratio_v64_over_v4(v_norm)), 6),
        "r_v128_v4_float": round(float(ratio_v128_over_v4(v_norm)), 6),
        "fit_3param_c4_128": serialize_fit(fit3),
        "fit_3param_mad_diag_c4_128": serialize_fit(fit_mad),
        "per_depth": depth_meta,
        "b_fit": fit3["b"],
    }


def evaluate_series_for_estimator(
    estimator: str,
    y_ho: Dict[int, List[Fraction]],
    r1_ho: Dict[int, List[Fraction]],
    r2_ho: Dict[int, List[Fraction]],
    mu_train: Fraction,
    c1_ols_beta: Fraction,
) -> Dict[str, Any]:
    denom = mu_train * mu_train
    v_norm: Dict[int, Fraction] = {}
    v_norm_mad: Dict[int, Fraction] = {}
    v_norm_trim10: Dict[int, Fraction] = {}
    depth_meta: Dict[int, Dict[str, Any]] = {}

    for c in C_VALUES_ALL:
        ys = y_ho[c]
        r1s = r1_ho[c]
        r2s = r2_ho[c]
        if estimator == "ratio_baseline":
            res = eval_ratio_residuals(ys, r1s)
            rs = compute_robust_summary(res, Fraction(1))
            meta: Dict[str, Any] = {
                "beta_full": "ratio(y/R1)",
                "guarded_fallback": False,
                "residual_mean_float": rs["mean_float"],
                "residual_median_float": rs["median_float"],
                "residual_trim10_float": rs["trimmed_mean_10_float"],
                "residual_hl_float": rs["hodges_lehmann_float"],
            }
        else:
            fixed_b: Optional[Fraction] = None
            if estimator == "unit_sub":
                fixed_b = Fraction(1)
            elif estimator == "c1_ols_v1":
                fixed_b = c1_ols_beta
            elif estimator == "unpaired":
                fixed_b = Fraction(0)
            cf = crossfit_linear_series(estimator, ys, r1s, r2s, fixed_beta=fixed_b)
            res = cf["residuals"]
            rs = compute_robust_summary(res, denom)
            ff = cf["full_fit"]
            meta = {
                "beta_full": frac_str(ff["beta"]),
                "beta_full_float": round(float(ff["beta"]), 6),
                "fold0_beta_float": round(float(cf["fold0_beta"]), 6),
                "fold1_beta_float": round(float(cf["fold1_beta"]), 6),
                "guarded_fallback_full": cf["full_fallback"],
                "guarded_fallback_folds": [cf["fold0_fallback"], cf["fold1_fallback"]],
                "residual_median_float": rs["median_float"],
                "residual_trim10_float": rs["trimmed_mean_10_float"],
                "residual_hl_float": rs["hodges_lehmann_float"],
            }
            if estimator == "iv_two_ref":
                meta["cov_r1_r2_full"] = frac_str(quantize_frac(ff["cov_r1_r2"], 10**6))
                meta["r12_sq_full_float"] = round(float(ff["r12_sq"]), 6)
                meta["raw_beta_full_float"] = (
                    round(float(ff["raw_beta"]), 6) if ff["raw_beta"] is not None else None
                )
            elif estimator == "shrunk_per_depth":
                meta["beta_ols_full_float"] = round(float(ff["beta_ols"]), 6)
                meta["shrink_weight_full_float"] = round(float(ff["shrink_weight"]), 6)

        v_norm[c] = rs["var_norm"]
        v_norm_mad[c] = rs["mad_sq_scaled_norm"]
        v_norm_trim10[c] = rs["trimmed_var_10_norm"]
        depth_meta[str(c)] = meta

    return serialize_mode_eval(v_norm, v_norm_mad, v_norm_trim10, depth_meta)


# ---------------------------------------------------------------------------
# Hardware execution
# ---------------------------------------------------------------------------

def run_hardware_collection() -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    workloads = make_workloads()
    rng = random.Random(SEED)
    perm_rng = random.Random(PERM_SEED)
    load_samples: List[Dict[str, Any]] = [sample_load_record("start")]

    # Untimed warm-up
    for wname in WORKLOAD_ORDER:
        fn, base_arg, _ = workloads[wname]
        for _ in range(32):
            fn(base_arg)

    t_start_ns = time.perf_counter_ns()
    sink = 0
    was_gc = gc.isenabled()

    # 1. Separate C=1 train split (N_TRAIN=96 balanced triplets per workload)
    train_data: Dict[str, Dict[str, List[Fraction]]] = {
        w: {"y": [], "r1": [], "r2": []} for w in WORKLOAD_ORDER
    }
    gc.disable()
    try:
        for r in range(N_TRAIN):
            order = list(WORKLOAD_ORDER)
            rng.shuffle(order)
            for w in order:
                fn, base_arg, _ = workloads[w]
                poff = rng.randrange(6)
                st, s1, s2, sk = time_triplet_sum_ns(fn, base_arg, base_arg, base_arg, 1, poff)
                sink ^= sk
                train_data[w]["y"].append(Fraction(st, 1))
                train_data[w]["r1"].append(Fraction(s1, 1))
                train_data[w]["r2"].append(Fraction(s2, 1))
    finally:
        if was_gc:
            gc.enable()
    load_samples.append(sample_load_record("after_train"))

    # 2. Held-out balanced randomized blocks across all (workload, C)
    heldout_y: Dict[str, Dict[int, List[Fraction]]] = {w: {c: [] for c in C_VALUES_ALL} for w in WORKLOAD_ORDER}
    heldout_r1: Dict[str, Dict[int, List[Fraction]]] = {w: {c: [] for c in C_VALUES_ALL} for w in WORKLOAD_ORDER}
    heldout_r2: Dict[str, Dict[int, List[Fraction]]] = {w: {c: [] for c in C_VALUES_ALL} for w in WORKLOAD_ORDER}

    base_block: List[Tuple[str, int]] = [(w, c) for w in WORKLOAD_ORDER for c in C_VALUES_ALL]
    block_orders: List[List[Tuple[str, int]]] = []
    for _ in range(N_HELDOUT):
        blk = list(base_block)
        rng.shuffle(blk)
        block_orders.append(blk)

    gc.disable()
    try:
        for b_idx, blk in enumerate(block_orders):
            if b_idx > 0 and (b_idx % LOAD_SAMPLE_EVERY_BLOCKS) == 0:
                load_samples.append(sample_load_record(f"heldout_block_{b_idx}"))
            for w, c in blk:
                time.sleep(INTER_REPEAT_SLEEP_S)
                fn, base_arg, _ = workloads[w]
                poff = rng.randrange(6)
                st, s1, s2, sk = time_triplet_sum_ns(fn, base_arg, base_arg, base_arg, c, poff)
                sink ^= sk
                heldout_y[w][c].append(Fraction(st, c))
                heldout_r1[w][c].append(Fraction(s1, c))
                heldout_r2[w][c].append(Fraction(s2, c))
    finally:
        if was_gc:
            gc.enable()
    load_samples.append(sample_load_record("after_heldout"))

    # 3. Asynchronous delayed reference burst after explicit 1.0 s pause
    time.sleep(DELAYED_BLOCK_PAUSE_S)
    delayed_r1: Dict[str, Dict[int, List[Fraction]]] = {w: {c: [] for c in C_VALUES_ALL} for w in WORKLOAD_ORDER}
    delayed_r2: Dict[str, Dict[int, List[Fraction]]] = {w: {c: [] for c in C_VALUES_ALL} for w in WORKLOAD_ORDER}

    gc.disable()
    try:
        for blk in block_orders:
            for w, c in blk:
                time.sleep(INTER_REPEAT_SLEEP_S)
                fn, base_arg, _ = workloads[w]
                s1, s2, sk = time_ref_pair_sum_ns(fn, base_arg, c)
                sink ^= sk
                delayed_r1[w][c].append(Fraction(s1, c))
                delayed_r2[w][c].append(Fraction(s2, c))
    finally:
        if was_gc:
            gc.enable()
    load_samples.append(sample_load_record("after_delayed"))

    # 4. Signal-survival checks (balanced blocks at SIG_C=16)
    sig_kinds = ("base", "sig", "both_injected", "cal_base", "cal_sig")
    sig_data: Dict[str, Dict[str, List[Fraction]]] = {
        w: {
            "base_y": [], "base_r1": [], "base_r2": [],
            "sig_y": [], "sig_r1": [], "sig_r2": [],
            "both_y": [], "both_r1": [], "both_r2": [],
            "cal_base": [], "cal_sig": [],
        }
        for w in WORKLOAD_ORDER
    }

    gc.disable()
    try:
        for _ in range(N_SIG):
            sig_blk = [(w, k) for w in WORKLOAD_ORDER for k in sig_kinds]
            rng.shuffle(sig_blk)
            for w, kind in sig_blk:
                time.sleep(INTER_REPEAT_SLEEP_S)
                fn, base_arg, extra_arg = workloads[w]
                sig_arg = base_arg + extra_arg
                poff = rng.randrange(6)
                if kind == "base":
                    st, s1, s2, sk = time_triplet_sum_ns(fn, base_arg, base_arg, base_arg, SIG_C, poff)
                    sig_data[w]["base_y"].append(Fraction(st, SIG_C))
                    sig_data[w]["base_r1"].append(Fraction(s1, SIG_C))
                    sig_data[w]["base_r2"].append(Fraction(s2, SIG_C))
                elif kind == "sig":
                    st, s1, s2, sk = time_triplet_sum_ns(fn, sig_arg, base_arg, base_arg, SIG_C, poff)
                    sig_data[w]["sig_y"].append(Fraction(st, SIG_C))
                    sig_data[w]["sig_r1"].append(Fraction(s1, SIG_C))
                    sig_data[w]["sig_r2"].append(Fraction(s2, SIG_C))
                elif kind == "both_injected":
                    st, s1, s2, sk = time_triplet_sum_ns(fn, sig_arg, sig_arg, sig_arg, SIG_C, poff)
                    sig_data[w]["both_y"].append(Fraction(st, SIG_C))
                    sig_data[w]["both_r1"].append(Fraction(s1, SIG_C))
                    sig_data[w]["both_r2"].append(Fraction(s2, SIG_C))
                elif kind == "cal_base":
                    st, sk = time_single_sum_ns(fn, base_arg, SIG_C)
                    sig_data[w]["cal_base"].append(Fraction(st, SIG_C))
                else:
                    st, sk = time_single_sum_ns(fn, sig_arg, SIG_C)
                    sig_data[w]["cal_sig"].append(Fraction(st, SIG_C))
                sink ^= sk
    finally:
        if was_gc:
            gc.enable()
    load_samples.append(sample_load_record("end"))

    elapsed_s = (time.perf_counter_ns() - t_start_ns) / 1_000_000_000.0

    # 5. Exact Fraction analysis across all estimators and controls
    workload_results: Dict[str, Any] = {}
    est_gate_a: Dict[str, bool] = {e: True for e in ESTIMATOR_ORDER}
    est_gate_c: Dict[str, Dict[str, bool]] = {e: {} for e in ESTIMATOR_ORDER}

    for w in WORKLOAD_ORDER:
        y_tr = train_data[w]["y"]
        r1_tr = train_data[w]["r1"]
        r2_tr = train_data[w]["r2"]
        mu_tr = frac_mean(y_tr)
        c1_ols_beta = fit_ols_beta(y_tr, r1_tr)
        r2_tr_y_r1 = frac_r2(y_tr, r1_tr)
        r2_tr_r1_r2 = frac_r2(r1_tr, r2_tr)
        r2_ho_64_y_r1 = frac_r2(heldout_y[w][64], heldout_r1[w][64])
        r2_ho_64_r1_r2 = frac_r2(heldout_r1[w][64], heldout_r2[w][64])
        r2_ho_128_y_r1 = frac_r2(heldout_y[w][128], heldout_r1[w][128])
        r2_ho_128_r1_r2 = frac_r2(heldout_r1[w][128], heldout_r2[w][128])

        # Independent Fisher-Yates permutations for R1 and R2 per depth
        perm_r1: Dict[int, List[Fraction]] = {}
        perm_r2: Dict[int, List[Fraction]] = {}
        for c in C_VALUES_ALL:
            p1 = list(heldout_r1[w][c])
            p2 = list(heldout_r2[w][c])
            perm_rng.shuffle(p1)
            perm_rng.shuffle(p2)
            perm_r1[c] = p1
            perm_r2[c] = p2

        # Unpaired baseline (shared across all estimators)
        unpaired_eval = evaluate_series_for_estimator(
            "unpaired", heldout_y[w], heldout_r1[w], heldout_r2[w], mu_tr, c1_ols_beta
        )
        b_unp = unpaired_eval.pop("b_fit")

        # Per-estimator evaluation across paired, delayed, permuted
        est_results: Dict[str, Any] = {}
        sd = sig_data[w]
        delta_cal = frac_mean(sd["cal_sig"]) - frac_mean(sd["cal_base"])
        delta_cal_med = frac_median(sd["cal_sig"]) - frac_median(sd["cal_base"])
        delta_ns_int = max(1, int(mu_tr) // 4)
        delta_ns = Fraction(delta_ns_int, 1)

        # Full-sample C=16 betas (disjoint from sig_data) for signal-survival checks
        iv_16 = fit_iv_two_ref_beta(heldout_y[w][SIG_C], heldout_r1[w][SIG_C], heldout_r2[w][SIG_C])
        sh_16 = fit_shrunk_ols_beta(heldout_y[w][SIG_C], heldout_r1[w][SIG_C])
        beta_for_sig: Dict[str, Optional[Fraction]] = {
            "iv_two_ref": iv_16["beta"],
            "shrunk_per_depth": sh_16["beta"],
            "unit_sub": Fraction(1),
            "ratio_baseline": None,
            "c1_ols_v1": c1_ols_beta,
        }

        for est in ESTIMATOR_ORDER:
            ev_pair = evaluate_series_for_estimator(
                est, heldout_y[w], heldout_r1[w], heldout_r2[w], mu_tr, c1_ols_beta
            )
            ev_del = evaluate_series_for_estimator(
                est, heldout_y[w], delayed_r1[w], delayed_r2[w], mu_tr, c1_ols_beta
            )
            ev_perm = evaluate_series_for_estimator(
                est, heldout_y[w], perm_r1, perm_r2, mu_tr, c1_ols_beta
            )
            b_pair = ev_pair.pop("b_fit")
            b_del = ev_del.pop("b_fit")
            b_perm = ev_perm.pop("b_fit")

            gc_lt_unp = b_pair < b_unp
            gc_lt_del = b_pair < b_del
            gc_lt_perm = b_pair < b_perm
            gc_le_kill = b_pair <= B_KILL
            gc_pass = bool(gc_lt_unp and gc_lt_del and gc_lt_perm and gc_le_kill)
            est_gate_c[est][w] = gc_pass

            # Signal survival (Gate a)
            if est == "ratio_baseline":
                bq = eval_ratio_residuals(sd["base_y"], sd["base_r1"])
                sq = eval_ratio_residuals(sd["sig_y"], sd["sig_r1"])
                cq = eval_ratio_residuals(sd["both_y"], sd["both_r1"])
                rho_real = eval_ratio_signal_recovery(bq, sq, delta_cal, mu_tr)
                rho_real_contam = eval_ratio_signal_recovery(bq, cq, delta_cal, mu_tr)
                rho_real_med = (
                    eval_ratio_signal_recovery_median(bq, sq, delta_cal_med, mu_tr)
                    if delta_cal_med > 0
                    else Fraction(0)
                )
                rho_real_contam_med = (
                    eval_ratio_signal_recovery_median(bq, cq, delta_cal_med, mu_tr)
                    if delta_cal_med > 0
                    else Fraction(0)
                )
                ho_bq = eval_ratio_residuals(heldout_y[w][SIG_C], heldout_r1[w][SIG_C])
                ho_pos = eval_ratio_residuals(
                    [y + delta_ns for y in heldout_y[w][SIG_C]], heldout_r1[w][SIG_C]
                )
                ho_con = eval_ratio_residuals(
                    [y + delta_ns for y in heldout_y[w][SIG_C]],
                    [r + delta_ns for r in heldout_r1[w][SIG_C]],
                )
                rho_exact = eval_ratio_signal_recovery(ho_bq, ho_pos, delta_ns, mu_tr)
                rho_exact_contam = eval_ratio_signal_recovery(ho_bq, ho_con, delta_ns, mu_tr)
            else:
                bs = beta_for_sig[est]
                b_val = Fraction(0) if bs is None else bs
                br = eval_linear_residuals(sd["base_y"], sd["base_r1"], b_val)
                sr = eval_linear_residuals(sd["sig_y"], sd["sig_r1"], b_val)
                cr = eval_linear_residuals(sd["both_y"], sd["both_r1"], b_val)
                rho_real = eval_additive_signal_ratio(br, sr, delta_cal)
                rho_real_contam = eval_additive_signal_ratio(br, cr, delta_cal)
                rho_real_med = (
                    eval_additive_signal_ratio_median(br, sr, delta_cal_med)
                    if delta_cal_med > 0
                    else Fraction(0)
                )
                rho_real_contam_med = (
                    eval_additive_signal_ratio_median(br, cr, delta_cal_med)
                    if delta_cal_med > 0
                    else Fraction(0)
                )
                ho_br = eval_linear_residuals(heldout_y[w][SIG_C], heldout_r1[w][SIG_C], b_val)
                ho_pos = eval_linear_residuals(
                    [y + delta_ns for y in heldout_y[w][SIG_C]], heldout_r1[w][SIG_C], b_val
                )
                ho_con = eval_linear_residuals(
                    [y + delta_ns for y in heldout_y[w][SIG_C]],
                    [r + delta_ns for r in heldout_r1[w][SIG_C]],
                    b_val,
                )
                rho_exact = eval_additive_signal_ratio(ho_br, ho_pos, delta_ns)
                rho_exact_contam = eval_additive_signal_ratio(ho_br, ho_con, delta_ns)

            sig_pass = (
                in_signal_band(rho_real)
                and in_signal_band(rho_exact)
                and (not in_signal_band(rho_real_contam))
                and (not in_signal_band(rho_exact_contam))
            )
            if not sig_pass:
                est_gate_a[est] = False

            est_results[est] = {
                "paired": ev_pair,
                "delayed": ev_del,
                "permuted": ev_perm,
                "gate_c": {
                    "pass": gc_pass,
                    "b_paired_lt_b_unpaired": gc_lt_unp,
                    "b_paired_lt_b_delayed": gc_lt_del,
                    "b_paired_lt_b_permuted": gc_lt_perm,
                    "b_paired_le_b_kill": gc_le_kill,
                    "b_paired": frac_str(b_pair),
                    "b_paired_float": round(float(b_pair), 9),
                    "b_delayed_float": round(float(b_del), 9),
                    "b_permuted_float": round(float(b_perm), 9),
                    "b_unpaired_float": round(float(b_unp), 9),
                },
                "signal_survival": {
                    "pass": sig_pass,
                    "beta_used": (
                        "ratio(y/R1)" if beta_for_sig[est] is None else frac_str(beta_for_sig[est])  # type: ignore[arg-type]
                    ),
                    "rho_real_pos": frac_str(rho_real),
                    "rho_real_pos_float": round(float(rho_real), 6),
                    "rho_real_pos_in_band": in_signal_band(rho_real),
                    "rho_real_contam_neg": frac_str(rho_real_contam),
                    "rho_real_contam_neg_float": round(float(rho_real_contam), 6),
                    "rho_real_contam_neg_rejected": not in_signal_band(rho_real_contam),
                    "rho_real_pos_median_diag_float": round(float(rho_real_med), 6),
                    "rho_real_contam_median_diag_float": round(float(rho_real_contam_med), 6),
                    "rho_exact_pos": frac_str(rho_exact),
                    "rho_exact_pos_float": round(float(rho_exact), 6),
                    "rho_exact_pos_in_band": in_signal_band(rho_exact),
                    "rho_exact_contam_neg": frac_str(rho_exact_contam),
                    "rho_exact_contam_neg_float": round(float(rho_exact_contam), 6),
                    "rho_exact_contam_neg_rejected": not in_signal_band(rho_exact_contam),
                },
            }

        workload_results[w] = {
            "mu_train_ns": frac_str(mu_tr),
            "mu_train_us": round(float(mu_tr) / 1000.0, 3),
            "delta_cal_us": round(float(delta_cal) / 1000.0, 3),
            "delta_cal_median_us": round(float(delta_cal_med) / 1000.0, 3),
            "delta_ns_exact": delta_ns_int,
            "c1_ols_beta_float": round(float(c1_ols_beta), 6),
            "r2_train_c1_y_r1_float": round(float(r2_tr_y_r1), 6),
            "r2_train_c1_r1_r2_float": round(float(r2_tr_r1_r2), 6),
            "r2_heldout_c64_y_r1_float": round(float(r2_ho_64_y_r1), 6),
            "r2_heldout_c64_r1_r2_float": round(float(r2_ho_64_r1_r2), 6),
            "r2_heldout_c128_y_r1_float": round(float(r2_ho_128_y_r1), 6),
            "r2_heldout_c128_r1_r2_float": round(float(r2_ho_128_r1_r2), 6),
            "unpaired": unpaired_eval,
            "estimators": est_results,
        }

    return (
        {
            "elapsed_seconds": round(elapsed_s, 3),
            "sink_xor": sink & 0xFFFFFFFF,
            "gate_a_by_estimator": est_gate_a,
            "gate_c_by_estimator": est_gate_c,
            "workloads": workload_results,
        },
        load_samples,
    )


# ---------------------------------------------------------------------------
# Hashing, freezing, status.json (matching empirical-verdict-manifest/v1)
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_manifest_sha256(manifest: Dict[str, Any]) -> str:
    payload = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def git_head_short() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=HERE, text=True, stderr=subprocess.DEVNULL
        ).strip()
    except Exception:
        return "unknown"


def write_freeze_spec() -> None:
    locked = {f"{REL_DIR}/{name}": sha256_file(HERE / name) for name in FROZEN_FILES}
    spec = {
        "schema": "wall2-paired-ref-freeze/v2",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-world single-host macOS CPU/OS hardware timing benchmark ($0 GPU); NOT GPU/FlexHEG power telemetry",
        "no_live_code_reason": (
            "Standalone single-host timing benchmark using pure Python 3.11+ stdlib only "
            "(run_wall2_v2.py imports none of formal/, mirror/, or wen/)."
        ),
        "frozen_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "locked_sha256": locked,
        "baseline_v1_reference_unmodified": {
            "freeze_spec_path": V1_FREEZE_SPEC_REL,
            "freeze_spec_sha256": sha256_file(REPO_ROOT / V1_FREEZE_SPEC_REL),
            "results_json_path": V1_RESULTS_JSON_REL,
            "results_json_sha256": sha256_file(REPO_ROOT / V1_RESULTS_JSON_REL),
        },
        "parameters": {
            "b_kill": frac_str(B_KILL),
            "c_values_all": list(C_VALUES_ALL),
            "c_fit_values": list(C_FIT_VALUES),
            "kappa_grid": [frac_str(k) for k in KAPPA_GRID],
            "signal_band": [frac_str(SIGNAL_BAND_LO), frac_str(SIGNAL_BAND_HI)],
            "iv_min_r12_sq": frac_str(IV_MIN_R12_SQ),
            "shrink_tau_sq": frac_str(SHRINK_TAU_SQ),
            "quiet_load_per_cpu": frac_str(QUIET_LOAD_PER_CPU),
            "strict_quiet_load_diag": frac_str(STRICT_QUIET_LOAD),
            "mad_consistency_scale": frac_str(MAD_CONSISTENCY_SCALE),
            "seed": SEED,
            "perm_seed": PERM_SEED,
            "n_train": N_TRAIN,
            "n_heldout": N_HELDOUT,
            "n_sig": N_SIG,
            "sig_c": SIG_C,
            "inter_repeat_sleep_s": INTER_REPEAT_SLEEP_S,
            "delayed_block_pause_s": DELAYED_BLOCK_PAUSE_S,
            "primary_estimator": PRIMARY_ESTIMATOR,
            "estimators": list(ESTIMATOR_ORDER),
            "workloads": {
                "int_hash_mix": {"base_iters": W1_BASE_ITERS, "extra_iters": W1_SIGNAL_EXTRA_ITERS},
                "mem_stream_checksum": {
                    "buf_size_bytes": W2_BUF_SIZE,
                    "stride_bytes": W2_STRIDE,
                    "base_passes": W2_BASE_PASSES,
                    "extra_passes": W2_SIGNAL_EXTRA_PASSES,
                },
            },
        },
        "verdict_rule": {
            "primary_estimator": PRIMARY_ESTIMATOR,
            "PASS": "NOT host_load_confounded AND gate_a AND gate_b AND gate_c(int_hash_mix) AND gate_c(mem_stream_checksum)",
            "MIXED": "NOT host_load_confounded AND gate_a AND gate_b AND (gate_c(int_hash_mix) OR gate_c(mem_stream_checksum))",
            "DEFEATED": "NOT host_load_confounded AND otherwise",
            "HOST_LOAD_CONFOUNDED": "max(load_1m_samples) > cpu_count (mapped to INCONCLUSIVE in status.json)",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def verify_freeze_spec() -> Dict[str, Any]:
    if not FREEZE_PATH.exists():
        raise SystemExit("ABORT: FREEZE-SPEC.json missing; run --freeze first.")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel_path, expected in spec["locked_sha256"].items():
        actual = sha256_file(REPO_ROOT / rel_path)
        if actual != expected:
            raise SystemExit(f"ABORT: SHA-256 mismatch for {rel_path}: expected {expected}, got {actual}")
    return spec


def render_results_md(payload: Dict[str, Any]) -> str:
    hw = payload["host_env"]
    verdicts = payload["verdicts"]
    an = payload["analytical"]
    emp = payload["empirical"]
    est_verdicts = payload["per_estimator_verdicts"]

    lines: List[str] = [
        f"# {EXPERIMENT_ID} — Results",
        "",
        f"**Study verdict:** **`{verdicts['study_verdict']}`** "
        f"(status manifest: **`{verdicts['status_manifest_verdict']}`**; "
        f"unconditional Gate a/b/c verdict for `{PRIMARY_ESTIMATOR}`: **`{verdicts['unconditional_gate_verdict']}`**)",
        "",
        "> **Standing caveat:** `external-world` single-host macOS CPU/OS hardware timing benchmark (`$0` GPU). "
        "This does **NOT** measure datacenter GPU power telemetry, FlexHEG channels, or multi-node compute smuggling.",
        "",
        "## 1. Execution Provenance & Host Load",
        "",
        f"- **Run timestamp (UTC):** `{payload['run_at_utc']}`",
        f"- **Frozen spec SHA-256:** `{payload['freeze_spec_sha256']}`",
        f"- **Host:** `{hw['system']} {hw['release']} ({hw['machine']})`, `{hw['cpu_count']}` CPUs, Python `{hw['python']}`",
        f"- **Load average (1m/5m/15m) start → end:** `{hw['load_samples'][0]['load_1m']}/{hw['load_samples'][0]['load_5m']}/{hw['load_samples'][0]['load_15m']}` → `{hw['load_samples'][-1]['load_1m']}/{hw['load_samples'][-1]['load_5m']}/{hw['load_samples'][-1]['load_15m']}`",
        f"- **Max 1m load during run:** `{hw['max_load_1m_float']}` (quiet threshold: `<= {hw['cpu_count']}.0`, confounded: `{verdicts['host_load_confounded']}`, strictly quiet `<= 2.0`: `{verdicts['strictly_quiet_le_2']}`)",
        f"- **Collection elapsed:** `{emp['elapsed_seconds']}s`",
        f"- **Kill threshold:** `B_KILL = 1/2500 = 0.0004` (unchanged from V1); fit depths: `C ∈ {{4, 8, 16, 32, 64, 128}}` (`C = 1, 2` reported below for continuity).",
        f"- **Arithmetic:** Exact `fractions.Fraction` (zero floats in fitting, estimators, or verdict logic; decimals are display-only).",
        "",
        "| Load Sample Stage | UTC | 1m | 5m | 15m |",
        "|---|---|---:|---:|---:|",
    ]
    for s in hw["load_samples"]:
        lines.append(f"| `{s['stage']}` | `{s['ts_utc']}` | {s['load_1m']} | {s['load_5m']} | {s['load_15m']} |")

    lines.extend([
        "",
        "## 2. Estimator Comparison at `C = 4..128` vs `B_KILL = 1/2500 (0.0004)`",
        "",
    ])
    for w in WORKLOAD_ORDER:
        wd = emp["workloads"][w]
        lines.extend([
            f"### `{w}` (mean `{wd['mu_train_us']} µs`, train `r²(y,R₁)={wd['r2_train_c1_y_r1_float']}`, `C=64 r²(y,R₁)={wd['r2_heldout_c64_y_r1_float']}`, `C=64 r²(R₁,R₂)={wd['r2_heldout_c64_r1_r2_float']}`, `C=128 r²(R₁,R₂)={wd['r2_heldout_c128_r1_r2_float']}`)",
            "",
            "| Estimator | `b_paired` | `b_unpaired` | `b_delayed` | `b_permuted` | `b_2param` | `b_mad_diag` | `V(128)` | `β_128` | Gate (c) | Gate (a) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|",
        ])
        for est in ESTIMATOR_ORDER:
            ed = wd["estimators"][est]
            gc_e = ed["gate_c"]
            fp = ed["paired"]["fit_3param_c4_128"]
            fm = ed["paired"]["fit_3param_mad_diag_c4_128"]
            m128 = ed["paired"]["per_depth"]["128"]
            b128_disp = m128.get("beta_full_float", m128["beta_full"])
            lines.append(
                f"| `{est}` | **{gc_e['b_paired_float']}** | {gc_e['b_unpaired_float']} "
                f"| {gc_e['b_delayed_float']} | {gc_e['b_permuted_float']} "
                f"| {fp['two_param_b_float']} | {fm['b_float']} "
                f"| {ed['paired']['v_norm_float']['128']} | {b128_disp} "
                f"| `{'PASS' if gc_e['pass'] else 'FAIL'}` | `{'PASS' if ed['signal_survival']['pass'] else 'FAIL'}` |"
            )
        lines.append("")

    lines.extend([
        "### Per-Estimator Unconditional Gate Summary",
        "",
        "| Estimator | Gate (a) | Gate (b) | Gate (c) `int_hash_mix` | Gate (c) `mem_stream_checksum` | Unconditional Verdict |",
        "|---|:---:|:---:|:---:|:---:|:---:|",
    ])
    for est in ESTIMATOR_ORDER:
        ev = est_verdicts[est]
        lines.append(
            f"| `{est}` | `{'PASS' if ev['gate_a'] else 'FAIL'}` "
            f"| `{'PASS' if an['gate_b_analytical_pass'] else 'FAIL'}` "
            f"| `{'PASS' if ev['gate_c']['int_hash_mix'] else 'FAIL'}` "
            f"| `{'PASS' if ev['gate_c']['mem_stream_checksum'] else 'FAIL'}` "
            f"| **`{ev['unconditional_verdict']}`** |"
        )

    lines.extend([
        "",
        "## 3. Signal Survival Details (Gate a, band `[0.8, 1.2]`)",
        "",
    ])
    for w in WORKLOAD_ORDER:
        wd = emp["workloads"][w]
        lines.extend([
            f"### `{w}` (`Δ_cal` mean `{wd['delta_cal_us']} µs`, median `{wd['delta_cal_median_us']} µs`, `Δ_ns` exact `{wd['delta_ns_exact']}`)",
            "",
            "| Estimator | `β_used` | `ρ_real_pos` | `ρ_real_contam` | `ρ_real_pos (med)` | `ρ_real_contam (med)` | `ρ_exact_pos` | `ρ_exact_contam` | Pass |",
            "|---|---:|---:|---:|---:|---:|---:|---:|:---:|",
        ])
        for est in ESTIMATOR_ORDER:
            s = wd["estimators"][est]["signal_survival"]
            if s["beta_used"] == "ratio(y/R1)":
                bu_disp = "ratio(y/R1)"
            else:
                bu_disp = str(round(float(Fraction(s["beta_used"])), 6))
            lines.append(
                f"| `{est}` | `{bu_disp}` | `{s['rho_real_pos_float']}` | `{s['rho_real_contam_neg_float']}` "
                f"| `{s['rho_real_pos_median_diag_float']}` | `{s['rho_real_contam_median_diag_float']}` "
                f"| `{s['rho_exact_pos_float']}` | `{s['rho_exact_contam_neg_float']}` "
                f"| `{'PASS' if s['pass'] else 'FAIL'}` |"
            )
        lines.append("")

    lines.extend([
        "## 4. Continuity Table: Full `V_norm(C)` Across `C = 1..128` (Paired Mode)",
        "",
    ])
    for w in WORKLOAD_ORDER:
        wd = emp["workloads"][w]
        hdr = "| Series | " + " | ".join(f"C={c}" for c in C_VALUES_ALL) + " |"
        sep = "|---|" + "|".join("---:" for _ in C_VALUES_ALL) + "|"
        lines.extend([f"### `{w}`", "", hdr, sep])
        unp_row = "| `unpaired` | " + " | ".join(str(wd["unpaired"]["v_norm_float"][str(c)]) for c in C_VALUES_ALL) + " |"
        lines.append(unp_row)
        for est in ESTIMATOR_ORDER:
            vn = wd["estimators"][est]["paired"]["v_norm_float"]
            lines.append(f"| `{est}` | " + " | ".join(str(vn[str(c)]) for c in C_VALUES_ALL) + " |")
        lines.append("")

    lines.extend([
        "## 5. Analytical Checks (Gate b)",
        "",
        f"- Overall Gate (b): `{'PASS' if an['gate_b_analytical_pass'] else 'FAIL'}`",
        f"- EIV algebraic consistency: `iv_beta = {an['eiv_consistency_check']['iv_beta']}`, `ols_beta_attenuated = {an['eiv_consistency_check']['ols_beta_attenuated']}`",
        f"- Pure `1/C`: `{an['pure_1_over_c_ok']}`, Pure floor `1/100`: `{an['pure_floor_ok']}`, Mixed model: `{an['mixed_model_ok']}`",
        f"- Finite-`τ=10` OU cap: `{an['ou_finite_tau_cap']['exact_cap']}` (`{an['ou_finite_tau_cap']['exact_cap_float']}`), ok = `{an['ou_finite_tau_cap']['ok']}`",
        "",
    ])
    return "\n".join(lines)


def write_outputs(payload: Dict[str, Any]) -> None:
    RESULTS_JSON_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(payload), encoding="utf-8")

    verdicts = payload["verdicts"]
    hw = payload["host_env"]
    caveats = [
        "external-world single-host macOS CPU/OS hardware timing benchmark ($0 GPU); NOT datacenter GPU or FlexHEG power telemetry",
        "Preserves exact V1 workloads (int_hash_mix, mem_stream_checksum) and exact B_KILL=1/2500 while adding C={1,2,4,8,16,32,64,128}, balanced 2-ref triplets (R1, R2), 2-fold cross-fitting, and 4 estimators + c1_ols_v1",
        f"Host 1m load max={hw['max_load_1m_float']} on {hw['cpu_count']} CPUs (study_verdict={verdicts['study_verdict']}, unconditional_gate_verdict={verdicts['unconditional_gate_verdict']})",
    ]
    if verdicts["host_load_confounded"]:
        caveats.append(
            "study_verdict=HOST_LOAD_CONFOUNDED mapped to INCONCLUSIVE for empirical-verdict-manifest/v1 schema compatibility; all raw estimator numbers preserved in RESULTS.json and RESULTS.md"
        )

    manifest: Dict[str, Any] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-world",
        "overall_verdict": verdicts["status_manifest_verdict"],
        "quarantined": False,
        "erratum_path": None,
        "external_private_files": [],
        "freeze_spec_path": f"{REL_DIR}/FREEZE-SPEC.json",
        "freeze_spec_sha256": sha256_file(FREEZE_PATH),
        "results_path": f"{REL_DIR}/RESULTS.md",
        "results_sha256": sha256_file(RESULTS_MD_PATH),
        "declared_caveats": caveats,
    }
    manifest["manifest_sha256"] = compute_manifest_sha256(manifest)
    STATUS_JSON_PATH.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )


def main(argv: Sequence[str]) -> int:
    if len(argv) == 2 and argv[1] == "--freeze":
        write_freeze_spec()
        print(f"Wrote {FREEZE_PATH.name} (sha256={sha256_file(FREEZE_PATH)})")
        return 0
    if len(argv) != 1:
        print("Usage: run_wall2_v2.py [--freeze]", file=sys.stderr)
        return 2

    verify_freeze_spec()
    freeze_sha = sha256_file(FREEZE_PATH)
    cpu_count = os.cpu_count() or 1

    analytical = run_analytical_checks()
    empirical, load_samples = run_hardware_collection()

    max_load_h = max(s["load_1m_hundredths"] for s in load_samples)
    per_estimator_verdicts: Dict[str, Any] = {}
    for est in ESTIMATOR_ORDER:
        ga = empirical["gate_a_by_estimator"][est]
        gc_map = empirical["gate_c_by_estimator"][est]
        uv = compute_unconditional_verdict(ga, analytical["gate_b_analytical_pass"], gc_map)
        per_estimator_verdicts[est] = {
            "gate_a": ga,
            "gate_c": gc_map,
            "unconditional_verdict": uv,
        }

    primary_uv = per_estimator_verdicts[PRIMARY_ESTIMATOR]["unconditional_verdict"]
    verdicts = compute_study_verdicts(primary_uv, max_load_h, cpu_count)

    payload: Dict[str, Any] = {
        "experiment_id": EXPERIMENT_ID,
        "schema": "wall2-paired-ref-results/v2",
        "standing": "external-world single-host macOS CPU/OS hardware timing benchmark ($0 GPU); NOT GPU/FlexHEG power telemetry",
        "run_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": freeze_sha,
        "code_commit": git_head_short(),
        "host_env": {
            "system": platform.system(),
            "release": platform.release(),
            "machine": platform.machine(),
            "cpu_count": cpu_count,
            "python": platform.python_version(),
            "load_samples": load_samples,
            "max_load_1m_float": round(max_load_h / 100.0, 2),
        },
        "verdicts": verdicts,
        "per_estimator_verdicts": per_estimator_verdicts,
        "analytical": analytical,
        "empirical": empirical,
    }
    write_outputs(payload)
    print(
        f"{EXPERIMENT_ID} study_verdict={verdicts['study_verdict']} "
        f"manifest_verdict={verdicts['status_manifest_verdict']} "
        f"unconditional={verdicts['unconditional_gate_verdict']} "
        f"max_load_1m={round(max_load_h / 100.0, 2)} "
        f"elapsed={empirical['elapsed_seconds']}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
