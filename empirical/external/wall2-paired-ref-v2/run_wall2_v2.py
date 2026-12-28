#!/usr/bin/env python3
"""WALL2-PAIRED-REF-V2: High-C OLS paired-reference kill-test (exact Fraction).

Standing: external-world single-host macOS CPU/OS hardware timing pilot ($0 GPU).
NOT datacenter GPU power telemetry or FlexHEG power/thermal data.

Changes vs V1:
  1. Primary estimator `beta_highC` estimates and freezes OLS slope at C=64
     (disjoint train split, N_TRAIN_HIGHC=96) to remove C=1 errors-in-variables
     attenuation. Negative controls (`delayed`, `permuted`) and diagnostic
     `lag_shifted_diag` are likewise trained at C=64.
  2. Co-primary dumb baseline `beta_unit = 1` (zero fitting, Y - R) is evaluated
     side-by-side on the exact same held-out and signal-survival splits.
  3. Low-load protocol waits up to 45s if os.getloadavg()[0] > 12 and logs
     before/start/end load averages verbatim.
  4. Diagnostic `beta_c1_diag` (trained at C=1) and diagnostic practical floor
     reference `B_PRACTICAL_DIAG = 1/100` are reported separately and NEVER
     substitute for `B_KILL = 1/2500`.

Usage:
  python3 -B -O empirical/external/wall2-paired-ref-v2/run_wall2_v2.py --freeze
  python3 -B -O empirical/external/wall2-paired-ref-v2/run_wall2_v2.py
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

EXPERIMENT_ID = "WALL2-PAIRED-REF-V2"
HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_JSON_PATH = HERE / "status.json"

FROZEN_FILES = (
    "PROTOCOL.md",
    "run_wall2_v2.py",
    "test_wall2_v2.py",
)

# Pre-registered constants (exact Fractions / ints only; strictly unchanged from V1)
C_VALUES: Tuple[int, ...] = (1, 4, 16, 64)
TRAIN_HIGH_C = 64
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
B_KILL = Fraction(1, 2500)           # 0.0004 CV^2 (2% irreducible residual SD floor)
B_PRACTICAL_DIAG = Fraction(1, 100)  # 0.01 CV^2 (10% SD floor) — DIAGNOSTIC ONLY

SEED = 20261228
PERM_SEED = 20261228 + 101
N_TRAIN_HIGHC = 96
N_TRAIN_C1_DIAG = 96
N_HELDOUT = 128
N_SIG = 48
SIG_C = 16
INTER_REPEAT_SLEEP_S = 0.001  # 1 ms decorrelation gap between independent repeats
DELAYED_BLOCK_PAUSE_S = 1.0   # 1.0 s pause before asynchronous delayed reference burst

# Low-load protocol parameters (logged verbatim, never aborts)
LOW_LOAD_THRESHOLD = 12.0
LOW_LOAD_MAX_WAIT_S = 45.0
LOW_LOAD_POLL_S = 3.0

# Workload definitions (unchanged from V1; deterministic, zero I/O, zero GPU)
W1_BASE_ITERS = 600
W1_SIGNAL_EXTRA_ITERS = 150  # +25% extra work

W2_BUF_SIZE = 524288  # 512 KiB
W2_STRIDE = 256       # 2048 cache lines per pass
W2_BASE_PASSES = 2
W2_SIGNAL_EXTRA_PASSES = 1  # +50% extra work

WORKLOAD_ORDER: Tuple[str, ...] = ("int_hash_mix", "mem_stream_checksum")


# ---------------------------------------------------------------------------
# Exact Fraction math utilities (zero floats!)
# ---------------------------------------------------------------------------

def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def frac_mean(xs: Sequence[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("frac_mean on empty sequence")
    return sum(xs, Fraction(0)) / len(xs)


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


def frac_r_squared(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> Fraction:
    vx = frac_sample_var(xs)
    vy = frac_sample_var(ys)
    if vx <= 0 or vy <= 0:
        return Fraction(0)
    cov = frac_sample_cov(xs, ys)
    return (cov * cov) / (vx * vy)


def solve_linear_exact(
    mat: Sequence[Sequence[Fraction]],
    rhs: Sequence[Fraction],
) -> Optional[List[Fraction]]:
    """Gaussian elimination with exact Fraction arithmetic. Returns None if singular."""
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
    """Exact non-negative weighted least squares via active-subset enumeration.

    Minimizes sum_i weights[i] * (dot(basis_rows[i], params) - y_vals[i])^2
    subject to params[k] >= 0.
    Deterministic tie-breaking: (loss, b, s, a) for 3-col [1/C, 1/(1+kC), 1].
    """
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

    assert best_params is not None and best_loss is not None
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

    assert best is not None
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


def old_ratio_r(c_to_var: Dict[int, Fraction]) -> Fraction:
    return c_to_var[64] / c_to_var[4]


def in_signal_band(ratio: Fraction) -> bool:
    return SIGNAL_BAND_LO <= ratio <= SIGNAL_BAND_HI


def ar1_avg_variance(c: int, phi: Fraction) -> Fraction:
    """Exact variance of mean of c contiguous stationary AR(1) unit-variance samples."""
    total = Fraction(c)
    phi_pow = phi
    for d in range(1, c):
        total += 2 * (c - d) * phi_pow
        phi_pow *= phi
    return total / (c * c)


def check_practical_floor_diag(b_val: Fraction) -> bool:
    """Diagnostic-only check against 1/100 (10% SD floor). NEVER replaces B_KILL."""
    return b_val <= B_PRACTICAL_DIAG


# ---------------------------------------------------------------------------
# Analytical verifications (exact Fraction, zero floats)
# ---------------------------------------------------------------------------

def run_analytical_checks() -> Dict[str, Any]:
    expected_old_r = {
        Fraction(1, 1): Fraction(1, 13),
        Fraction(1, 10): Fraction(7, 37),
        Fraction(1, 20): Fraction(2, 7),
        Fraction(1, 100): Fraction(26, 41),
    }
    shock_rows = []
    shock_ok = True
    for tg, exp_r in expected_old_r.items():
        c_vars = {c: Fraction(1) / (Fraction(1) + tg * c) for c in C_VALUES}
        r_old = old_ratio_r(c_vars)
        fit = fit_three_param_model(c_vars)
        row_ok = (
            r_old == exp_r
            and fit["b"] == Fraction(0)
            and fit["b"] <= B_KILL
            and fit["weighted_sse"] == Fraction(0)
        )
        if not row_ok:
            shock_ok = False
        shock_rows.append({
            "theta_gamma": frac_str(tg),
            "r_old": frac_str(r_old),
            "r_old_expected": frac_str(exp_r),
            "r_old_would_false_kill": r_old > Fraction(1, 2),
            "r_old_would_fail_pass_bar": r_old >= Fraction(3, 20),
            "fit_a": frac_str(fit["a"]),
            "fit_s": frac_str(fit["s"]),
            "fit_b": frac_str(fit["b"]),
            "fit_kappa": frac_str(fit["kappa"]),
            "weighted_sse": frac_str(fit["weighted_sse"]),
            "ok": row_ok,
        })

    ar1_phis = (
        Fraction(9, 10),
        Fraction(95, 100),
        Fraction(97, 100),
        Fraction(99, 100),
    )
    ar1_rows = []
    ar1_ok = True
    for phi in ar1_phis:
        r_ar1 = ar1_avg_variance(64, phi) / ar1_avg_variance(4, phi)
        if phi <= Fraction(95, 100):
            cond = r_ar1 < Fraction(1, 2)
        else:
            cond = r_ar1 > Fraction(1, 2)
        if not cond:
            ar1_ok = False
        ar1_rows.append({
            "phi": frac_str(phi),
            "r_contiguous": frac_str(r_ar1),
            "r_contiguous_float": round(float(r_ar1), 6),
            "exceeds_old_kill_half": r_ar1 > Fraction(1, 2),
            "ok": cond,
        })

    indep_vars = {c: Fraction(1, c) for c in C_VALUES}
    indep_r = old_ratio_r(indep_vars)
    indep_fit = fit_three_param_model(indep_vars)
    indep_ok = (
        indep_r == Fraction(1, 16)
        and indep_fit["b"] == Fraction(0)
        and indep_fit["b"] <= B_KILL
        and indep_fit["weighted_sse"] == Fraction(0)
    )

    floor_vars = {c: Fraction(1, 100) for c in C_VALUES}
    floor_fit = fit_three_param_model(floor_vars)
    floor_ok = (
        floor_fit["b"] == Fraction(1, 100)
        and floor_fit["b"] > B_KILL
        and floor_fit["weighted_sse"] == Fraction(0)
    )

    mixed_vars = {
        c: Fraction(1, 200) / c + Fraction(1, 50) / (Fraction(1) + Fraction(1, 20) * c) + Fraction(1, 1000)
        for c in C_VALUES
    }
    mixed_fit = fit_three_param_model(mixed_vars)
    mixed_ok = (
        mixed_fit["b"] == Fraction(1, 1000)
        and mixed_fit["b"] > B_KILL
        and mixed_fit["weighted_sse"] == Fraction(0)
    )

    a_param = Fraction(1)
    k_param = Fraction(1)
    tau_param = Fraction(10)
    sigma_param = Fraction(1)
    cl_param = Fraction(1)
    f_param = Fraction(2)

    ou_cap = (a_param * a_param * (1 + k_param * tau_param) ** 2) / (
        4 * k_param * tau_param * sigma_param * sigma_param * cl_param * cl_param
    )
    m0 = (a_param * a_param) / (2 * k_param * cl_param * cl_param)

    ou_rows = []
    prev_j: Optional[Fraction] = None
    ou_mono_ok = True
    for c_val in (100, 1000, 10000, 1000000, 1000000000):
        c_f = Fraction(c_val)
        j_var = (c_f * m0 * ou_cap) / (c_f * m0 + ou_cap)
        if not (j_var < ou_cap and (prev_j is None or j_var > prev_j)):
            ou_mono_ok = False
        prev_j = j_var
        ou_rows.append({
            "C": c_val,
            "j_var_upper_bound": frac_str(j_var),
            "j_var_float": round(float(j_var), 6),
            "strictly_below_cap": j_var < ou_cap,
        })

    j_static_72 = Fraction(72) * (a_param ** 3) / (Fraction(12) * f_param)
    j_static_73 = Fraction(73) * (a_param ** 3) / (Fraction(12) * f_param)
    static_contrast_ok = (j_static_72 <= ou_cap) and (j_static_73 > ou_cap)

    tau_scaling = []
    for t_val in (1, 10, 100):
        tf = Fraction(t_val)
        cap_t = (1 + k_param * tf) ** 2 / (4 * k_param * tf)
        tau_scaling.append({
            "tau": t_val,
            "cap": frac_str(cap_t),
            "cap_float": round(float(cap_t), 6),
        })

    gate_b_pass = bool(shock_ok and ar1_ok and indep_ok and floor_ok and mixed_ok)
    gate_d_pass = bool(ou_cap == Fraction(121, 40) and ou_mono_ok and static_contrast_ok)

    return {
        "gate_b_analytical_3param_pass": gate_b_pass,
        "gate_d_ou_collapse_cap_pass": gate_d_pass,
        "shock_residual_checks": shock_rows,
        "ar1_contiguous_checks": ar1_rows,
        "independent_pure_1_over_c": {
            "r_old": frac_str(indep_r),
            "fit_b": frac_str(indep_fit["b"]),
            "weighted_sse": frac_str(indep_fit["weighted_sse"]),
            "ok": indep_ok,
        },
        "pure_floor_control": {
            "true_b": frac_str(Fraction(1, 100)),
            "fit_b": frac_str(floor_fit["b"]),
            "killed": floor_fit["b"] > B_KILL,
            "ok": floor_ok,
        },
        "mixed_model_recovery": {
            "true_b": frac_str(Fraction(1, 1000)),
            "fit_b": frac_str(mixed_fit["b"]),
            "fit_kappa": frac_str(mixed_fit["kappa"]),
            "weighted_sse": frac_str(mixed_fit["weighted_sse"]),
            "ok": mixed_ok,
        },
        "ou_finite_tau": {
            "params": {"A": "1", "k": "1", "tau": "10", "sigma": "1", "c_L": "1", "F": "2"},
            "exact_cap": frac_str(ou_cap),
            "exact_cap_float": round(float(ou_cap), 6),
            "expected_cap": "121/40",
            "variational_bounds": ou_rows,
            "static_bias_crossover": {
                "j_static_72": frac_str(j_static_72),
                "j_static_73": frac_str(j_static_73),
                "crossover_C": 73,
                "ok": static_contrast_ok,
            },
            "tau_scaling": tau_scaling,
        },
    }


# ---------------------------------------------------------------------------
# Deterministic CPU workloads (user-space only, zero I/O, zero GPU)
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


def time_pair_sum_ns(
    fn: Callable[[int], int],
    target_arg: int,
    ref_arg: int,
    count: int,
) -> Tuple[int, int, int]:
    """Collect `count` tightly interleaved (target, ref) timings in integer ns."""
    sum_t = 0
    sum_r = 0
    sink = 0
    pc = time.perf_counter_ns
    for j in range(count):
        if (j & 1) == 0:
            t0 = pc()
            sink ^= fn(target_arg)
            t1 = pc()
            sink ^= fn(ref_arg)
            t2 = pc()
            sum_t += t1 - t0
            sum_r += t2 - t1
        else:
            t0 = pc()
            sink ^= fn(ref_arg)
            t1 = pc()
            sink ^= fn(target_arg)
            t2 = pc()
            sum_r += t1 - t0
            sum_t += t2 - t1
    return sum_t, sum_r, sink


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
# Residual evaluation, signal-survival & verdict logic (exact Fraction, zero floats!)
# ---------------------------------------------------------------------------

def eval_signal_ratio(
    base_res: Sequence[Fraction],
    sig_res: Sequence[Fraction],
    delta: Fraction,
) -> Fraction:
    return (frac_mean(sig_res) - frac_mean(base_res)) / delta


def evaluate_mode_series(
    y_train: Sequence[Fraction],
    ref_train: Sequence[Fraction],
    y_heldout: Dict[int, List[Fraction]],
    ref_heldout: Dict[int, List[Fraction]],
    mu_train: Fraction,
    fixed_beta: Optional[Fraction] = None,
) -> Dict[str, Any]:
    if fixed_beta is not None:
        beta = fixed_beta
    else:
        v_ref = frac_sample_var(ref_train)
        beta = frac_sample_cov(y_train, ref_train) / v_ref if v_ref > 0 else Fraction(0)

    denom = mu_train * mu_train
    v_norm: Dict[int, Fraction] = {}
    for c in C_VALUES:
        ys = y_heldout[c]
        rs = ref_heldout[c]
        residuals = [y - beta * r for y, r in zip(ys, rs)]
        v_norm[c] = frac_sample_var(residuals) / denom

    fit = fit_three_param_model(v_norm)
    r_old = old_ratio_r(v_norm)

    return {
        "beta": beta,
        "v_norm": v_norm,
        "fit": fit,
        "r_old": r_old,
    }


def compute_gate_c(
    m_cand: Dict[str, Any],
    m_unpaired: Dict[str, Any],
    m_delayed: Dict[str, Any],
    m_permuted: Dict[str, Any],
) -> Dict[str, Any]:
    b_cand = m_cand["fit"]["b"]
    b_unp = m_unpaired["fit"]["b"]
    b_del = m_delayed["fit"]["b"]
    b_perm = m_permuted["fit"]["b"]

    c_lt_unp = b_cand < b_unp
    c_lt_del = b_cand < b_del
    c_lt_perm = b_cand < b_perm
    c_le_kill = b_cand <= B_KILL
    c_le_practical_diag = check_practical_floor_diag(b_cand)
    gate_c_w = bool(c_lt_unp and c_lt_del and c_lt_perm and c_le_kill)

    return {
        "pass": gate_c_w,
        "b_paired_lt_b_unpaired": c_lt_unp,
        "b_paired_lt_b_delayed": c_lt_del,
        "b_paired_lt_b_permuted": c_lt_perm,
        "b_paired_le_b_kill": c_le_kill,
        "b_paired_le_b_practical_1_100_diag": c_le_practical_diag,
        "v64_paired_lt_v64_unpaired": m_cand["v_norm"][64] < m_unpaired["v_norm"][64],
        "v64_paired_lt_v64_delayed": m_cand["v_norm"][64] < m_delayed["v_norm"][64],
        "v64_paired_lt_v64_permuted": m_cand["v_norm"][64] < m_permuted["v_norm"][64],
    }


def compute_signal_survival(
    beta: Fraction,
    sd: Dict[str, List[Fraction]],
    y_ho_16: Sequence[Fraction],
    r_ho_16: Sequence[Fraction],
    mu_tr: Fraction,
    delta_cal: Fraction,
) -> Dict[str, Any]:
    base_res = [y - beta * r for y, r in zip(sd["base_y"], sd["base_r"])]
    sig_res = [y - beta * r for y, r in zip(sd["sig_y"], sd["sig_r"])]
    both_res = [y - beta * r for y, r in zip(sd["both_y"], sd["both_r"])]

    rho_real = eval_signal_ratio(base_res, sig_res, delta_cal)
    rho_real_contam = eval_signal_ratio(base_res, both_res, delta_cal)

    delta_ns_int = max(1, int(mu_tr) // 4)
    delta_ns = Fraction(delta_ns_int, 1)
    base_ho_16 = [y - beta * r for y, r in zip(y_ho_16, r_ho_16)]
    exact_pos_ho_16 = [(y + delta_ns) - beta * r for y, r in zip(y_ho_16, r_ho_16)]
    exact_contam_ho_16 = [(y + delta_ns) - beta * (r + delta_ns) for y, r in zip(y_ho_16, r_ho_16)]

    rho_exact = eval_signal_ratio(base_ho_16, exact_pos_ho_16, delta_ns)
    rho_exact_contam = eval_signal_ratio(base_ho_16, exact_contam_ho_16, delta_ns)

    sig_pass = (
        in_signal_band(rho_real)
        and in_signal_band(rho_exact)
        and (not in_signal_band(rho_real_contam))
        and (not in_signal_band(rho_exact_contam))
    )
    return {
        "pass": sig_pass,
        "beta": beta,
        "delta_cal": delta_cal,
        "rho_real_pos": rho_real,
        "rho_real_pos_in_band": in_signal_band(rho_real),
        "rho_real_contam_neg": rho_real_contam,
        "rho_real_contam_neg_rejected": not in_signal_band(rho_real_contam),
        "delta_ns_exact": delta_ns_int,
        "rho_exact_pos": rho_exact,
        "rho_exact_pos_in_band": in_signal_band(rho_exact),
        "rho_exact_contam_neg": rho_exact_contam,
        "rho_exact_contam_neg_rejected": not in_signal_band(rho_exact_contam),
    }


def serialize_signal_survival(res: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "pass": res["pass"],
        "beta": frac_str(res["beta"]),
        "beta_float": round(float(res["beta"]), 6),
        "delta_cal_ns": frac_str(res["delta_cal"]),
        "delta_cal_us": round(float(res["delta_cal"]) / 1000.0, 3),
        "rho_real_pos": frac_str(res["rho_real_pos"]),
        "rho_real_pos_float": round(float(res["rho_real_pos"]), 6),
        "rho_real_pos_in_band": res["rho_real_pos_in_band"],
        "rho_real_contam_neg": frac_str(res["rho_real_contam_neg"]),
        "rho_real_contam_neg_float": round(float(res["rho_real_contam_neg"]), 6),
        "rho_real_contam_neg_rejected": res["rho_real_contam_neg_rejected"],
        "delta_ns_exact": res["delta_ns_exact"],
        "rho_exact_pos": frac_str(res["rho_exact_pos"]),
        "rho_exact_pos_float": round(float(res["rho_exact_pos"]), 6),
        "rho_exact_pos_in_band": res["rho_exact_pos_in_band"],
        "rho_exact_contam_neg": frac_str(res["rho_exact_contam_neg"]),
        "rho_exact_contam_neg_float": round(float(res["rho_exact_contam_neg"]), 6),
        "rho_exact_contam_neg_rejected": res["rho_exact_contam_neg_rejected"],
    }


def serialize_mode_result(res: Dict[str, Any]) -> Dict[str, Any]:
    fit = res["fit"]
    return {
        "beta": frac_str(res["beta"]),
        "beta_float": round(float(res["beta"]), 6),
        "r_old_v64_over_v4": frac_str(res["r_old"]),
        "r_old_float": round(float(res["r_old"]), 6),
        "v_norm": {str(c): frac_str(res["v_norm"][c]) for c in C_VALUES},
        "v_norm_float": {str(c): round(float(res["v_norm"][c]), 9) for c in C_VALUES},
        "fit_3param": {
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
            "b_le_b_kill": fit["b"] <= B_KILL,
            "b_le_b_practical_1_100_diag": check_practical_floor_diag(fit["b"]),
        },
        "fit_2param_sensitivity": {
            "a": frac_str(fit["two_param"]["a"]),
            "b": frac_str(fit["two_param"]["b"]),
            "weighted_sse": frac_str(fit["two_param"]["weighted_sse"]),
            "b_float": round(float(fit["two_param"]["b"]), 9),
        },
        "profile_by_kappa": fit["profile"],
    }


def compute_overall_verdict(
    gate_a_pass: bool,
    gate_b_pass: bool,
    gate_c_by_workload: Dict[str, bool],
    gate_d_pass: bool,
) -> str:
    w_passes = [bool(gate_c_by_workload[w]) for w in WORKLOAD_ORDER]
    if gate_a_pass and gate_b_pass and gate_d_pass and all(w_passes):
        return "PASS"
    if gate_a_pass and gate_b_pass and gate_d_pass and any(w_passes):
        return "MIXED"
    return "DEFEATED"


# ---------------------------------------------------------------------------
# Low-load protocol (honestly logs before/start/end loads; never aborts)
# ---------------------------------------------------------------------------

def wait_for_low_load(
    threshold: float = LOW_LOAD_THRESHOLD,
    max_wait_s: float = LOW_LOAD_MAX_WAIT_S,
    poll_s: float = LOW_LOAD_POLL_S,
    get_loadavg: Callable[[], Tuple[float, float, float]] = os.getloadavg,
    sleep_fn: Callable[[float], None] = time.sleep,
    monotonic_fn: Callable[[], float] = time.monotonic,
) -> Dict[str, Any]:
    load_before = get_loadavg()
    t0 = monotonic_fn()
    curr = load_before
    waited = False
    while curr[0] > threshold:
        elapsed = monotonic_fn() - t0
        remaining = max_wait_s - elapsed
        if remaining <= 0.0:
            break
        waited = True
        sleep_fn(min(poll_s, remaining))
        curr = get_loadavg()
    wait_elapsed = monotonic_fn() - t0
    return {
        "threshold_1m": threshold,
        "max_wait_s": max_wait_s,
        "waited_for_low_load": waited,
        "wait_elapsed_s": round(wait_elapsed, 3),
        "load_avg_before_wait": [round(x, 2) for x in load_before],
        "load_avg_start": [round(x, 2) for x in curr],
        "low_load_met_at_start": curr[0] <= threshold,
    }


# ---------------------------------------------------------------------------
# Experiment execution
# ---------------------------------------------------------------------------

def run_hardware_collection() -> Dict[str, Any]:
    workloads = make_workloads()
    rng = random.Random(SEED)
    perm_rng = random.Random(PERM_SEED)

    # Warm-up (untimed, stabilizes caches/branch predictors)
    for wname in WORKLOAD_ORDER:
        fn, base_arg, _ = workloads[wname]
        for _ in range(32):
            fn(base_arg)

    # 1a. Primary high-C train split (C = 64, independent repeats)
    train_highc: Dict[str, Dict[str, List[Fraction]]] = {
        w: {"y": [], "ref_paired": []} for w in WORKLOAD_ORDER
    }
    train_highc_schedule = [(w, r) for w in WORKLOAD_ORDER for r in range(N_TRAIN_HIGHC)]
    rng.shuffle(train_highc_schedule)

    # 1b. Diagnostic C=1 train split (v1 comparison only; never used by beta_highC)
    train_c1_diag: Dict[str, Dict[str, List[Fraction]]] = {
        w: {"y": [], "ref_paired": []} for w in WORKLOAD_ORDER
    }
    train_c1_schedule = [(w, r) for w in WORKLOAD_ORDER for r in range(N_TRAIN_C1_DIAG)]
    rng.shuffle(train_c1_schedule)

    sink = 0
    was_gc = gc.isenabled()
    t_start_ns = time.perf_counter_ns()
    gc.disable()
    try:
        for w, _ in train_highc_schedule:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, _ = workloads[w]
            st, sr, sk = time_pair_sum_ns(fn, base_arg, base_arg, TRAIN_HIGH_C)
            sink ^= sk
            train_highc[w]["y"].append(Fraction(st, TRAIN_HIGH_C))
            train_highc[w]["ref_paired"].append(Fraction(sr, TRAIN_HIGH_C))

        for w, _ in train_c1_schedule:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, _ = workloads[w]
            st, sr, sk = time_pair_sum_ns(fn, base_arg, base_arg, 1)
            sink ^= sk
            train_c1_diag[w]["y"].append(Fraction(st, 1))
            train_c1_diag[w]["ref_paired"].append(Fraction(sr, 1))
    finally:
        if was_gc:
            gc.enable()

    # 2. Held-out paired repeats (shuffled across workload, C, repeat)
    heldout_y: Dict[str, Dict[int, List[Fraction]]] = {
        w: {c: [] for c in C_VALUES} for w in WORKLOAD_ORDER
    }
    heldout_ref_paired: Dict[str, Dict[int, List[Fraction]]] = {
        w: {c: [] for c in C_VALUES} for w in WORKLOAD_ORDER
    }
    heldout_schedule = [
        (w, c, r)
        for w in WORKLOAD_ORDER
        for c in C_VALUES
        for r in range(N_HELDOUT)
    ]
    rng.shuffle(heldout_schedule)

    gc.disable()
    try:
        for w, c, _ in heldout_schedule:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, _ = workloads[w]
            st, sr, sk = time_pair_sum_ns(fn, base_arg, base_arg, c)
            sink ^= sk
            heldout_y[w][c].append(Fraction(st, c))
            heldout_ref_paired[w][c].append(Fraction(sr, c))
    finally:
        if was_gc:
            gc.enable()

    # 3. Asynchronous delayed reference burst (after explicit 1.0 s pause)
    time.sleep(DELAYED_BLOCK_PAUSE_S)

    train_ref_delayed_highc: Dict[str, List[Fraction]] = {w: [] for w in WORKLOAD_ORDER}
    heldout_ref_delayed: Dict[str, Dict[int, List[Fraction]]] = {
        w: {c: [] for c in C_VALUES} for w in WORKLOAD_ORDER
    }

    gc.disable()
    try:
        for w, _ in train_highc_schedule:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, _ = workloads[w]
            sr, sk = time_single_sum_ns(fn, base_arg, TRAIN_HIGH_C)
            sink ^= sk
            train_ref_delayed_highc[w].append(Fraction(sr, TRAIN_HIGH_C))

        for w, c, _ in heldout_schedule:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, _ = workloads[w]
            sr, sk = time_single_sum_ns(fn, base_arg, c)
            sink ^= sk
            heldout_ref_delayed[w][c].append(Fraction(sr, c))
    finally:
        if was_gc:
            gc.enable()

    # 4. Signal-survival checks (interleaved base / sig / both_injected / unpaired cal)
    sig_tasks: List[Tuple[str, str]] = []
    for w in WORKLOAD_ORDER:
        for _ in range(N_SIG):
            sig_tasks.append((w, "base"))
            sig_tasks.append((w, "sig"))
            sig_tasks.append((w, "both_injected"))
            sig_tasks.append((w, "cal_base"))
            sig_tasks.append((w, "cal_sig"))
    rng.shuffle(sig_tasks)

    sig_data: Dict[str, Dict[str, List[Fraction]]] = {
        w: {
            "base_y": [], "base_r": [],
            "sig_y": [], "sig_r": [],
            "both_y": [], "both_r": [],
            "cal_base": [], "cal_sig": [],
        }
        for w in WORKLOAD_ORDER
    }

    gc.disable()
    try:
        for w, kind in sig_tasks:
            time.sleep(INTER_REPEAT_SLEEP_S)
            fn, base_arg, extra_arg = workloads[w]
            sig_arg = base_arg + extra_arg
            if kind == "base":
                st, sr, sk = time_pair_sum_ns(fn, base_arg, base_arg, SIG_C)
                sig_data[w]["base_y"].append(Fraction(st, SIG_C))
                sig_data[w]["base_r"].append(Fraction(sr, SIG_C))
            elif kind == "sig":
                st, sr, sk = time_pair_sum_ns(fn, sig_arg, base_arg, SIG_C)
                sig_data[w]["sig_y"].append(Fraction(st, SIG_C))
                sig_data[w]["sig_r"].append(Fraction(sr, SIG_C))
            elif kind == "both_injected":
                st, sr, sk = time_pair_sum_ns(fn, sig_arg, sig_arg, SIG_C)
                sig_data[w]["both_y"].append(Fraction(st, SIG_C))
                sig_data[w]["both_r"].append(Fraction(sr, SIG_C))
            elif kind == "cal_base":
                st, sk = time_single_sum_ns(fn, base_arg, SIG_C)
                sig_data[w]["cal_base"].append(Fraction(st, SIG_C))
            elif kind == "cal_sig":
                st, sk = time_single_sum_ns(fn, sig_arg, SIG_C)
                sig_data[w]["cal_sig"].append(Fraction(st, SIG_C))
            sink ^= sk
    finally:
        if was_gc:
            gc.enable()

    elapsed_s = (time.perf_counter_ns() - t_start_ns) / 1_000_000_000.0

    # 5. Exact Fraction analysis per workload
    workload_results: Dict[str, Any] = {}
    gate_a_all = True
    gate_c_by_workload: Dict[str, bool] = {}

    for w in WORKLOAD_ORDER:
        y_tr_hc = train_highc[w]["y"]
        r_tr_hc = train_highc[w]["ref_paired"]
        rd_tr_hc = train_ref_delayed_highc[w]
        mu_tr = frac_mean(y_tr_hc)

        y_tr_c1 = train_c1_diag[w]["y"]
        r_tr_c1 = train_c1_diag[w]["ref_paired"]

        # Deterministic Fisher-Yates permutation for permuted negative control (C=64 train + heldout)
        r_tr_perm = list(r_tr_hc)
        perm_rng.shuffle(r_tr_perm)
        ref_perm_ho: Dict[int, List[Fraction]] = {}
        for c in C_VALUES:
            rp = list(heldout_ref_paired[w][c])
            perm_rng.shuffle(rp)
            ref_perm_ho[c] = rp

        # Diagnostic lag-shifted half-period reference (C=64 train + heldout)
        half_tr = N_TRAIN_HIGHC // 2
        r_tr_lag = r_tr_hc[half_tr:] + r_tr_hc[:half_tr]
        ref_lag_ho: Dict[int, List[Fraction]] = {}
        half = N_HELDOUT // 2
        for c in C_VALUES:
            src = heldout_ref_paired[w][c]
            ref_lag_ho[c] = src[half:] + src[:half]

        # Evaluate modes
        m_unpaired = evaluate_mode_series(
            y_tr_hc, r_tr_hc, heldout_y[w], heldout_ref_paired[w], mu_tr, fixed_beta=Fraction(0)
        )
        m_beta_highc = evaluate_mode_series(
            y_tr_hc, r_tr_hc, heldout_y[w], heldout_ref_paired[w], mu_tr
        )
        m_beta_unit = evaluate_mode_series(
            y_tr_hc, r_tr_hc, heldout_y[w], heldout_ref_paired[w], mu_tr, fixed_beta=Fraction(1)
        )
        m_delayed = evaluate_mode_series(
            y_tr_hc, rd_tr_hc, heldout_y[w], heldout_ref_delayed[w], mu_tr
        )
        m_permuted = evaluate_mode_series(
            y_tr_hc, r_tr_perm, heldout_y[w], ref_perm_ho, mu_tr
        )
        m_beta_c1_diag = evaluate_mode_series(
            y_tr_c1, r_tr_c1, heldout_y[w], heldout_ref_paired[w], mu_tr
        )
        m_lag_diag = evaluate_mode_series(
            y_tr_hc, r_tr_lag, heldout_y[w], ref_lag_ho, mu_tr
        )

        # Gate (c) exact checks — primary estimator `beta_highC`
        gc_highc = compute_gate_c(m_beta_highc, m_unpaired, m_delayed, m_permuted)
        gc_unit = compute_gate_c(m_beta_unit, m_unpaired, m_delayed, m_permuted)
        gc_c1_diag = compute_gate_c(m_beta_c1_diag, m_unpaired, m_delayed, m_permuted)
        gate_c_by_workload[w] = gc_highc["pass"]

        # Signal-survival checks — primary `beta_highC`, co-primary `beta_unit`, diagnostic `beta_c1_diag`
        sd = sig_data[w]
        delta_cal = frac_mean(sd["cal_sig"]) - frac_mean(sd["cal_base"])
        sig_highc = compute_signal_survival(
            m_beta_highc["beta"], sd, heldout_y[w][SIG_C], heldout_ref_paired[w][SIG_C], mu_tr, delta_cal
        )
        sig_unit = compute_signal_survival(
            m_beta_unit["beta"], sd, heldout_y[w][SIG_C], heldout_ref_paired[w][SIG_C], mu_tr, delta_cal
        )
        sig_c1_diag = compute_signal_survival(
            m_beta_c1_diag["beta"], sd, heldout_y[w][SIG_C], heldout_ref_paired[w][SIG_C], mu_tr, delta_cal
        )
        if not sig_highc["pass"]:
            gate_a_all = False

        # Correlation diagnostics (exact r^2)
        r2_train_c64 = frac_r_squared(y_tr_hc, r_tr_hc)
        r2_train_c1_diag = frac_r_squared(y_tr_c1, r_tr_c1)
        r2_heldout_c64 = frac_r_squared(heldout_y[w][64], heldout_ref_paired[w][64])

        workload_results[w] = {
            "mu_train_ns": frac_str(mu_tr),
            "mu_train_us": round(float(mu_tr) / 1000.0, 3),
            "r2_paired_train_c64": frac_str(r2_train_c64),
            "r2_paired_train_c64_float": round(float(r2_train_c64), 6),
            "r2_paired_train_c1_diag": frac_str(r2_train_c1_diag),
            "r2_paired_train_c1_diag_float": round(float(r2_train_c1_diag), 6),
            "r2_paired_heldout_c64": frac_str(r2_heldout_c64),
            "r2_paired_heldout_c64_float": round(float(r2_heldout_c64), 6),
            "modes": {
                "unpaired": serialize_mode_result(m_unpaired),
                "paired_beta_highC": serialize_mode_result(m_beta_highc),
                "beta_unit": serialize_mode_result(m_beta_unit),
                "delayed": serialize_mode_result(m_delayed),
                "permuted": serialize_mode_result(m_permuted),
                "paired_beta_c1_diag": serialize_mode_result(m_beta_c1_diag),
                "lag_shifted_diag": serialize_mode_result(m_lag_diag),
            },
            "gate_c": gc_highc,
            "gate_c_beta_unit_diag": gc_unit,
            "gate_c_beta_c1_diag": gc_c1_diag,
            "signal_survival": serialize_signal_survival(sig_highc),
            "signal_survival_beta_unit": serialize_signal_survival(sig_unit),
            "signal_survival_beta_c1_diag": serialize_signal_survival(sig_c1_diag),
        }

    return {
        "elapsed_seconds": round(elapsed_s, 3),
        "sink_xor": sink & 0xFFFFFFFF,
        "gate_a_signal_survival_pass": gate_a_all,
        "gate_c_by_workload": gate_c_by_workload,
        "workloads": workload_results,
    }


# ---------------------------------------------------------------------------
# Hashing, freezing, and artifact writers
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def git_head_short() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=HERE, text=True, stderr=subprocess.DEVNULL
        ).strip()
    except Exception:
        return "unknown"


def write_freeze_spec() -> None:
    hashes = {name: sha256_file(HERE / name) for name in FROZEN_FILES}
    spec = {
        "experiment_id": EXPERIMENT_ID,
        "schema": "wall2-paired-ref-freeze/v2",
        "standing": "external-world single-host macOS CPU/OS hardware timing pilot ($0 GPU); NOT GPU/FlexHEG power telemetry",
        "frozen_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "sha256": hashes,
        "parameters": {
            "train_high_c": TRAIN_HIGH_C,
            "n_train_highc": N_TRAIN_HIGHC,
            "n_train_c1_diag": N_TRAIN_C1_DIAG,
            "c_values": list(C_VALUES),
            "kappa_grid": [frac_str(k) for k in KAPPA_GRID],
            "signal_band": [frac_str(SIGNAL_BAND_LO), frac_str(SIGNAL_BAND_HI)],
            "b_kill": frac_str(B_KILL),
            "b_practical_diag_only": frac_str(B_PRACTICAL_DIAG),
            "low_load_threshold_1m": LOW_LOAD_THRESHOLD,
            "low_load_max_wait_s": LOW_LOAD_MAX_WAIT_S,
            "low_load_poll_s": LOW_LOAD_POLL_S,
            "seed": SEED,
            "perm_seed": PERM_SEED,
            "n_heldout": N_HELDOUT,
            "n_sig": N_SIG,
            "sig_c": SIG_C,
            "inter_repeat_sleep_s": INTER_REPEAT_SLEEP_S,
            "delayed_block_pause_s": DELAYED_BLOCK_PAUSE_S,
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
            "primary_estimator": "paired_beta_highC (OLS trained at C=64, frozen)",
            "co_primary_dumb_baseline": "beta_unit (fixed beta=1, zero fitting, Y - R)",
            "PASS": "gate_a AND gate_b AND gate_d AND gate_c(int_hash_mix) AND gate_c(mem_stream_checksum)",
            "MIXED": "gate_a AND gate_b AND gate_d AND (gate_c(int_hash_mix) OR gate_c(mem_stream_checksum))",
            "DEFEATED": "otherwise",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def verify_freeze_spec() -> Dict[str, Any]:
    if not FREEZE_PATH.exists():
        raise SystemExit("ABORT: FREEZE-SPEC.json missing; freeze Step A before running.")
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for name, expected in spec["sha256"].items():
        actual = sha256_file(HERE / name)
        if actual != expected:
            raise SystemExit(f"ABORT: SHA-256 mismatch for {name}: expected {expected}, got {actual}")
    return spec


def render_results_md(payload: Dict[str, Any]) -> str:
    hw = payload["host_env"]
    lp = hw["low_load_protocol"]
    an = payload["analytical"]
    emp = payload["empirical"]
    lines: List[str] = [
        f"# {EXPERIMENT_ID} — Results",
        "",
        f"**Overall verdict:** **`{payload['overall_verdict']}`**",
        "",
        "> **Standing caveat:** `external-world` single-host macOS CPU/OS hardware timing pilot (`$0` GPU). "
        "This does **NOT** measure datacenter GPU power telemetry, FlexHEG channels, or multi-node compute smuggling.",
        "",
        "## 1. Execution Provenance & Low-Load Protocol",
        "",
        f"- **Run timestamp (UTC):** `{payload['run_at_utc']}`",
        f"- **Frozen spec SHA-256:** `{payload['freeze_spec_sha256']}`",
        f"- **Host:** `{hw['system']} {hw['release']} ({hw['machine']})`, `{hw['cpu_count']}` CPUs, Python `{hw['python']}`",
        f"- **Load average before wait:** `{lp['load_avg_before_wait']}` (threshold `<= {lp['threshold_1m']}`, max wait `{lp['max_wait_s']}s`)",
        f"- **Waited for low load:** `{lp['waited_for_low_load']}` (`{lp['wait_elapsed_s']}s`); met at start: `{lp['low_load_met_at_start']}`",
        f"- **Load average at start / end:** `{lp['load_avg_start']}` / `{hw['load_avg_end']}`",
        f"- **Collection elapsed:** `{emp['elapsed_seconds']}s`",
        f"- **Arithmetic:** Exact `fractions.Fraction` (zero floats in fitting or verdict logic; decimal columns are display-only).",
        "",
        "## 2. Gate Summary (Primary estimator: `beta_highC`, trained at `C=64`)",
        "",
        "| Gate | Result | Criterion |",
        "|---|---|---|",
        f"| **(a) Signal survival** | `{'PASS' if emp['gate_a_signal_survival_pass'] else 'FAIL'}` | Both workloads: `real_pos`, `exact_pos` in `[4/5, 6/5]`; contaminated-ref controls rejected |",
        f"| **(b) 3-param non-false-kill** | `{'PASS' if an['gate_b_analytical_3param_pass'] else 'FAIL'}` | `θγ=0.01`, AR(1) vs indep repeats, pure `1/C`, pure floor `1/100`, mixed exact recovery |",
        f"| **(c) macOS `int_hash_mix`** | `{'PASS' if emp['gate_c_by_workload']['int_hash_mix'] else 'FAIL'}` | `b_paired_highC < min(b_unpaired, b_delayed, b_permuted)` and `b_paired_highC <= 1/2500` |",
        f"| **(c) macOS `mem_stream_checksum`** | `{'PASS' if emp['gate_c_by_workload']['mem_stream_checksum'] else 'FAIL'}` | `b_paired_highC < min(b_unpaired, b_delayed, b_permuted)` and `b_paired_highC <= 1/2500` |",
        f"| **(d) Finite-`τ` OU collapse cap** | `{'PASS' if an['gate_d_ou_collapse_cap_pass'] else 'FAIL'}` | Exact cap `121/40` (`3.025`), `J_var(C) < 121/40`, `J_static(73) > 121/40` |",
        "",
        "## 3. Signal Survival Checks (Gate a: `beta_highC` vs `beta_unit` vs `beta_c1_diag`)",
        "",
        "| Workload | Estimator | `β` | `Δ_cal` (µs) | `ρ_real_pos` | In `[4/5,6/5]` | `ρ_real_contam` | Rejected | `ρ_exact_pos` | `ρ_exact_contam` | Pass |",
        "|---|---|---:|---:|---:|:---:|---:|:---:|---:|---:|:---:|",
    ]
    for w in WORKLOAD_ORDER:
        wd = emp["workloads"][w]
        for label, key in (
            ("`beta_highC` (primary)", "signal_survival"),
            ("`beta_unit` (dumb=1)", "signal_survival_beta_unit"),
            ("`beta_c1_diag` (v1)", "signal_survival_beta_c1_diag"),
        ):
            s = wd[key]
            lines.append(
                f"| `{w}` | {label} | `{s['beta_float']}` | {s['delta_cal_us']} | `{s['rho_real_pos_float']}` "
                f"| `{s['rho_real_pos_in_band']}` | `{s['rho_real_contam_neg_float']}` "
                f"| `{s['rho_real_contam_neg_rejected']}` | `{s['rho_exact_pos_float']}` "
                f"| `{s['rho_exact_contam_neg_float']}` | `{s['pass']}` |"
            )

    lines.extend([
        "",
        "## 4. Real macOS Paired-Reference Fits (Gate c, `b_kill = 1/2500 = 0.0004`)",
        "",
        "> Diagnostic practical reference `1/100 = 0.01` (`10%` SD floor) is shown in the last column **for context only** and never replaces `b_kill = 1/2500`.",
        "",
    ])
    for w in WORKLOAD_ORDER:
        wd = emp["workloads"][w]
        gc_w = wd["gate_c"]
        gc_u = wd["gate_c_beta_unit_diag"]
        lines.extend([
            f"### `{w}` (mean `{wd['mu_train_us']} µs`, train `C=64 r² = {wd['r2_paired_train_c64_float']}`, train `C=1 r² = {wd['r2_paired_train_c1_diag_float']}`, held-out `C=64 r² = {wd['r2_paired_heldout_c64_float']}`)",
            "",
            "| Mode | `β` | `V(64)` (`CV²`) | `R_old` | `a` | `s` | `κ` | **`b` (3-param)** | `b_2param` | `<=1/2500` | `<=1/100` (diag) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|",
        ])
        for mname in (
            "unpaired",
            "paired_beta_highC",
            "beta_unit",
            "delayed",
            "permuted",
            "paired_beta_c1_diag",
            "lag_shifted_diag",
        ):
            md = wd["modes"][mname]
            f3 = md["fit_3param"]
            f2 = md["fit_2param_sensitivity"]
            lines.append(
                f"| `{mname}` | {md['beta_float']} | {md['v_norm_float']['64']} | {md['r_old_float']} "
                f"| {f3['a_float']} | {f3['s_float']} | {f3['kappa_float']} | **{f3['b_float']}** "
                f"| {f2['b_float']} | `{f3['b_le_b_kill']}` | `{f3['b_le_b_practical_1_100_diag']}` |"
            )
        lines.extend([
            "",
            f"- **`beta_highC` Gate (c):** `b < b_unpaired` `{gc_w['b_paired_lt_b_unpaired']}`, "
            f"`b < b_delayed` `{gc_w['b_paired_lt_b_delayed']}`, "
            f"`b < b_permuted` `{gc_w['b_paired_lt_b_permuted']}`, "
            f"`b <= 1/2500` `{gc_w['b_paired_le_b_kill']}` "
            f"(diag `<= 1/100`: `{gc_w['b_paired_le_b_practical_1_100_diag']}`)",
            f"- **`beta_unit` (co-primary dumb baseline):** `b < b_unpaired` `{gc_u['b_paired_lt_b_unpaired']}`, "
            f"`b < b_delayed` `{gc_u['b_paired_lt_b_delayed']}`, "
            f"`b < b_permuted` `{gc_u['b_paired_lt_b_permuted']}`, "
            f"`b <= 1/2500` `{gc_u['b_paired_le_b_kill']}` "
            f"(diag `<= 1/100`: `{gc_u['b_paired_le_b_practical_1_100_diag']}`)",
            f"- Raw `V(64)` for `beta_highC` strictly lower than unpaired/delayed/permuted: "
            f"`{gc_w['v64_paired_lt_v64_unpaired']}` / `{gc_w['v64_paired_lt_v64_delayed']}` / `{gc_w['v64_paired_lt_v64_permuted']}`",
            "",
        ])

    lines.extend([
        "## 5. Analytical Checks (Gates b & d)",
        "",
        "### Shock residual `V(C) = 1/(1 + θγC)` (no false kill under 3-param model)",
        "",
        "| `θγ` | `R_old` (exact) | False kill (`>1/2`)? | Fitted `b` | `weighted_sse` |",
        "|---|---:|:---:|---:|---:|",
    ])
    for row in an["shock_residual_checks"]:
        lines.append(
            f"| `{row['theta_gamma']}` | `{row['r_old']}` | `{row['r_old_would_false_kill']}` "
            f"| `{row['fit_b']}` | `{row['weighted_sse']}` |"
        )

    lines.extend([
        "",
        "### AR(1) contiguous bin averaging vs independent repeats",
        "",
        "| `φ` | `R_AR1(64)/R_AR1(4)` | Exceeds `1/2`? |",
        "|---|---:|:---:|",
    ])
    for row in an["ar1_contiguous_checks"]:
        lines.append(f"| `{row['phi']}` | `{row['r_contiguous_float']}` | `{row['exceeds_old_kill_half']}` |")

    ou = an["ou_finite_tau"]
    lines.extend([
        "",
        f"- Independent repeats: `R_indep = {an['independent_pure_1_over_c']['r_old']}`, fitted `b = {an['independent_pure_1_over_c']['fit_b']}`.",
        f"- Pure floor control (`b = 1/100`): fitted `b = {an['pure_floor_control']['fit_b']}`, killed = `{an['pure_floor_control']['killed']}`.",
        f"- Mixed model recovery (`b = 1/1000`): fitted `b = {an['mixed_model_recovery']['fit_b']}`, `weighted_sse = {an['mixed_model_recovery']['weighted_sse']}`.",
        f"- Finite-`τ=10` OU cap: exact `K_0 = {ou['exact_cap']}` (`{ou['exact_cap_float']}`). "
        f"Variational upper bound stays strictly below `121/40` up to `C=10^9`, while static bias (`τ→∞`, `A=1, F=2`) crosses `121/40` at `C = {ou['static_bias_crossover']['crossover_C']}` (`J_static(73) = {ou['static_bias_crossover']['j_static_73']}`).",
        "",
    ])
    return "\n".join(lines)


def write_outputs(payload: Dict[str, Any]) -> None:
    RESULTS_JSON_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    md_text = render_results_md(payload)
    RESULTS_MD_PATH.write_text(md_text, encoding="utf-8")

    status = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-world",
        "overall_verdict": payload["overall_verdict"],
        "quarantined": False,
        "erratum_path": None,
        "external_private_files": [],
        "freeze_spec_path": "empirical/external/wall2-paired-ref-v2/FREEZE-SPEC.json",
        "freeze_spec_sha256": payload["freeze_spec_sha256"],
        "manifest_sha256": sha256_file(RESULTS_JSON_PATH),
        "results_path": "empirical/external/wall2-paired-ref-v2/RESULTS.md",
        "results_sha256": sha256_file(RESULTS_MD_PATH),
        "declared_caveats": [
            "external-world single-host macOS CPU/OS hardware timing pilot ($0 GPU); NOT datacenter GPU or FlexHEG power telemetry",
            "Revises V1 by training primary beta_highC at C=64 (removing C=1 errors-in-variables attenuation), evaluating co-primary dumb baseline beta_unit=1 side-by-side, and logging a low-load wait protocol (threshold 12, max wait 45s)",
            "Strict kill threshold b_kill = 1/2500 is strictly unchanged; diagnostic 1/100 practical floor reference never replaces b_kill",
            "Single-host measurements reflect live shared macOS scheduling/cache/thermal conditions at run time",
        ],
    }
    STATUS_JSON_PATH.write_text(json.dumps(status, indent=2, sort_keys=True) + "\n", encoding="utf-8")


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
    load_proto = wait_for_low_load()

    analytical = run_analytical_checks()
    empirical = run_hardware_collection()
    load_end = os.getloadavg() if hasattr(os, "getloadavg") else (0.0, 0.0, 0.0)

    overall = compute_overall_verdict(
        gate_a_pass=empirical["gate_a_signal_survival_pass"],
        gate_b_pass=analytical["gate_b_analytical_3param_pass"],
        gate_c_by_workload=empirical["gate_c_by_workload"],
        gate_d_pass=analytical["gate_d_ou_collapse_cap_pass"],
    )

    payload: Dict[str, Any] = {
        "experiment_id": EXPERIMENT_ID,
        "schema": "wall2-paired-ref-results/v2",
        "standing": "external-world single-host macOS CPU/OS hardware timing pilot ($0 GPU); NOT GPU/FlexHEG power telemetry",
        "run_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": freeze_sha,
        "code_commit": git_head_short(),
        "host_env": {
            "system": platform.system(),
            "release": platform.release(),
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python": platform.python_version(),
            "low_load_protocol": load_proto,
            "load_avg_end": [round(x, 2) for x in load_end],
        },
        "overall_verdict": overall,
        "analytical": analytical,
        "empirical": empirical,
    }
    write_outputs(payload)
    print(
        f"{EXPERIMENT_ID} verdict={overall} "
        f"load_start={load_proto['load_avg_start'][0]} "
        f"load_end={round(load_end[0], 2)} "
        f"elapsed={empirical['elapsed_seconds']}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
