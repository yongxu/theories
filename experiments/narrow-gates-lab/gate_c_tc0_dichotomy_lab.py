#!/usr/bin/env python3
"""Gate C Lab: Finite n=12 Centered SVD Spectrum, Smooth Accuracy Tradeoff, and Random Restriction Probe.

Reuses read-only circuit generators from `williams-tc0-capp-lab` and evaluates:
  1. Exact algebraic matrix rank over Q (`exact_q_rank`) alongside 64x64 symmetric Jacobi SVD
     on n=12 THR o THR circuits across weight bounds W in {1, 2, 4, 8, 12, 16, 32}.
  2. Smooth sigmoid approximation accuracy-vs-rank tradeoff (normalized by analytic weight std)
     against discrete THR o THR (W=16), reporting both L1 discrepancy and centered eps-rank.
  3. Uniform structural comparison (`FLAT_CENTERED_SVD` v `CONTRACTING_RR` v
     `RESIDUAL_HIGH_VARIANCE`) applied identically across MAJ_12, THR o THR (W=1..16), Depth-3
     THR^3, and an unstructured 12-bit 3-round S-box+carry+MAJ TC^0 circuit (`Nonlinear_SPN_Carry_n12`),
     comparing shallow threshold vs shallow carry-SPN variance spectra without P/poly overclaims.

Runs cleanly under `python3 -B -O` using Python stdlib only.
Does NOT write absolute machine paths to output JSON.
"""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence

_HERE = Path(__file__).resolve().parent
_EXPS = _HERE.parent
sys.path.insert(0, str(_EXPS / "williams-tc0-capp-lab"))

from tc0_real_kernel_capp_lab import (  # noqa: E402
    build_split_half_matrix,
    eval_depth2_tc0,
    eval_depth3_tc0_point,
    eval_maj,
    eval_unstructured_ppoly,
    make_depth2_tc0,
)


def require(cond: bool, msg: str) -> None:
    """Runtime check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Exact Rational Rank & Symmetric Jacobi SVD
# ---------------------------------------------------------------------------

def exact_q_rank(mat: Sequence[Sequence[float]]) -> int:
    """Exact algebraic matrix rank over Q via exact integer/Fraction Gaussian elimination."""
    m = [[Fraction(x) for x in r] for r in mat]
    rows = len(m)
    cols = len(m[0]) if rows else 0
    rk = 0
    for c in range(cols):
        piv = -1
        for r in range(rk, rows):
            if m[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][c]
        for r in range(rk + 1, rows):
            if m[r][c] != 0:
                fac = m[r][c] / pv
                for k in range(c, cols):
                    m[r][k] -= fac * m[rk][k]
        rk += 1
    return rk


def jacobi_svd_full(mat: Sequence[Sequence[float]]) -> Dict[str, object]:
    """Compute exact singular values of m x m real matrix via symmetric Jacobi on M^T M."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    require(rows == cols and rows > 0, "Expected non-empty square matrix")
    m = rows

    g = [[0.0] * m for _ in range(m)]
    frob_sq = 0.0
    for i in range(m):
        ri = mat[i]
        for a in range(m):
            ria = float(ri[a])
            if ria == 0.0:
                continue
            frob_sq += ria * ria
            ga = g[a]
            for b in range(a, m):
                ga[b] += ria * float(ri[b])
    for a in range(m):
        for b in range(a):
            g[a][b] = g[b][a]

    scale = max(1.0, max(g[i][i] for i in range(m)))
    max_off = 0.0
    for _ in range(40):
        max_off = 0.0
        for p in range(m - 1):
            for q in range(p + 1, m):
                apq = g[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= 1e-12 * scale:
                    continue
                app, aqq = g[p][p], g[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                g[p][p] = app - t * apq
                g[q][q] = aqq + t * apq
                g[p][q] = g[q][p] = 0.0
                for k in range(m):
                    if k == p or k == q:
                        continue
                    gkp, gkq = g[k][p], g[k][q]
                    g[k][p] = g[p][k] = c * gkp - s * gkq
                    g[k][q] = g[q][k] = s * gkp + c * gkq
        if max_off <= 1e-11 * scale:
            break
    require(max_off <= 1e-9 * scale, f"Jacobi SVD did not converge: max_off={max_off}")

    sigmas = sorted((math.sqrt(max(0.0, g[i][i])) for i in range(m)), reverse=True)
    total_ev = sum(s * s for s in sigmas)
    require(abs(total_ev - frob_sq) <= 1e-4 * max(1.0, frob_sq), "SVD Parseval mismatch")

    def eps_rank_frob(eps: float) -> int:
        if frob_sq <= 1e-18:
            return 0
        cum = 0.0
        target = (1.0 - eps * eps) * frob_sq
        for idx, sv in enumerate(sigmas):
            cum += sv * sv
            if cum >= target - 1e-12 * frob_sq:
                return idx + 1
        return m

    return {
        "dim": m,
        "frob_sq": frob_sq,
        "sigmas": sigmas,
        "sigma_1": round(sigmas[0], 6),
        "sigma_8": round(sigmas[7], 6) if m > 7 else 0.0,
        "sigma_16": round(sigmas[15], 6) if m > 15 else 0.0,
        "sigma_64": round(sigmas[-1], 6),
        "stable_rank": round(frob_sq / max(1e-15, sigmas[0] ** 2), 4),
        "rank_frob_10pct": eps_rank_frob(0.10),
        "rank_frob_5pct": eps_rank_frob(0.05),
        "rank_frob_1pct": eps_rank_frob(0.01),
    }


def centered_svd_diagnostics(mat: Sequence[Sequence[float]], rank_cap: int = 24) -> Dict[str, object]:
    """Compute exact SVD on centered M_c = M - mean(M) to remove rank-1 DC bias."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    total = sum(float(mat[i][j]) for i in range(rows) for j in range(cols))
    mean_val = total / float(rows * cols)
    mat_c = [[float(mat[i][j]) - mean_val for j in range(cols)] for i in range(rows)]
    svd_c = jacobi_svd_full(mat_c)
    frob_sq_c = float(svd_c["frob_sq"])
    sigmas_c: List[float] = svd_c["sigmas"]  # type: ignore[assignment]
    if frob_sq_c <= 1e-18:
        rel_err_r24 = 0.0
        tail_energy_pct = 0.0
    else:
        tail_sq = sum(s * s for s in sigmas_c[rank_cap:])
        rel_err_r24 = math.sqrt(max(0.0, tail_sq) / frob_sq_c)
        tail_energy_pct = 100.0 * (max(0.0, tail_sq) / frob_sq_c)
    return {
        "matrix_mean": round(mean_val, 6),
        "centered_rank_frob_10pct": int(svd_c["rank_frob_10pct"]),
        "centered_rank_frob_5pct": int(svd_c["rank_frob_5pct"]),
        "centered_rank_frob_1pct": int(svd_c["rank_frob_1pct"]),
        "centered_stable_rank": svd_c["stable_rank"],
        "centered_rel_frob_err_r24": round(rel_err_r24, 6),
        "centered_tail_energy_r24_pct": round(tail_energy_pct, 4),
    }


# ---------------------------------------------------------------------------
# Smooth Sigmoid Accuracy-vs-Rank Tradeoff on THR o THR (n=12, W=16)
# ---------------------------------------------------------------------------

def smooth_sigmoid_tradeoff_suite(circ: Dict[str, object], betas: Sequence[float] = (0.5, 2.0, 8.0, 20.0)) -> List[Dict[str, object]]:
    """Evaluate centered eps-rank vs L1 approximation error across sigmoid temperatures beta."""
    n = int(circ["n"])
    hidden = circ["hidden"]
    top_w = circ["top_w"]
    top_theta = float(circ["top_theta"])

    # Compute analytic uniform-input std of hidden linear forms and top activation so beta scales cleanly
    hidden_stds = []
    for w, theta in hidden:
        # Uniform bit variance Var(x_i) = 1/4 => Var(sum w_i x_i) = 0.25 * sum w_i^2
        sd = max(1.0, math.sqrt(0.25 * sum(wi * wi for wi in w)))
        hidden_stds.append(sd)
    top_sd = max(1.0, math.sqrt(0.25 * sum(tw * tw for tw in top_w)))

    disc_mat = build_split_half_matrix(n, lambda x: eval_depth2_tc0(circ, x))
    rows_out: List[Dict[str, object]] = []

    for beta in betas:
        def eval_sig(x: int, b=beta) -> float:
            bits = [(x >> i) & 1 for i in range(n)]
            acc = 0.0
            for ((w, theta), tw, h_sd) in zip(hidden, top_w, hidden_stds):
                margin = (sum(wi * bi for wi, bi in zip(w, bits) if wi != 0) - float(theta) + 0.5) / h_sd
                arg = max(-30.0, min(30.0, b * margin))
                acc += float(tw) / (1.0 + math.exp(-arg))
            top_m = (acc - top_theta + 0.5) / top_sd
            arg_t = max(-30.0, min(30.0, b * top_m))
            return 1.0 / (1.0 + math.exp(-arg_t))

        s_mat = build_split_half_matrix(n, eval_sig)
        cen = centered_svd_diagnostics(s_mat, rank_cap=24)
        l1_sum = 0.0
        agree = 0
        total = 64 * 64
        for i in range(64):
            for j in range(64):
                d_v = float(disc_mat[i][j])
                s_v = float(s_mat[i][j])
                l1_sum += abs(s_v - d_v)
                if (1 if s_v >= 0.5 else 0) == int(d_v):
                    agree += 1
        rows_out.append({
            "beta": beta,
            "l1_err_vs_discrete": round(l1_sum / total, 6),
            "threshold_agreement_at_0_5": round(agree / total, 6),
            "centered_rank_frob_5pct": cen["centered_rank_frob_5pct"],
            "centered_rank_frob_1pct": cen["centered_rank_frob_1pct"],
            "centered_stable_rank": cen["centered_stable_rank"],
            "centered_tail_energy_r24_pct": cen["centered_tail_energy_r24_pct"],
        })
    return rows_out


# ---------------------------------------------------------------------------
# Uniform Generic Random-Restriction Probe & Structural Classifier
# ---------------------------------------------------------------------------

def generic_random_restriction_probe(
    n: int,
    eval_fn,
    p_keep: float = 0.35,
    trials: int = 64,
    seed: int = 20261206,
) -> Dict[str, float]:
    """Run an identical random-restriction estimator + non-constant survival probe on any 12-bit function."""
    rng = random.Random(seed + n * 19)
    nonconst = 0
    trial_probs: List[float] = []
    for _ in range(trials):
        alive = [i for i in range(n) if rng.random() < p_keep]
        if not alive:
            alive = [rng.randrange(n)]
        if len(alive) > 5:
            alive = sorted(rng.sample(alive, 5))
        fixed = [rng.randrange(2) for _ in range(n)]
        base_x = 0
        for idx in range(n):
            if fixed[idx]:
                base_x |= 1 << idx
        ones = 0
        tot = 1 << len(alive)
        for mask in range(tot):
            x = base_x
            for pos, bit_idx in enumerate(alive):
                if (mask >> pos) & 1:
                    x |= 1 << bit_idx
                else:
                    x &= ~(1 << bit_idx)
            ones += int(eval_fn(x))
        if 0 < ones < tot:
            nonconst += 1
        trial_probs.append(ones / float(tot))
    est_prob = sum(trial_probs) / float(trials)
    return {
        "rr_nonconst_frac": round(nonconst / float(trials), 4),
        "rr_est_prob": round(est_prob, 6),
    }


def classify_structural_regime(
    name: str,
    n: int,
    mat: List[List[float]],
    eval_fn,
    centered_rank_cap: int = 24,
    rr_nonconst_cap: float = 0.65,
) -> Dict[str, object]:
    """Classify purely from structural observables (NO peeking at exact_prob)."""
    q_rank = exact_q_rank(mat)
    cen = centered_svd_diagnostics(mat, rank_cap=centered_rank_cap)
    rr = generic_random_restriction_probe(n, eval_fn, p_keep=0.35, trials=64, seed=20261206)

    m = len(mat)
    exact_prob = sum(sum(r) for r in mat) / float(m * m)
    rr_abs_err = abs(rr["rr_est_prob"] - exact_prob)

    c_r5 = int(cen["centered_rank_frob_5pct"])
    if c_r5 <= centered_rank_cap:
        regime = "FLAT_CENTERED_SVD"
    elif rr["rr_nonconst_frac"] <= rr_nonconst_cap:
        regime = "CONTRACTING_RR"
    else:
        regime = "RESIDUAL_HIGH_VARIANCE"

    return {
        "name": name,
        "regime": regime,
        "exact_prob": round(exact_prob, 6),
        "exact_q_rank": q_rank,
        "centered_rank_frob_5pct": c_r5,
        "centered_rank_frob_1pct": int(cen["centered_rank_frob_1pct"]),
        "centered_stable_rank": cen["centered_stable_rank"],
        "centered_rel_frob_err_r24": cen["centered_rel_frob_err_r24"],
        "centered_tail_energy_r24_pct": cen["centered_tail_energy_r24_pct"],
        "rr_nonconst_frac": rr["rr_nonconst_frac"],
        "rr_est_prob": rr["rr_est_prob"],
        "rr_capp_abs_err": round(rr_abs_err, 6),
    }


def run_gate_c() -> Dict[str, object]:
    rng = random.Random(20261206)

    weight_sweep_rows: List[Dict[str, object]] = []
    structural_rows: List[Dict[str, object]] = []
    smooth_tradeoff_rows: List[Dict[str, object]] = []

    for w_bound in (1, 2, 4, 8, 12, 16, 32):
        circ = make_depth2_tc0(n=12, s=3, weight_bound=w_bound, gate_fanin=12, rng=rng)
        mat = build_split_half_matrix(12, lambda x, c=circ: eval_depth2_tc0(c, x))
        q_rank = exact_q_rank(mat)
        svd_raw = jacobi_svd_full(mat)
        cen = centered_svd_diagnostics(mat, rank_cap=24)

        weight_sweep_rows.append({
            "W": w_bound,
            "exact_q_rank": q_rank,
            "raw_rank_frob_5pct": svd_raw["rank_frob_5pct"],
            "centered_rank_frob_5pct": cen["centered_rank_frob_5pct"],
            "centered_stable_rank": cen["centered_stable_rank"],
            "centered_tail_energy_r24_pct": cen["centered_tail_energy_r24_pct"],
        })

        if w_bound == 16:
            smooth_tradeoff_rows = smooth_sigmoid_tradeoff_suite(circ)

        if w_bound in (1, 2, 4, 8, 16):
            structural_rows.append(
                classify_structural_regime(
                    f"THR_o_THR(n=12,s=3,W={w_bound})", 12, mat, lambda x, c=circ: eval_depth2_tc0(c, x)
                )
            )

    mat_maj = build_split_half_matrix(12, lambda x: eval_maj(12, x))
    structural_rows.append(classify_structural_regime("MAJ_12(d=1)", 12, mat_maj, lambda x: eval_maj(12, x)))

    l1 = [([rng.choice((-4, -2, -1, 1, 2, 4)) for _ in range(12)], rng.randint(-2, 2)) for _ in range(6)]
    l2 = [([rng.choice((-3, -2, -1, 1, 2, 3)) for _ in range(6)], rng.randint(-1, 1)) for _ in range(5)]
    top3_w = [1, 1, 1, 1, 1]
    mat_d3 = build_split_half_matrix(12, lambda x: eval_depth3_tc0_point(12, l1, l2, top3_w, 3, x))
    structural_rows.append(
        classify_structural_regime("Depth3_THR3_W4_s6_5", 12, mat_d3, lambda x: eval_depth3_tc0_point(12, l1, l2, top3_w, 3, x))
    )

    mat_spn = build_split_half_matrix(12, lambda x: eval_unstructured_ppoly(12, x))
    spn_row = classify_structural_regime(
        "Nonlinear_SPN_Carry_n12", 12, mat_spn, lambda x: eval_unstructured_ppoly(12, x)
    )
    structural_rows.append(spn_row)

    # Assertions matching exact findings (no extrapolation beyond n=12)
    maj_row = next(r for r in structural_rows if r["name"] == "MAJ_12(d=1)")
    require(maj_row["regime"] == "FLAT_CENTERED_SVD" and maj_row["centered_tail_energy_r24_pct"] == 0.0, "MAJ_12 check failed")
    require(spn_row["regime"] == "RESIDUAL_HIGH_VARIANCE", "Expected Nonlinear_SPN_Carry_n12 in RESIDUAL_HIGH_VARIANCE")
    require(spn_row["centered_rank_frob_5pct"] >= 50 and spn_row["centered_stable_rank"] >= 15.0, "Expected high centered SPN rank")
    require(spn_row["centered_tail_energy_r24_pct"] > 20.0, "Expected > 20% SPN tail energy outside rank 24")

    report = {
        "gate": "C",
        "scope_note": "Finite n=12 (64x64 split-half) comparison between structured threshold TC^0 circuits and an unstructured 3-round S-box+carry+MAJ TC^0 circuit; makes no asymptotic TC^0 vs P/poly claim.",
        "thr_o_thr_weight_sweep_n12": weight_sweep_rows,
        "smooth_vs_accuracy_tradeoff_w16": smooth_tradeoff_rows,
        "structural_regime_classification": structural_rows,
    }
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "gate_c_tc0_dichotomy.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    res = run_gate_c()
    print(json.dumps({
        "gate": res["gate"],
        "w_sweep": [(r["W"], r["exact_q_rank"], r["centered_rank_frob_5pct"], r["centered_stable_rank"]) for r in res["thr_o_thr_weight_sweep_n12"]],
        "smooth_tradeoff_w16": res["smooth_vs_accuracy_tradeoff_w16"],
        "regimes": [
            (r["name"], r["regime"], r["centered_rank_frob_5pct"], r["centered_tail_energy_r24_pct"], r["rr_nonconst_frac"])
            for r in res["structural_regime_classification"]
        ],
    }, indent=2))
