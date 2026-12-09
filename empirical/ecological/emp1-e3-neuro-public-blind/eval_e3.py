"""Pre-registered no-peeking evaluator for EMP1-E3 (E3a Zenodo 5648055 SCR + E3b Adalearn Pupil)."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
import statistics
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
DATA_DIR = HERE / "data"
RESULTS_DIR = HERE / "results"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
PERM_SEED = 20261209
N_PERM = 10000

FROZEN_CODE_FILES = ("PROTOCOL.md", "eval_e3.py")
DATA_FILES = (
    "data/e3a_scr/data_SCR_long_iu_hamburg_reading.csv",
    "data/e3b_pupil/behavioural_df.csv",
    "data/e3b_pupil/computational_var_df.csv",
    "data/e3b_pupil/outcome_epoched_pupil_df.csv",
    "data/e3b_pupil/outcome_epochs_columns_df.csv",
    "data/e3b_pupil/outcome_epochs_time_df.csv",
    "data/e3b_pupil/exclude_participants_behav_cor_df.csv",
    "data/e3b_pupil/exclude_participants_pupil_analysis_df.csv",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                return h.hexdigest()
            h.update(chunk)


def paired_perm_p_gt(diffs: list[float], seed: int = PERM_SEED, n_perm: int = N_PERM) -> float:
    """One-sided paired sign-flip permutation p-value testing mean(diffs) > 0."""
    if not diffs:
        return 1.0
    obs = sum(diffs) / len(diffs)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        s = sum(d if rng.random() < 0.5 else -d for d in diffs) / len(diffs)
        if s >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


def pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 3:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    dx = sum((x - mx) ** 2 for x in xs)
    dy = sum((y - my) ** 2 for y in ys)
    den = math.sqrt(dx * dy)
    return num / den if den > 1e-12 else 0.0


def ols_fit_predict(x_train: list[float], y_train: list[float], x_test: list[float]) -> tuple[list[float], float]:
    """Fit simple 1D OLS on train split only, return test predictions and R^2_test."""
    n = len(x_train)
    if n < 3:
        m = sum(y_train) / len(y_train) if y_train else 0.0
        return [m] * len(x_test), 0.0
    mx = sum(x_train) / n
    my = sum(y_train) / n
    vx = sum((x - mx) ** 2 for x in x_train)
    slope = sum((x - mx) * (y - my) for x, y in zip(x_train, y_train)) / vx if vx > 1e-12 else 0.0
    intercept = my - slope * mx
    preds = [intercept + slope * x for x in x_test]
    if not x_test:
        return preds, 0.0
    return preds, slope


# ---------------------------------------------------------------------------
# E3a: NS-09 Dual-Trace Extinction vs Single-Scalar Rivals (Zenodo 5648055)
# ---------------------------------------------------------------------------
def load_e3a_subjects(csv_path: Path) -> dict[str, dict[str, dict[int, float]]]:
    """Return {sub_id: {phase: {trial: CS+ - CS- diff SCR}}}."""
    raw: dict[str, dict[tuple[str, int], dict[int, float]]] = defaultdict(lambda: defaultdict(dict))
    with csv_path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            sid = row["id"].strip()
            ph = row["phase"].strip()
            tr = int(row["trial"])
            stim = int(row["stimulus"])
            raw_scr = row["scr"].strip()
            if raw_scr in ("", "NA", "na", "NaN", "nan"):
                continue
            val = float(raw_scr)
            raw[sid][(ph, tr)][stim] = val
    out: dict[str, dict[str, dict[int, float]]] = {}
    for sid, pmap in sorted(raw.items(), key=lambda kv: int(kv[0]) if kv[0].isdigit() else kv[0]):
        s_phases: dict[str, dict[int, float]] = defaultdict(dict)
        for (ph, tr), stims in pmap.items():
            if 1 in stims and 2 in stims:
                s_phases[ph][tr] = stims[1] - stims[2]
        out[sid] = dict(s_phases)
    return out


def _fit_e3a_subject_models(acq: list[float], ex: list[float]) -> dict[str, Any]:
    """Fit ONLY on ACQ + EX trajectories; return frozen predictors for REIN(1..4) + REEX(1..4)."""
    # Grid search strictly on ACQ + EX SSE per model family
    best_dt = (1e18, 0.25, 0.03, 0.30, 0.50)
    for alpha_e in (0.15, 0.30, 0.45):
        for lam_e in (0.02, 0.06, 0.12):
            for eta_i in (0.15, 0.30, 0.50):
                e = 0.0
                inh = 0.0
                sse = 0.0
                for y in acq:
                    pred = e
                    sse += (y - pred) ** 2
                    e = e + alpha_e * (max(0.0, y) - e)
                for y in ex:
                    pred = e - inh
                    sse += (y - pred) ** 2
                    e = (1.0 - lam_e) * e
                    inh = inh + eta_i * max(0.0, e - max(0.0, y) - inh)
                if sse < best_dt[0]:
                    best_dt = (sse, alpha_e, lam_e, eta_i, e, inh)

    best_rw = (1e18, 0.25, 0.25, 0.0)
    for alpha_acq in (0.15, 0.30, 0.45):
        for alpha_ex in (0.15, 0.30, 0.50):
            v = 0.0
            sse = 0.0
            for y in acq:
                sse += (y - v) ** 2
                v = v + alpha_acq * (max(0.0, y) - v)
            for y in ex:
                sse += (y - v) ** 2
                v = (1.0 - alpha_ex) * v
            if sse < best_rw[0]:
                best_rw = (sse, alpha_acq, alpha_ex, v)

    acq_late = sum(acq[-3:]) / max(1, len(acq[-3:]))
    ex_late = sum(ex[-3:]) / max(1, len(ex[-3:]))
    return {
        "dt": {"e_end": best_dt[4], "i_end": best_dt[5], "lam_e": best_dt[2], "eta_i": best_dt[3]},
        "rw": {"v_end": best_rw[3], "alpha_ex": best_rw[2]},
        "acq_late": acq_late,
        "ex_late": ex_late,
    }


def _predict_e3a_test(fitted: dict[str, Any], n_rein: int = 4, n_reex: int = 4) -> dict[str, list[float]]:
    """Predict REIN(1..4) + REEX(1..4) using fitted ACQ+EX state (constants fixed by protocol, no test peeking)."""
    # M_DualTrace: context/US reinstatement releases 70% of inhibitory lid (m_ctx = 0.30), then REEX re-establishes lid
    dt = fitted["dt"]
    e = dt["e_end"]
    inh = dt["i_end"]
    lam_e = dt["lam_e"]
    eta_i = dt["eta_i"]
    m_ctx = 0.30
    preds_dt: list[float] = []
    for t in range(n_rein):
        gate = m_ctx + (1.0 - m_ctx) * (t / max(1, n_rein)) * 0.35
        preds_dt.append(max(-0.5, e - gate * inh))
        e = (1.0 - lam_e) * e
    for _ in range(n_reex):
        preds_dt.append(max(-0.5, e - 0.85 * inh))
        e = (1.0 - lam_e) * e
        inh = inh + eta_i * max(0.0, e - inh) * 0.25

    # R1_SingleRW: single trace decays from V_end without lid release
    rw = fitted["rw"]
    v = rw["v_end"]
    a_ex = rw["alpha_ex"]
    preds_rw: list[float] = []
    for _ in range(n_rein + n_reex):
        preds_rw.append(v)
        v = (1.0 - a_ex) * v

    # R2_SingleHysteresis_Reinstated: single trace + fixed US reinstatement shock rebound (0.45 * acq_late) decaying at a_ex
    v2 = rw["v_end"] + 0.45 * max(0.0, fitted["acq_late"])
    preds_r2: list[float] = []
    for _ in range(n_rein + n_reex):
        preds_r2.append(v2)
        v2 = (1.0 - a_ex) * v2

    # R3_EndEX_Null: constant late-EX level
    preds_r3 = [fitted["ex_late"]] * (n_rein + n_reex)

    return {
        "M_DualTrace": preds_dt,
        "R1_SingleRW": preds_rw,
        "R2_SingleHysteresis_Reinstated": preds_r2,
        "R3_EndEX_Null": preds_r3,
    }


def run_e3a(csv_path: Path) -> dict[str, Any]:
    subjects = load_e3a_subjects(csv_path)
    revivals: list[float] = []
    rmses: dict[str, list[float]] = defaultdict(list)
    corrs: dict[str, list[float]] = defaultdict(list)
    for sid, phs in subjects.items():
        acq = [phs["ACQ"][t] for t in sorted(phs.get("ACQ", {}))]
        ex = [phs["EX"][t] for t in sorted(phs.get("EX", {}))]
        rein = [phs["REIN"][t] for t in sorted(phs.get("REIN", {}))]
        reex = [phs["REEX"][t] for t in sorted(phs.get("REEX", {}))]
        if len(acq) < 5 or len(ex) < 5 or not rein:
            continue
        revivals.append((sum(rein[:2]) / len(rein[:2])) - (sum(ex[-2:]) / len(ex[-2:])))
        fitted = _fit_e3a_subject_models(acq, ex)
        preds = _predict_e3a_test(fitted, n_rein=len(rein), n_reex=len(reex))
        y_true = rein + reex
        for mname, y_hat in preds.items():
            rmse = math.sqrt(sum((yt - yh) ** 2 for yt, yh in zip(y_true, y_hat)) / len(y_true))
            rmses[mname].append(rmse)
            corrs[mname].append(pearson_r(y_true, y_hat))

    p_revival = paired_perm_p_gt(revivals)
    diff_rw = [r1 - dt for dt, r1 in zip(rmses["M_DualTrace"], rmses["R1_SingleRW"])]
    diff_r2 = [r2 - dt for dt, r2 in zip(rmses["M_DualTrace"], rmses["R2_SingleHysteresis_Reinstated"])]
    p_vs_rw = paired_perm_p_gt(diff_rw)
    p_vs_r2 = paired_perm_p_gt(diff_r2)

    mean_rmse = {k: round(sum(v) / len(v), 6) for k, v in rmses.items()}
    return {
        "n_subjects": len(revivals),
        "n_test_points": len(revivals) * 8,
        "mean_reinstatement_revival": round(sum(revivals) / len(revivals), 6),
        "p_revival": round(p_revival, 6),
        "mean_rmse": mean_rmse,
        "mean_subject_corr": {k: round(sum(v) / len(v), 6) for k, v in corrs.items()},
        "rmse_advantage_vs_R1_SingleRW": round(sum(diff_rw) / len(diff_rw), 6),
        "p_vs_R1_SingleRW": round(p_vs_rw, 6),
        "rmse_advantage_vs_R2_SingleHysteresis": round(sum(diff_r2) / len(diff_r2), 6),
        "p_vs_R2_SingleHysteresis": round(p_vs_r2, 6),
        "verdicts": {
            "E3a_H1_reinstatement_revival_present": "PASS" if p_revival < 0.05 and sum(revivals) > 0 else "DEFEATED",
            "E3a_H2_dual_trace_beats_single_rw": "PASS" if p_vs_rw < 0.05 and sum(diff_rw) > 0 else "DEFEATED",
            "E3a_H3_dual_trace_beats_hysteresis_rival": "PASS" if p_vs_r2 < 0.05 and sum(diff_r2) > 0 else "DEFEATED",
        },
    }


# ---------------------------------------------------------------------------
# E3b: NS-08 Pupillometry & Unexpected Uncertainty Reset (Adalearn Pupil)
# ---------------------------------------------------------------------------
def _causal_lcne_filter(outcomes: list[int], sessions: list[int], hazard: float = 0.03) -> list[dict[str, float]]:
    """Purely causal Bayesian change-point hazard filter over binary outcomes (no peeking at ideal_observer)."""
    # Maintain discretized run-length posterior over r in 0..max_r
    max_r = 60
    r_probs = [1.0] + [0.0] * max_r
    alphas = [1.0] * (max_r + 1)
    betas = [1.0] * (max_r + 1)
    prev_sess = None
    out: list[dict[str, float]] = []
    rw_p = 0.5
    rw_alpha = 0.15
    exp_var_ema = 0.25

    for y, sess in zip(outcomes, sessions):
        if sess != prev_sess:
            r_probs = [1.0] + [0.0] * max_r
            alphas = [1.0] * (max_r + 1)
            betas = [1.0] * (max_r + 1)
            rw_p = 0.5
            exp_var_ema = 0.25
            prev_sess = sess

        # Predictive probability before observing y
        p_pred_terms = [rp * (a / (a + b)) for rp, a, b in zip(r_probs, alphas, betas)]
        p_pred = max(1e-4, min(1.0 - 1e-4, sum(p_pred_terms)))
        u_exp = p_pred * (1.0 - p_pred)

        # Predictive likelihood of y under each run length
        liks = [
            (a / (a + b)) if y == 1 else (b / (a + b))
            for a, b in zip(alphas, betas)
        ]
        # Growth + changepoint hazard
        new_r = [0.0] * (max_r + 1)
        new_r[0] = hazard * sum(rp * lk for rp, lk in zip(r_probs, liks))
        for r in range(max_r):
            target = min(max_r, r + 1)
            new_r[target] += (1.0 - hazard) * r_probs[r] * liks[r]
        z = sum(new_r)
        if z > 1e-15:
            new_r = [v / z for v in new_r]
        else:
            new_r = [1.0] + [0.0] * max_r

        # Unexpected uncertainty = change-point posterior mass at short run lengths (r <= 2)
        u_unexp = sum(new_r[:3])

        # Update sufficient statistics shifted by run length
        new_a = [1.0 + y] + [alphas[min(r, max_r)] + y for r in range(max_r)]
        new_b = [1.0 + (1 - y)] + [betas[min(r, max_r)] + (1 - y) for r in range(max_r)]
        r_probs, alphas, betas = new_r, new_a, new_b

        # R1 Fixed-alpha RW |RPE|
        abs_rpe = abs(y - rw_p)
        rw_p = rw_p + rw_alpha * (y - rw_p)

        # R2 Expected-uncertainty-only EMA
        exp_var_ema = 0.90 * exp_var_ema + 0.10 * u_exp

        out.append({
            "u_unexp": u_unexp,
            "u_exp": u_exp,
            "abs_rpe": abs_rpe,
            "exp_var_ema": exp_var_ema,
        })
    return out


def run_e3b(pupil_dir: Path) -> dict[str, Any]:
    with (pupil_dir / "exclude_participants_behav_cor_df.csv").open(newline="", encoding="utf-8") as f:
        ex_beh = {row["participant"].strip().zfill(2) for row in csv.DictReader(f)}
    with (pupil_dir / "exclude_participants_pupil_analysis_df.csv").open(newline="", encoding="utf-8") as f:
        ex_pup = {row["exclude_participant"].strip().zfill(2) for row in csv.DictReader(f)}
    excluded = ex_beh | ex_pup

    # Load trial-level computational_var_df & behavioural_df (per participant, trial 0..N-1)
    by_sub_trials: dict[str, list[dict[str, Any]]] = defaultdict(list)
    with (pupil_dir / "computational_var_df.csv").open(newline="", encoding="utf-8") as f1, (
        pupil_dir / "behavioural_df.csv"
    ).open(newline="", encoding="utf-8") as f2:
        for r1, r2 in zip(csv.DictReader(f1), csv.DictReader(f2)):
            pid = r1["participant"].strip().zfill(2)
            lr_raw = r1["cleaned_learning_rate_estimate"].strip()
            dist_raw = r2["outcome_dist_to_cp"].strip()
            by_sub_trials[pid].append({
                "outcome": int(float(r1["outcome"])),
                "session": int(float(r1["task_session"])),
                "lr": float(lr_raw) if lr_raw not in ("", "NA", "na", "nan", "NaN") else None,
                "dist_cp": int(float(dist_raw)) if dist_raw not in ("", "NA", "na", "nan", "NaN") else None,
            })

    # Load epoched pupil columns + values (post-outcome t in [0.30s, 1.39s] => indices 33..99)
    pupil_by_sub_idx: dict[str, dict[int, float]] = defaultdict(dict)
    cols_idx = [str(i) for i in range(33, 100)]
    with (pupil_dir / "outcome_epochs_columns_df.csv").open(newline="", encoding="utf-8") as fc, (
        pupil_dir / "outcome_epoched_pupil_df.csv"
    ).open(newline="", encoding="utf-8") as fp:
        for rc, rp in zip(csv.DictReader(fc), csv.DictReader(fp)):
            pid = rc["participant"].strip().zfill(2)
            tidx = int(float(rc["columns"]))
            vals = [float(rp[k]) for k in cols_idx if rp[k] not in ("", "NA", "na", "nan", "NaN")]
            if vals:
                pupil_by_sub_idx[pid][tidx] = sum(vals) / len(vals)

    r_unexp_pupil: list[float] = []
    r_rpe_pupil: list[float] = []
    r_exp_pupil: list[float] = []
    rmse_adv_pupil_vs_rpe: list[float] = []

    lr_r_lcne: list[float] = []
    lr_r_rpe: list[float] = []
    lr_r_exp: list[float] = []
    cp_jump_adv_vs_rpe: list[float] = []
    cp_jump_adv_vs_exp: list[float] = []

    used_subs: list[str] = []
    for pid in sorted(pupil_by_sub_idx):
        if pid in excluded or pid not in by_sub_trials:
            continue
        trials = by_sub_trials[pid]
        outcomes = [t["outcome"] for t in trials]
        sessions = [t["session"] for t in trials]
        signals = _causal_lcne_filter(outcomes, sessions)
        pmap = pupil_by_sub_idx[pid]

        # Strict split: session <= 11 train, session >= 12 held-out
        tr_x_unexp, tr_x_rpe, tr_x_exp, tr_y_pup = [], [], [], []
        te_x_unexp, te_x_rpe, te_x_exp, te_y_pup = [], [], [], []

        tr_lr_x_unexp, tr_lr_x_rpe, tr_lr_x_exp, tr_y_lr = [], [], [], []
        te_lr_x_unexp, te_lr_x_rpe, te_lr_x_exp, te_y_lr, te_dist = [], [], [], [], []

        for idx, (tr, sig) in enumerate(zip(trials, signals)):
            is_test = tr["session"] >= 12
            if idx in pmap:
                pv = pmap[idx]
                if is_test:
                    te_x_unexp.append(sig["u_unexp"])
                    te_x_rpe.append(sig["abs_rpe"])
                    te_x_exp.append(sig["exp_var_ema"])
                    te_y_pup.append(pv)
                else:
                    tr_x_unexp.append(sig["u_unexp"])
                    tr_x_rpe.append(sig["abs_rpe"])
                    tr_x_exp.append(sig["exp_var_ema"])
                    tr_y_pup.append(pv)
            if tr["lr"] is not None:
                if is_test:
                    te_lr_x_unexp.append(sig["u_unexp"])
                    te_lr_x_rpe.append(sig["abs_rpe"])
                    te_lr_x_exp.append(sig["exp_var_ema"])
                    te_y_lr.append(tr["lr"])
                    te_dist.append(tr["dist_cp"])
                else:
                    tr_lr_x_unexp.append(sig["u_unexp"])
                    tr_lr_x_rpe.append(sig["abs_rpe"])
                    tr_lr_x_exp.append(sig["exp_var_ema"])
                    tr_y_lr.append(tr["lr"])

        if len(te_y_pup) < 50 or len(tr_y_pup) < 50:
            continue
        used_subs.append(pid)

        # Held-out pupil correlations
        r_unexp_pupil.append(pearson_r(te_x_unexp, te_y_pup))
        r_rpe_pupil.append(pearson_r(te_x_rpe, te_y_pup))
        r_exp_pupil.append(pearson_r(te_x_exp, te_y_pup))

        pred_u, _ = ols_fit_predict(tr_x_unexp, tr_y_pup, te_x_unexp)
        pred_r, _ = ols_fit_predict(tr_x_rpe, tr_y_pup, te_x_rpe)
        rmse_u = math.sqrt(sum((a - b) ** 2 for a, b in zip(te_y_pup, pred_u)) / len(te_y_pup))
        rmse_r = math.sqrt(sum((a - b) ** 2 for a, b in zip(te_y_pup, pred_r)) / len(te_y_pup))
        rmse_adv_pupil_vs_rpe.append(rmse_r - rmse_u)

        # Held-out behavioral LR correlations & RMSE
        lr_r_lcne.append(pearson_r(te_lr_x_unexp, te_y_lr))
        lr_r_rpe.append(pearson_r(te_lr_x_rpe, te_y_lr))
        lr_r_exp.append(pearson_r(te_lr_x_exp, te_y_lr))

        # Around change points (0 <= dist <= 3) vs baseline
        p_lr_u, _ = ols_fit_predict(tr_lr_x_unexp, tr_y_lr, te_lr_x_unexp)
        p_lr_r, _ = ols_fit_predict(tr_lr_x_rpe, tr_y_lr, te_lr_x_rpe)
        p_lr_e, _ = ols_fit_predict(tr_lr_x_exp, tr_y_lr, te_lr_x_exp)
        cp_idx = [i for i, d in enumerate(te_dist) if d is not None and 0 <= d <= 3]
        if cp_idx:
            ru = math.sqrt(sum((te_y_lr[i] - p_lr_u[i]) ** 2 for i in cp_idx) / len(cp_idx))
            rr = math.sqrt(sum((te_y_lr[i] - p_lr_r[i]) ** 2 for i in cp_idx) / len(cp_idx))
            re = math.sqrt(sum((te_y_lr[i] - p_lr_e[i]) ** 2 for i in cp_idx) / len(cp_idx))
            cp_jump_adv_vs_rpe.append(rr - ru)
            cp_jump_adv_vs_exp.append(re - ru)

    p_pup_pos = paired_perm_p_gt(r_unexp_pupil)
    p_pup_vs_rpe = paired_perm_p_gt(rmse_adv_pupil_vs_rpe)
    p_lr_vs_rpe = paired_perm_p_gt(cp_jump_adv_vs_rpe)
    p_lr_vs_exp = paired_perm_p_gt(cp_jump_adv_vs_exp)

    h1_pass = p_pup_pos < 0.05 and p_pup_vs_rpe < 0.05 and (sum(r_unexp_pupil) > 0) and (sum(rmse_adv_pupil_vs_rpe) > 0)
    h2_pass = p_lr_vs_rpe < 0.05 and p_lr_vs_exp < 0.05 and (sum(cp_jump_adv_vs_rpe) > 0) and (sum(cp_jump_adv_vs_exp) > 0)

    return {
        "n_participants_included": len(used_subs),
        "excluded_participants": sorted(excluded),
        "mean_heldout_r_pupil": {
            "M_LCNE_DualUncertainty": round(sum(r_unexp_pupil) / len(r_unexp_pupil), 6),
            "R1_FixedAlphaRW_absRPE": round(sum(r_rpe_pupil) / len(r_rpe_pupil), 6),
            "R2_ExpectedUncertOnly": round(sum(r_exp_pupil) / len(r_exp_pupil), 6),
        },
        "p_pupil_u_unexp_gt_0": round(p_pup_pos, 6),
        "mean_pupil_rmse_advantage_vs_R1": round(sum(rmse_adv_pupil_vs_rpe) / len(rmse_adv_pupil_vs_rpe), 6),
        "p_pupil_beats_R1": round(p_pup_vs_rpe, 6),
        "mean_heldout_r_behavioral_lr": {
            "M_LCNE_DualUncertainty": round(sum(lr_r_lcne) / len(lr_r_lcne), 6),
            "R1_FixedAlphaRW_absRPE": round(sum(lr_r_rpe) / len(lr_r_rpe), 6),
            "R2_ExpectedUncertOnly": round(sum(lr_r_exp) / len(lr_r_exp), 6),
        },
        "mean_cp_lr_rmse_advantage_vs_R1": round(sum(cp_jump_adv_vs_rpe) / len(cp_jump_adv_vs_rpe), 6),
        "p_cp_lr_beats_R1": round(p_lr_vs_rpe, 6),
        "mean_cp_lr_rmse_advantage_vs_R2": round(sum(cp_jump_adv_vs_exp) / len(cp_jump_adv_vs_exp), 6),
        "p_cp_lr_beats_R2": round(p_lr_vs_exp, 6),
        "verdicts": {
            "E3b_H1_pupil_tracks_unexpected_uncertainty": "PASS" if h1_pass else "DEFEATED",
            "E3b_H2_cp_reset_predicts_behavioral_lr": "PASS" if h2_pass else "DEFEATED",
        },
    }


def write_freeze() -> dict[str, Any]:
    hashes = {}
    for rel in FROZEN_CODE_FILES + DATA_FILES:
        p = HERE / rel
        if not p.exists():
            raise FileNotFoundError(f"Missing required freeze file: {p}")
        hashes[rel] = sha256_file(p)
    spec = {
        "schema": "emp1-e3-freeze-v1",
        "experiment": "EMP1-E3 (NS-09 SCR + NS-08 Adalearn Pupil)",
        "file_sha256": hashes,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> None:
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected in spec["file_sha256"].items():
        actual = sha256_file(HERE / rel)
        if actual != expected:
            raise RuntimeError(f"FREEZE SHA mismatch on {rel}: {actual} != {expected}")


def run_daoli_audit(e3a: dict[str, Any], e3b: dict[str, Any]) -> dict[str, Any]:
    import subprocess

    streams = [
        {
            "premise_id": "P_E3A_REINSTATEMENT_REVIVAL",
            "statement": "Human SCR exhibits positive CS+ - CS- revival at REIN vs late EX",
            "method": "betting_kt",
            "p0": "1/2",
            "observations": [1 if e3a["verdicts"]["E3a_H1_reinstatement_revival_present"] == "PASS" else 0],
            "lean_ref": "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_extinction_revival",
            "notes": f"Zenodo 5648055 N={e3a['n_subjects']} subjects.",
        },
        {
            "premise_id": "P_E3A_DUAL_TRACE_DOMINANCE",
            "statement": "M_DualTrace beats single-scalar R1_SingleRW and R2_SingleHysteresis on blind REIN+REEX",
            "method": "betting_kt",
            "p0": "1/2",
            "observations": [
                1 if e3a["verdicts"]["E3a_H2_dual_trace_beats_single_rw"] == "PASS" else 0,
                1 if e3a["verdicts"]["E3a_H3_dual_trace_beats_hysteresis_rival"] == "PASS" else 0,
            ],
            "lean_ref": "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_extinction_revival",
            "notes": "Single-shot heldout after ACQ+EX fit.",
        },
        {
            "premise_id": "P_E3B_PUPIL_UNEXPECTED_UNCERTAINTY",
            "statement": "Causal LC-NE unexpected uncertainty tracks human evoked pupil and behavioral LR jumps",
            "method": "betting_kt",
            "p0": "1/2",
            "observations": [
                1 if e3b["verdicts"]["E3b_H1_pupil_tracks_unexpected_uncertainty"] == "PASS" else 0,
                1 if e3b["verdicts"]["E3b_H2_cp_reset_predicts_behavioral_lr"] == "PASS" else 0,
            ],
            "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            "notes": f"Adalearn_Pupil N={e3b['n_participants_included']} subjects, heldout session>=12.",
        },
    ]
    spec = {
        "dataset": "emp1_e3_neuro_public_blind_v1",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_FREEZE_INTEGRITY",
                "statement": "E3a and E3b held-out evaluations ran once after SHA-256 pre-registration lock",
                "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md, eval_e3.py, and raw public CSVs",
                "mechanism": "Pre-run SHA-256 verification gate in eval_e3.py",
                "scope_condition": "Public human SCR & pupillometry cohorts only (Rule 2)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_E3_UNMEASURED_NEURAL_LATENT",
                "statement": "Surface SCR/pupil time-series cannot directly observe subcortical amygdala/LC firing",
                "evidence_basis": "Non-invasive peripheral autonomic readouts (SCR and pupil diameter) alias latent neural states",
                "blind_channel": "peripheral_autonomic_sc_and_pupil_readout",
                "hidden_state_or_witness": "amygdala_vmPFC_and_LC_NE_circuit_state",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "invasive_electrophysiology_or_targeted_perturbation",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            }
        ],
    }
    spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", "--json", str(spec_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    ledger = json.loads(proc.stdout)
    if ledger.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError("daoli audit-trajectory failed to enforce NEVER_CERTIFIED_BY_FINITE_LOGS")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
    return ledger


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("freeze", "heldout", "verify"))
    args = ap.parse_args()
    if args.mode == "freeze":
        spec = write_freeze()
        print("FROZEN", len(spec["file_sha256"]), "files")
        return 0
    if args.mode == "verify":
        verify_freeze()
        print("FREEZE_OK")
        return 0
    verify_freeze()
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    e3a = run_e3a(DATA_DIR / "e3a_scr" / "data_SCR_long_iu_hamburg_reading.csv")
    e3b = run_e3b(DATA_DIR / "e3b_pupil")
    audit = run_daoli_audit(e3a, e3b)
    out = {
        "schema": "emp1-e3-results-v1",
        "e3a": e3a,
        "e3b": e3b,
        "daoli_audit": audit,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
    }
    (RESULTS_DIR / "e3_results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
