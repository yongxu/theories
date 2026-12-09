"""Pre-registered diagnostic + unopened blind evaluator for EMP1-E3 v2 ($0 CPU, pure stdlib)."""
from __future__ import annotations

import argparse
from collections import defaultdict
import csv
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import urllib.request
import zipfile
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
WAVE1_DATA = REPO_ROOT / "experiments" / "emp1-e3-neuro-public-blind" / "data"
WAVE1_FREEZE = REPO_ROOT / "experiments" / "emp1-e3-neuro-public-blind" / "FREEZE-SPEC.json"
BLIND_5648055_DIR = HERE / "data" / "blind_5648055"
RAW_LARGE_DIR = HERE / "data" / "raw_large"
RESULTS_DIR = HERE / "results"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"

FROZEN_FILES = ("PROTOCOL.md", "eval_e3_v2.py")
PERM_SEED = 20261209
N_PERM = 10000

ZENODO_5648055_URL = "https://zenodo.org/api/records/5648055/files/{name}/content"
ADALEARN_RAW_BASE = (
    "https://media.githubusercontent.com/media/TheComputationalBrain/Adalearn/main/"
    "Project/adalearn_pupil/group_csv_files/sample_level_analysis-ses_01-task_Adalearn_Pupil-{name}"
)
ZENODO_5014942_URL = "https://zenodo.org/api/records/5014942/files/Data.zip/content"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                return h.hexdigest()
            h.update(b)


def _download_if_missing(url: str, dest: Path) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file() and dest.stat().st_size > 0:
        return dest
    req = urllib.request.Request(url, headers={"User-Agent": "theories-research/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        data = resp.read()
    tmp = dest.with_name(f".{dest.name}.tmp")
    tmp.write_bytes(data)
    tmp.replace(dest)
    return dest


def paired_perm_p_gt(diffs: list[float], seed: int = PERM_SEED, n_perm: int = N_PERM) -> float:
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


def two_sample_perm_p_gt(group_hi: list[float], group_lo: list[float], seed: int = PERM_SEED, n_perm: int = N_PERM) -> float:
    if not group_hi or not group_lo:
        return 1.0
    pooled = list(group_hi) + list(group_lo)
    n_hi = len(group_hi)
    obs = (sum(group_hi) / n_hi) - (sum(group_lo) / len(group_lo))
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pooled)
        m_hi = sum(pooled[:n_hi]) / n_hi
        m_lo = sum(pooled[n_hi:]) / (len(pooled) - n_hi)
        if (m_hi - m_lo) >= obs - 1e-15:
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


# ---------------------------------------------------------------------------
# PART A: EXPLORATORY DIAGNOSTIC (NON-BLIND — Explains Wave 1 E3a/E3b Defeats)
# ---------------------------------------------------------------------------
def run_e3a_diagnostic() -> dict[str, Any]:
    scr_path = WAVE1_DATA / "e3a_scr" / "data_SCR_long_iu_hamburg_reading.csv"
    by_phase_stim: dict[str, dict[int, list[float]]] = defaultdict(lambda: defaultdict(list))
    by_group_revival: dict[str, list[float]] = defaultdict(list)
    by_sub_rows: dict[str, dict[tuple[str, int], dict[int, float]]] = defaultdict(lambda: defaultdict(dict))
    sub_group: dict[str, str] = {}

    with scr_path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            sid = row["id"].strip()
            ph = row["phase"].strip()
            tr = int(row["trial"])
            stim = int(row["stimulus"])
            grp = row["exp_grou"].strip()
            raw = row["scr"].strip()
            if raw in ("", "NA", "na", "NaN", "nan"):
                continue
            val = float(raw)
            by_phase_stim[ph][stim].append(val)
            by_sub_rows[sid][(ph, tr)][stim] = val
            sub_group[sid] = grp

    cs_plus_revivals: list[float] = []
    cs_minus_revivals: list[float] = []
    for sid, pmap in by_sub_rows.items():
        ex_p = [pmap[("EX", t)][1] for t in (8, 9) if ("EX", t) in pmap and 1 in pmap[("EX", t)]]
        rein_p = [pmap[("REIN", t)][1] for t in (1, 2) if ("REIN", t) in pmap and 1 in pmap[("REIN", t)]]
        ex_m = [pmap[("EX", t)][2] for t in (8, 9) if ("EX", t) in pmap and 2 in pmap[("EX", t)]]
        rein_m = [pmap[("REIN", t)][2] for t in (1, 2) if ("REIN", t) in pmap and 2 in pmap[("REIN", t)]]
        if ex_p and rein_p:
            cs_plus_revivals.append((sum(rein_p) / len(rein_p)) - (sum(ex_p) / len(ex_p)))
        if ex_m and rein_m:
            cs_minus_revivals.append((sum(rein_m) / len(rein_m)) - (sum(ex_m) / len(ex_m)))
        if ex_p and rein_p and ex_m and rein_m:
            diff_rev = ((sum(rein_p) / len(rein_p)) - (sum(rein_m) / len(rein_m))) - (
                (sum(ex_p) / len(ex_p)) - (sum(ex_m) / len(ex_m))
            )
            by_group_revival[sub_group[sid]].append(diff_rev)

    phase_means = {
        ph: {
            "CS_plus_mean": round(sum(st[1]) / max(1, len(st[1])), 6),
            "CS_minus_mean": round(sum(st[2]) / max(1, len(st[2])), 6),
            "diff_mean": round((sum(st[1]) / max(1, len(st[1]))) - (sum(st[2]) / max(1, len(st[2]))), 6),
        }
        for ph, st in sorted(by_phase_stim.items())
    }
    return {
        "epistemic_status": "EXPLORATORY_DIAGNOSTIC_NON_BLIND",
        "phase_stimulus_means": phase_means,
        "cs_plus_only_reinstatement_shift": round(sum(cs_plus_revivals) / max(1, len(cs_plus_revivals)), 6),
        "cs_minus_only_reinstatement_shift": round(sum(cs_minus_revivals) / max(1, len(cs_minus_revivals)), 6),
        "diff_revival_by_mood_group": {
            grp: {
                "n": len(vals),
                "mean_diff_revival": round(sum(vals) / max(1, len(vals)), 6),
            }
            for grp, vals in sorted(by_group_revival.items())
        },
    }


def _causal_lcne_u_unexp(outcomes: list[int], sessions: list[int], hazard: float = 0.03) -> list[dict[str, float]]:
    max_r = 60
    r_probs = [1.0] + [0.0] * max_r
    alphas = [1.0] * (max_r + 1)
    betas = [1.0] * (max_r + 1)
    prev_sess = None
    out: list[dict[str, float]] = []
    rw_p = 0.5
    for y, sess in zip(outcomes, sessions):
        if sess != prev_sess:
            r_probs = [1.0] + [0.0] * max_r
            alphas = [1.0] * (max_r + 1)
            betas = [1.0] * (max_r + 1)
            rw_p = 0.5
            prev_sess = sess
        liks = [(a / (a + b)) if y == 1 else (b / (a + b)) for a, b in zip(alphas, betas)]
        new_r = [0.0] * (max_r + 1)
        new_r[0] = hazard * sum(rp * lk for rp, lk in zip(r_probs, liks))
        for r in range(max_r):
            new_r[min(max_r, r + 1)] += (1.0 - hazard) * r_probs[r] * liks[r]
        z = sum(new_r)
        new_r = [v / z for v in new_r] if z > 1e-15 else ([1.0] + [0.0] * max_r)
        u_unexp = sum(new_r[:3])
        alphas = [1.0 + y] + [alphas[min(r, max_r)] + y for r in range(max_r)]
        betas = [1.0 + (1 - y)] + [betas[min(r, max_r)] + (1 - y) for r in range(max_r)]
        r_probs = new_r
        abs_rpe = abs(y - rw_p)
        rw_p = rw_p + 0.15 * (y - rw_p)
        out.append({"u_unexp": u_unexp, "abs_rpe": abs_rpe})
    return out


def run_e3b_diagnostic() -> dict[str, Any]:
    ada_dir = RAW_LARGE_DIR / "adalearn"
    wave1_spec = json.loads(WAVE1_FREEZE.read_text(encoding="utf-8"))["file_sha256"]
    dl_files = ("behavioural_df.csv", "computational_var_df.csv", "outcome_epoched_pupil_df.csv")
    sha_verified = {}
    for fn in dl_files:
        p = _download_if_missing(ADALEARN_RAW_BASE.format(name=fn), ada_dir / fn)
        actual = sha256_file(p)
        expected = wave1_spec[f"data/e3b_pupil/{fn}"]
        if actual != expected:
            raise RuntimeError(f"Adalearn SHA mismatch on {fn}: {actual} != {expected}")
        sha_verified[fn] = actual

    with (WAVE1_DATA / "e3b_pupil" / "exclude_participants_behav_cor_df.csv").open(newline="", encoding="utf-8") as f:
        ex_beh = {row["participant"].strip().zfill(2) for row in csv.DictReader(f)}
    with (WAVE1_DATA / "e3b_pupil" / "exclude_participants_pupil_analysis_df.csv").open(newline="", encoding="utf-8") as f:
        ex_pup = {row["exclude_participant"].strip().zfill(2) for row in csv.DictReader(f)}
    excluded = ex_beh | ex_pup

    by_sub_trials: dict[str, list[dict[str, Any]]] = defaultdict(list)
    with (ada_dir / "computational_var_df.csv").open(newline="", encoding="utf-8") as f1:
        for r1 in csv.DictReader(f1):
            pid = r1["participant"].strip().zfill(2)
            by_sub_trials[pid].append({
                "outcome": int(float(r1["outcome"])),
                "session": int(float(r1["task_session"])),
            })

    windows = {
        "w0_pre_neg250_0ms": [str(i) for i in range(0, 16)],
        "w1_early_0_300ms": [str(i) for i in range(16, 33)],
        "w2_mid_300_670ms": [str(i) for i in range(33, 56)],
        "w3_midlate_680_1030ms": [str(i) for i in range(56, 78)],
        "w4_late_1050_1400ms": [str(i) for i in range(78, 100)],
    }

    pupil_wins: dict[str, dict[str, dict[int, float]]] = {w: defaultdict(dict) for w in windows}
    with (WAVE1_DATA / "e3b_pupil" / "outcome_epochs_columns_df.csv").open(newline="", encoding="utf-8") as fc, (
        ada_dir / "outcome_epoched_pupil_df.csv"
    ).open(newline="", encoding="utf-8") as fp:
        for rc, rp in zip(csv.DictReader(fc), csv.DictReader(fp)):
            pid = rc["participant"].strip().zfill(2)
            tidx = int(float(rc["columns"]))
            for wname, cols in windows.items():
                vals = [float(rp[c]) for c in cols if rp[c] not in ("", "NA", "na", "nan", "NaN")]
                if vals:
                    pupil_wins[wname][pid][tidx] = sum(vals) / len(vals)

    win_corrs: dict[str, list[float]] = {w: [] for w in windows}
    win_corrs_rpe: dict[str, list[float]] = {w: [] for w in windows}
    diff_late_pre: list[float] = []
    n_subs = 0

    for pid in sorted(by_sub_trials):
        if pid in excluded or pid not in pupil_wins["w0_pre_neg250_0ms"]:
            continue
        trials = by_sub_trials[pid]
        sigs = _causal_lcne_u_unexp([t["outcome"] for t in trials], [t["session"] for t in trials])
        te_idx = [i for i, t in enumerate(trials) if t["session"] >= 12]
        if len([i for i in te_idx if i in pupil_wins["w0_pre_neg250_0ms"][pid]]) < 50:
            continue
        n_subs += 1
        for wname in windows:
            xs_u, xs_r, ys = [], [], []
            for i in te_idx:
                if i in pupil_wins[wname][pid]:
                    xs_u.append(sigs[i]["u_unexp"])
                    xs_r.append(sigs[i]["abs_rpe"])
                    ys.append(pupil_wins[wname][pid][i])
            win_corrs[wname].append(pearson_r(xs_u, ys))
            win_corrs_rpe[wname].append(pearson_r(xs_r, ys))
        xs_d, ys_d = [], []
        for i in te_idx:
            if i in pupil_wins["w4_late_1050_1400ms"][pid] and i in pupil_wins["w0_pre_neg250_0ms"][pid]:
                xs_d.append(sigs[i]["u_unexp"])
                ys_d.append(pupil_wins["w4_late_1050_1400ms"][pid][i] - pupil_wins["w0_pre_neg250_0ms"][pid][i])
        diff_late_pre.append(pearson_r(xs_d, ys_d))

    return {
        "epistemic_status": "EXPLORATORY_DIAGNOSTIC_NON_BLIND",
        "adalearn_sha256_verified": sha_verified,
        "n_participants": n_subs,
        "heldout_r_by_window_u_unexp": {w: round(sum(v) / max(1, len(v)), 6) for w, v in win_corrs.items()},
        "heldout_r_by_window_abs_rpe": {w: round(sum(v) / max(1, len(v)), 6) for w, v in win_corrs_rpe.items()},
        "heldout_r_late_minus_pre_u_unexp": round(sum(diff_late_pre) / max(1, len(diff_late_pre)), 6),
    }


# ---------------------------------------------------------------------------
# PART B: PRE-REGISTERED BLIND (Zenodo 5648055 FPS + RAT, Zenodo 5014942)
# ---------------------------------------------------------------------------
def _load_hamburg_modality(csv_path: Path) -> tuple[str, dict[str, dict[str, dict[int, float]]]]:
    """Auto-detect value column for never-opened Hamburg long CSV without peeking pre-freeze."""
    raw: dict[str, dict[tuple[str, int], dict[int, float]]] = defaultdict(lambda: defaultdict(dict))
    with csv_path.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        fields = list(reader.fieldnames or ())
        trial_col = "trial" if "trial" in fields else ("time" if "time" in fields else "trial")
        known_meta = {"id", "exp_grou", "STAI_T_demean", "IU_demean", "stimulus", trial_col, "phase"}
        cand_cols = [c for c in fields if c not in known_meta]
        if len(cand_cols) != 1:
            for pref in ("fps", "FPS", "rat", "RAT", "rating", "scr", "value", "resp"):
                if pref in fields:
                    val_col = pref
                    break
            else:
                val_col = cand_cols[-1]
        else:
            val_col = cand_cols[0]

        for row in reader:
            sid = row["id"].strip()
            ph = row["phase"].strip()
            tr = int(float(row[trial_col]))
            stim = int(row["stimulus"])
            raw_v = row[val_col].strip()
            if raw_v in ("", "NA", "na", "NaN", "nan"):
                continue
            raw[sid][(ph, tr)][stim] = float(raw_v)

    out: dict[str, dict[str, dict[int, float]]] = {}
    for sid, pmap in sorted(raw.items(), key=lambda kv: int(kv[0]) if kv[0].isdigit() else kv[0]):
        s_phases: dict[str, dict[int, float]] = defaultdict(dict)
        for (ph, tr), stims in pmap.items():
            if 1 in stims and 2 in stims:
                s_phases[ph][tr] = stims[1] - stims[2]
        out[sid] = dict(s_phases)
    return val_col, out


def _fit_dual_and_rw(acq: list[float], ex: list[float]) -> dict[str, Any]:
    best_dt = (1e18, 0.25, 0.03, 0.30, 0.0, 0.0)
    for alpha_e in (0.15, 0.30, 0.45):
        for lam_e in (0.02, 0.06, 0.12):
            for eta_i in (0.15, 0.30, 0.50):
                e = 0.0
                inh = 0.0
                sse = 0.0
                for y in acq:
                    sse += (y - e) ** 2
                    e = e + alpha_e * (max(0.0, y) - e)
                for y in ex:
                    sse += (y - (e - inh)) ** 2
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

    return {
        "dt": {"e_end": best_dt[4], "i_end": best_dt[5], "lam_e": best_dt[2]},
        "rw": {"v_end": best_rw[3], "alpha_ex": best_rw[2]},
    }


def _eval_hamburg_blind_modality(csv_path: Path, prefix: str) -> dict[str, Any]:
    val_col, subs = _load_hamburg_modality(csv_path)
    revivals: list[float] = []
    diff_rw: list[float] = []
    rmse_dt_l: list[float] = []
    rmse_rw_l: list[float] = []
    n_used = 0

    for sid in sorted(subs):
        ph = subs[sid]
        if not all(k in ph for k in ("ACQ", "EX", "REIN", "REEX")):
            continue
        acq = [ph["ACQ"][t] for t in sorted(ph["ACQ"])]
        ex = [ph["EX"][t] for t in sorted(ph["EX"])]
        rein = [ph["REIN"][t] for t in sorted(ph["REIN"])]
        reex = [ph["REEX"][t] for t in sorted(ph["REEX"])]
        if len(acq) < 4 or len(ex) < 4 or len(rein) < 2 or len(reex) < 2:
            continue
        n_used += 1
        fitted = _fit_dual_and_rw(acq, ex)
        ex_last2 = sum(ex[-2:]) / 2.0
        rein_first2 = sum(rein[:2]) / 2.0
        revivals.append(rein_first2 - ex_last2)

        y_test = rein + reex
        e = fitted["dt"]["e_end"]
        inh = fitted["dt"]["i_end"]
        lam_e = fitted["dt"]["lam_e"]
        preds_dt = []
        for t in range(len(rein)):
            gate = 0.30 + 0.70 * (t / max(1, len(rein))) * 0.35
            preds_dt.append(max(-0.5, e - gate * inh))
            e = (1.0 - lam_e) * e
        for _ in range(len(reex)):
            preds_dt.append(max(-0.5, e - 0.85 * inh))
            e = (1.0 - lam_e) * e

        v = fitted["rw"]["v_end"]
        ax = fitted["rw"]["alpha_ex"]
        preds_rw = []
        for _ in range(len(y_test)):
            preds_rw.append(v)
            v = (1.0 - ax) * v

        rdt = math.sqrt(sum((a - b) ** 2 for a, b in zip(y_test, preds_dt)) / len(y_test))
        rrw = math.sqrt(sum((a - b) ** 2 for a, b in zip(y_test, preds_rw)) / len(y_test))
        rmse_dt_l.append(rdt)
        rmse_rw_l.append(rrw)
        diff_rw.append(rrw - rdt)

    p_rev = paired_perm_p_gt(revivals)
    p_vs_rw = paired_perm_p_gt(diff_rw)
    h1_pass = (p_rev < 0.05) and (sum(revivals) > 0)
    h2_pass = (p_vs_rw < 0.05) and (sum(diff_rw) > 0)
    return {
        "epistemic_status": "PRE_REGISTERED_BLIND",
        "detected_value_column": val_col,
        "dataset_sha256": sha256_file(csv_path),
        "n_subjects_evaluated": n_used,
        "mean_reinstatement_revival": round(sum(revivals) / max(1, len(revivals)), 6),
        "p_revival_gt_0": round(p_rev, 6),
        "mean_rmse": {
            "M_DualTrace": round(sum(rmse_dt_l) / max(1, len(rmse_dt_l)), 6),
            "R1_SingleRW": round(sum(rmse_rw_l) / max(1, len(rmse_rw_l)), 6),
        },
        "mean_rmse_advantage_vs_R1": round(sum(diff_rw) / max(1, len(diff_rw)), 6),
        "p_dt_beats_R1": round(p_vs_rw, 6),
        "verdicts": {
            f"{prefix}_H1_reinstatement_revival_present": "PASS" if h1_pass else "DEFEATED",
            f"{prefix}_H2_dual_trace_beats_single_rw": "PASS" if h2_pass else "DEFEATED",
        },
    }


def eval_zenodo_5014942_blind() -> dict[str, Any]:
    """Fail-closed blind check on Agren et al. (Zenodo 5014942) Data.zip."""
    zpath = _download_if_missing(ZENODO_5014942_URL, RAW_LARGE_DIR / "zenodo_5014942" / "Data.zip")
    zsha = sha256_file(zpath)
    with zipfile.ZipFile(zpath, "r") as zf:
        names = [info.filename for info in zf.infolist() if not info.is_dir()]
        text_tables = [n for n in names if n.lower().endswith((".csv", ".tsv", ".txt"))]
        if not text_tables:
            return {
                "epistemic_status": "PRE_REGISTERED_BLIND",
                "dataset_sha256": zsha,
                "archive_members": names[:30],
                "n_members": len(names),
                "parseable_text_tables": [],
                "reason": "Archive contains no CSV/TSV/TXT tables parseable via pure Python stdlib without external binary readers.",
                "verdicts": {
                    "E3v2_RECON_H1_extinction_shows_more_return_than_reconsolidation": "VOID",
                },
            }
        # Inspect text tables purely at held-out time for clear group + return-of-fear contrast
        cand_info: list[dict[str, Any]] = []
        for tname in text_tables[:10]:
            raw_txt = zf.read(tname).decode("utf-8", errors="replace")
            lines = [ln for ln in raw_txt.splitlines() if ln.strip()]
            delim = "\t" if ("\t" in lines[0] and "," not in lines[0]) else ","
            rows = list(csv.DictReader(lines, delimiter=delim)) if lines else []
            cols = list(rows[0].keys()) if rows else []
            cand_info.append({"name": tname, "n_rows": len(rows), "cols": cols})
            # Auto-detect simple wide/long group table ONLY if unambiguous group + return column
            grp_col = next((c for c in cols if c.lower() in ("group", "condition", "cond", "arm")), None)
            ret_col = next(
                (
                    c
                    for c in cols
                    if any(k in c.lower() for k in ("reinst", "return", "renewal", "scr_diff", "reex", "followup"))
                ),
                None,
            )
            if grp_col and ret_col and len(rows) >= 12:
                ext_vals, rec_vals = [], []
                for r in rows:
                    g = str(r.get(grp_col, "")).strip().lower()
                    v_s = str(r.get(ret_col, "")).strip()
                    if v_s in ("", "NA", "nan", "NaN"):
                        continue
                    try:
                        fv = float(v_s)
                    except ValueError:
                        continue
                    if any(k in g for k in ("ext", "outside", "control", "6h", "delay")):
                        ext_vals.append(fv)
                    elif any(k in g for k in ("rec", "within", "10m", "remind")):
                        rec_vals.append(fv)
                if len(ext_vals) >= 5 and len(rec_vals) >= 5:
                    p_val = two_sample_perm_p_gt(ext_vals, rec_vals)
                    diff = (sum(ext_vals) / len(ext_vals)) - (sum(rec_vals) / len(rec_vals))
                    h_ok = (p_val < 0.05) and (diff > 0)
                    return {
                        "epistemic_status": "PRE_REGISTERED_BLIND",
                        "dataset_sha256": zsha,
                        "table_used": tname,
                        "group_col": grp_col,
                        "value_col": ret_col,
                        "n_extinction": len(ext_vals),
                        "n_reconsolidation": len(rec_vals),
                        "mean_extinction": round(sum(ext_vals) / len(ext_vals), 6),
                        "mean_reconsolidation": round(sum(rec_vals) / len(rec_vals), 6),
                        "diff": round(diff, 6),
                        "p_one_sided": round(p_val, 6),
                        "verdicts": {
                            "E3v2_RECON_H1_extinction_shows_more_return_than_reconsolidation": "PASS" if h_ok else "DEFEATED",
                        },
                    }

        return {
            "epistemic_status": "PRE_REGISTERED_BLIND",
            "dataset_sha256": zsha,
            "archive_members": names[:30],
            "text_tables_inspected": cand_info,
            "reason": "No unambiguous group x reinstatement tabular schema auto-matched under strict no-peeking pre-registration.",
            "verdicts": {
                "E3v2_RECON_H1_extinction_shows_more_return_than_reconsolidation": "VOID",
            },
        }


def write_freeze() -> dict[str, Any]:
    hashes = {rel: sha256_file(HERE / rel) for rel in FROZEN_FILES}
    spec = {
        "schema": "emp1-e3-v2-freeze-v1",
        "experiment": "EMP1-E3 v2 (Exploratory Diagnostic + Pre-Registered Blind FPS/RAT/Zenodo-5014942)",
        "file_sha256": hashes,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> dict[str, Any]:
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected in spec["file_sha256"].items():
        actual = sha256_file(HERE / rel)
        if actual != expected:
            raise RuntimeError(f"Freeze mismatch on {rel}: {actual} != {expected}")
    return spec


def run_daoli_audit(fps_res: dict[str, Any], rat_res: dict[str, Any], recon_res: dict[str, Any]) -> dict[str, Any]:
    all_v = {}
    all_v.update(fps_res["verdicts"])
    all_v.update(rat_res["verdicts"])
    all_v.update(recon_res["verdicts"])
    obs = [1 if v == "PASS" else 0 for v in all_v.values() if v in ("PASS", "DEFEATED")]
    if not obs:
        obs = [0]

    daoli_spec = {
        "dataset": "emp1_e3_v2_neuro_blind_followup",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_E3V2_BLIND_SEPARATION",
                "statement": "Protocol frozen before downloading FPS, RAT, and Zenodo 5014942; exploratory diagnostics kept separate",
                "evidence_basis": f"fps_n={fps_res['n_subjects_evaluated']}, rat_n={rat_res['n_subjects_evaluated']}",
                "mechanism": "SHA-256 freeze lock + strict pre-registered permutation tests",
                "scope_condition": "CC-BY-4.0 Hamburg FPS/RAT + CC0-1.0 Zenodo 5014942",
                "lean_ref": "DualTraceExtinction.extinction_lid_preserves_conditioned_trace",
            }
        ],
        "streams": [
            {
                "premise_id": "P_E3V2_BLIND_STREAM",
                "statement": "Second-round pre-registered blind contact across unopened FPS/RAT/reconsolidation cohorts",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": obs,
                "lean_ref": "DualTraceExtinction.dual_trace_beats_single_scalar",
                "notes": "Pre-registered blind stream only; exploratory diagnostics excluded.",
            }
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_E3V2_STANDARD_CS_RENEWAL_SCOPE",
                "statement": "Zenodo 5648055 uses 2-day within-context US reinstatement and raw pupil epochs are baseline-offset sensitive",
                "evidence_basis": "E3a/E3b exploratory decomposition",
                "blind_channel": "within_context_reinstatement_and_pupil_baseline_window",
                "hidden_state_or_witness": "multi_context_aba_renewal_and_subcortical_lc_ne_state",
                "indistinguishable_tv": 0,
                "required_external_probe": "preregistered_aba_spatial_context_renewal_scr_dataset",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            }
        ],
    }
    spec_path = RESULTS_DIR / "daoli_spec.json"
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    spec_path.write_text(json.dumps(daoli_spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", str(spec_path), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("freeze", "run"), required=True)
    args = parser.parse_args()

    if args.mode == "freeze":
        spec = write_freeze()
        print("FROZEN", spec["file_sha256"])
        return

    verify_freeze()
    e3a_diag = run_e3a_diagnostic()
    e3b_diag = run_e3b_diagnostic()

    fps_csv = _download_if_missing(
        ZENODO_5648055_URL.format(name="data_FPS_long_iu_hamburg_reading.csv"),
        BLIND_5648055_DIR / "data_FPS_long_iu_hamburg_reading.csv",
    )
    rat_csv = _download_if_missing(
        ZENODO_5648055_URL.format(name="data_RAT_long_iu_hamburg_reading.csv"),
        BLIND_5648055_DIR / "data_RAT_long_iu_hamburg_reading.csv",
    )
    fps_res = _eval_hamburg_blind_modality(fps_csv, "E3v2_FPS")
    rat_res = _eval_hamburg_blind_modality(rat_csv, "E3v2_RAT")
    recon_res = eval_zenodo_5014942_blind()

    ledger = run_daoli_audit(fps_res, rat_res, recon_res)
    report = {
        "schema": "emp1-e3-v2-report-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "part_a_exploratory_diagnostic": {
            "e3a_scr_decomposition": e3a_diag,
            "e3b_pupil_window_scan": e3b_diag,
        },
        "part_b_preregistered_blind": {
            "e3v2_fps_5648055": fps_res,
            "e3v2_rat_5648055": rat_res,
            "e3v2_recon_5014942": recon_res,
        },
        "daoli_audit": ledger,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "e3_v2_report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("E3_V2_DONE verdicts:", {
        **fps_res["verdicts"],
        **rat_res["verdicts"],
        **recon_res["verdicts"],
    })


if __name__ == "__main__":
    main()
