#!/usr/bin/env python3
"""Deterministic offline evaluator for Q5-BR-1 (empirical/human/q5-bearer-return-v1).

Replays verbatim SHA-256 locked official external data across:
- Leg A: World Bank SL.GDP.PCAP.EM.KD + ILOSTAT SDG_1041_NOC_RT_A (2004-2023, N=57 countries)
- Leg B: GitHub GraphQL API snapshots across 16 active OSS repositories (2021-2022 vs 2024-2026)
- Leg C: Operational Q5 Bearer-Veto Gate integration status (PENDING_HUMAN_RUNS)

Pure Python 3 standard library only; exact int/Fraction/Decimal arithmetic; zero float literals;
zero bare asserts; zero network calls during evaluation/--check.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import csv
from datetime import datetime, timezone
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
import hashlib
import io
import json
import math
from pathlib import Path
import sys
from typing import Any, Sequence
import zipfile

sys.dont_write_bytecode = True
getcontext().prec = 50

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
LEG_C_DIR = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v1"
DATA_DIR = HERE / "data"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
REPORT_PATH = HERE / "results" / "q5_bearer_return_report.json"

QUANT_4DP = Decimal("0.0001")
QUANT_6DP = Decimal("0.000001")

ALPHA = Fraction(1, 20)
MIN_DISCORDANT_FOR_POWER = 6
PREFIX_SPLIT_BAND = Fraction(3, 100)
RETURNING_DELTA_MIN = Fraction(1, 1)
DRAINING_DELTA_MAX = Fraction(-2, 1)
OOT_EROSION_TARGET = Fraction(-1, 1)

LEG_B_AGG_HEALTHY_RATIO = Fraction(9, 10)
LEG_B_TRIAGE_WORSEN_GT = Fraction(1, 50)
LEG_B_OPEN30_WORSEN_GT = Fraction(1, 50)
LEG_B_THROUGHPUT_BAND = Fraction(3, 20)
THIRTY_DAYS_SECONDS = 30 * 86400
DAYS_IN_2026_WINDOW = 350  # 2026-01-01..2026-12-16 inclusive

LEG_B_REPOS: tuple[str, ...] = (
    "python/cpython",
    "microsoft/vscode",
    "react/react",
    "rust-lang/rust",
    "golang/go",
    "kubernetes/kubernetes",
    "django/django",
    "scikit-learn/scikit-learn",
    "pytorch/pytorch",
    "vercel/next.js",
    "fastapi/fastapi",
    "pandas-dev/pandas",
    "numpy/numpy",
    "ansible/ansible",
    "home-assistant/core",
    "curl/curl",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_freeze_manifest(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    if not freeze_path.is_file():
        raise FileNotFoundError(f"Missing freeze manifest: {freeze_path}")
    manifest = json.loads(freeze_path.read_text(encoding="utf-8"))
    locked = manifest.get("locked_files_sha256", {})
    if not locked:
        raise ValueError("FREEZE-SPEC.json has empty locked_files_sha256")
    for rel_path, expected_hash in locked.items():
        target = freeze_path.parent / rel_path
        if not target.is_file():
            raise FileNotFoundError(f"Missing locked file: {target}")
        actual_hash = sha256_file(target)
        if actual_hash != expected_hash:
            raise ValueError(
                f"SHA-256 mismatch for {rel_path}: expected {expected_hash}, got {actual_hash}"
            )
    return manifest


def fmt_frac(val: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(val.numerator) / Decimal(val.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def exact_median(values: Sequence[Fraction]) -> Fraction:
    if not values:
        return Fraction(0, 1)
    ordered = sorted(values)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / Fraction(2, 1)


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << n))


def exact_wilcoxon_signed_rank(diffs: Sequence[Fraction]) -> dict[str, Any]:
    nonzero = [Fraction(d) for d in diffs if d != 0]
    n = len(nonzero)
    if n == 0:
        return {
            "n_nonzero": 0,
            "w_plus": Fraction(0, 1),
            "w_minus": Fraction(0, 1),
            "p": Fraction(1, 1),
            "direction": "none",
        }
    indexed = sorted(enumerate(nonzero), key=lambda kv: abs(kv[1]))
    doubled_ranks: list[int] = [0] * n
    i = 0
    while i < n:
        j = i
        abs_val = abs(indexed[i][1])
        while j + 1 < n and abs(indexed[j + 1][1]) == abs_val:
            j += 1
        d_rank = i + j + 2
        for k in range(i, j + 1):
            doubled_ranks[indexed[k][0]] = d_rank
        i = j + 1

    total_dr = sum(doubled_ranks)
    w_pos = sum(doubled_ranks[idx] for idx, d in enumerate(nonzero) if d > 0)
    w_neg = total_dr - w_pos
    obs_min = min(w_pos, w_neg)

    dp: dict[int, int] = {0: 1}
    for dr in doubled_ranks:
        nxt: dict[int, int] = defaultdict(int)
        for s, cnt in dp.items():
            nxt[s] += cnt
            nxt[s + dr] += cnt
        dp = nxt

    tail_count = sum(cnt for s, cnt in dp.items() if s <= obs_min)
    p = min(Fraction(1, 1), Fraction(2 * tail_count, 1 << n))
    if w_pos > w_neg:
        direction = "positive"
    elif w_neg > w_pos:
        direction = "negative"
    else:
        direction = "none"
    return {
        "n_nonzero": n,
        "w_plus": Fraction(w_pos, 2),
        "w_minus": Fraction(w_neg, 2),
        "p": p,
        "direction": direction,
    }


def _load_leg_a_panel(data_dir: Path) -> tuple[list[str], dict[str, str], dict[str, dict[int, Fraction]], dict[str, dict[int, Fraction]]]:
    wb_zip_path = data_dir / "wb_SL_GDP_PCAP_EM_KD_raw.zip"
    ilo_csv_path = data_dir / "ilo_SDG_1041_NOC_RT_A_raw.csv"

    with zipfile.ZipFile(wb_zip_path, "r") as zf:
        meta_name = sorted(n for n in zf.namelist() if n.startswith("Metadata_Country_"))[0]
        api_name = sorted(n for n in zf.namelist() if n.startswith("API_"))[0]
        meta_rows = list(csv.DictReader(io.StringIO(zf.read(meta_name).decode("utf-8-sig"))))
        wb_lines = zf.read(api_name).decode("utf-8-sig").splitlines()
        wb_rows = list(csv.DictReader(wb_lines[4:]))

    sovereign_names: dict[str, str] = {}
    for row in meta_rows:
        cc = row.get("Country Code", "").strip()
        region = row.get("Region", "").strip()
        if cc and region:
            sovereign_names[cc] = row.get("TableName", cc).strip() or cc

    wb_vals: dict[str, dict[int, Fraction]] = {}
    for row in wb_rows:
        cc = row.get("Country Code", "").strip()
        if cc not in sovereign_names:
            continue
        yr_map: dict[int, Fraction] = {}
        for yr in range(2004, 2024):
            raw_v = (row.get(str(yr)) or "").strip()
            if raw_v:
                yr_map[yr] = Fraction(raw_v)
        wb_vals[cc] = yr_map
        if not sovereign_names[cc]:
            sovereign_names[cc] = row.get("Country Name", cc).strip()

    ilo_vals: dict[str, dict[int, Fraction]] = defaultdict(dict)
    with ilo_csv_path.open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            cc = row.get("ref_area", "").strip()
            if cc not in sovereign_names:
                continue
            yr = int(row["time"])
            if 2004 <= yr <= 2023 and row.get("obs_status", "") == "":
                raw_v = (row.get("obs_value") or "").strip()
                if raw_v:
                    ilo_vals[cc][yr] = Fraction(raw_v)

    years = list(range(2004, 2024))
    eligible = sorted(
        cc
        for cc in sovereign_names
        if all(yr in wb_vals.get(cc, {}) for yr in years)
        and all(yr in ilo_vals.get(cc, {}) for yr in years)
    )
    return eligible, sovereign_names, wb_vals, ilo_vals


def _calibrate_youden_1d(
    rows: Sequence[tuple[Fraction, bool]],
) -> tuple[str, Fraction, Fraction]:
    """Select (direction in {'lt', 'gt'}, threshold, train_J) strictly on calibration rows."""
    positives = [x for x, y in rows if y]
    negatives = [x for x, y in rows if not y]
    unique_xs = sorted({x for x, _ in rows})
    candidates: list[Fraction] = [unique_xs[0] - Fraction(1, 100)]
    for idx in range(len(unique_xs) - 1):
        candidates.append((unique_xs[idx] + unique_xs[idx + 1]) / Fraction(2, 1))
    candidates.append(unique_xs[-1] + Fraction(1, 100))

    best_key: tuple[Fraction, Fraction, Fraction] | None = None
    best_dir = "lt"
    best_th = Fraction(0, 1)
    best_j = Fraction(0, 1)

    for direction in ("lt", "gt"):
        for th in candidates:
            if direction == "lt":
                tp = sum(1 for x in positives if x < th)
                fp = sum(1 for x in negatives if x < th)
            else:
                tp = sum(1 for x in positives if x > th)
                fp = sum(1 for x in negatives if x > th)
            tpr = Fraction(tp, len(positives)) if positives else Fraction(0, 1)
            fpr = Fraction(fp, len(negatives)) if negatives else Fraction(0, 1)
            j_stat = tpr - fpr
            # Deterministic tie-break: higher J, then lower FPR, then higher threshold
            key = (j_stat, -fpr, th)
            if best_key is None or key > best_key:
                best_key = key
                best_dir = direction
                best_th = th
                best_j = j_stat
    return best_dir, best_th, best_j


def _trigger(val: Fraction, direction: str, th: Fraction) -> bool:
    return (val < th) if direction == "lt" else (val > th)


def _score_binary_pair(
    rows: Sequence[tuple[bool, bool, bool]],
) -> dict[str, Any]:
    """Score (p0, p1, y_event) pairs with exact confusion matrices and McNemar tests."""
    tp0 = fp0 = fn0 = tn0 = 0
    tp1 = fp1 = fn1 = tn1 = 0
    b_ev = c_ev = 0
    b_nonev = c_nonev = 0
    b_acc = c_acc = 0

    for p0, p1, y in rows:
        if y and p0:
            tp0 += 1
        elif (not y) and p0:
            fp0 += 1
        elif y and (not p0):
            fn0 += 1
        else:
            tn0 += 1

        if y and p1:
            tp1 += 1
        elif (not y) and p1:
            fp1 += 1
        elif y and (not p1):
            fn1 += 1
        else:
            tn1 += 1

        if y:
            if p1 and (not p0):
                b_ev += 1
            elif p0 and (not p1):
                c_ev += 1
        else:
            if (not p1) and p0:
                b_nonev += 1
            elif (not p0) and p1:
                c_nonev += 1

        ok0 = p0 == y
        ok1 = p1 == y
        if ok1 and (not ok0):
            b_acc += 1
        elif ok0 and (not ok1):
            c_acc += 1

    n_pos = tp0 + fn0
    n_neg = fp0 + tn0
    fnr0 = Fraction(fn0, n_pos) if n_pos else Fraction(0, 1)
    fnr1 = Fraction(fn1, n_pos) if n_pos else Fraction(0, 1)
    fpr0 = Fraction(fp0, n_neg) if n_neg else Fraction(0, 1)
    fpr1 = Fraction(fp1, n_neg) if n_neg else Fraction(0, 1)
    p_ev = exact_mcnemar_two_sided(b_ev, c_ev)
    p_acc = exact_mcnemar_two_sided(b_acc, c_acc)
    p_nonev = exact_mcnemar_two_sided(b_nonev, c_nonev)

    return {
        "n_total": len(rows),
        "n_events": n_pos,
        "n_non_events": n_neg,
        "A0": {
            "tp": tp0, "fp": fp0, "fn": fn0, "tn": tn0,
            "fnr_exact": frac_str(fnr0), "fnr": fmt_frac(fnr0),
            "fpr_exact": frac_str(fpr0), "fpr": fmt_frac(fpr0),
        },
        "A1": {
            "tp": tp1, "fp": fp1, "fn": fn1, "tn": tn1,
            "fnr_exact": frac_str(fnr1), "fnr": fmt_frac(fnr1),
            "fpr_exact": frac_str(fpr1), "fpr": fmt_frac(fpr1),
        },
        "mcnemar_event_recall": {
            "b_a1_only": b_ev,
            "c_a0_only": c_ev,
            "discordant_pairs": b_ev + c_ev,
            "p_value_exact": frac_str(p_ev),
            "p_value": fmt_frac(p_ev, QUANT_6DP),
        },
        "mcnemar_non_event_specificity": {
            "b_a1_correct_only": b_nonev,
            "c_a0_correct_only": c_nonev,
            "p_value_exact": frac_str(p_nonev),
            "p_value": fmt_frac(p_nonev, QUANT_6DP),
        },
        "mcnemar_overall_accuracy": {
            "b_a1_correct_only": b_acc,
            "c_a0_correct_only": c_acc,
            "p_value_exact": frac_str(p_acc),
            "p_value": fmt_frac(p_acc, QUANT_6DP),
        },
    }


def evaluate_leg_a(data_dir: Path = DATA_DIR) -> dict[str, Any]:
    countries, names, wb_vals, ilo_vals = _load_leg_a_panel(data_dir)

    # Sub-test A(i): Direct test of aggregateMonitorBlindToBearerLoss over 2018-2023 (5 steps)
    cal_windows = ((2004, 2009), (2011, 2016))
    cal_ret_min_g: list[Fraction] = []
    for t0, t1 in cal_windows:
        for cc in countries:
            dl = ilo_vals[cc][t1] - ilo_vals[cc][t0]
            if dl >= RETURNING_DELTA_MIN:
                prefix = [
                    (wb_vals[cc][t] - wb_vals[cc][t0]) / wb_vals[cc][t0]
                    for t in range(t0 + 1, t1 + 1)
                ]
                cal_ret_min_g.append(min(prefix))

    # Tightest zero-FP threshold on min_t g(t) across all calibration returning regimes
    sound_alarm_theta = min(cal_ret_min_g) if cal_ret_min_g else Fraction(-1, 1)

    held_prefixes: dict[str, list[Fraction]] = {}
    held_dl: dict[str, Fraction] = {}
    returning_ccs: list[str] = []
    draining_ccs: list[str] = []
    for cc in countries:
        prefix = [
            (wb_vals[cc][t] - wb_vals[cc][2018]) / wb_vals[cc][2018]
            for t in range(2019, 2024)
        ]
        dl = ilo_vals[cc][2023] - ilo_vals[cc][2018]
        held_prefixes[cc] = prefix
        held_dl[cc] = dl
        if dl >= RETURNING_DELTA_MIN:
            returning_ccs.append(cc)
        elif dl <= DRAINING_DELTA_MAX:
            draining_ccs.append(cc)

    splitting_pairs: list[dict[str, Any]] = []
    for c_ret in returning_ccs:
        if held_prefixes[c_ret][-1] < 0:
            continue
        for c_drain in draining_ccs:
            if held_prefixes[c_drain][-1] < 0:
                continue
            max_diff = max(
                abs(held_prefixes[c_ret][k] - held_prefixes[c_drain][k]) for k in range(5)
            )
            if max_diff <= PREFIX_SPLIT_BAND:
                splitting_pairs.append(
                    {
                        "returning_country": c_ret,
                        "returning_name": names[c_ret],
                        "returning_delta_share_pp": fmt_frac(held_dl[c_ret]),
                        "returning_cum_prod_growth": fmt_frac(held_prefixes[c_ret][-1]),
                        "draining_country": c_drain,
                        "draining_name": names[c_drain],
                        "draining_delta_share_pp": fmt_frac(held_dl[c_drain]),
                        "draining_cum_prod_growth": fmt_frac(held_prefixes[c_drain][-1]),
                        "max_prefix_divergence": fmt_frac(max_diff),
                        "max_prefix_divergence_exact": frac_str(max_diff),
                    }
                )
    splitting_pairs.sort(key=lambda p: Fraction(p["max_prefix_divergence_exact"]))

    draining_missed_by_sound_alarm = [
        cc for cc in draining_ccs if not (min(held_prefixes[cc]) < sound_alarm_theta)
    ]
    returning_fp_by_sound_alarm = [
        cc for cc in returning_ccs if (min(held_prefixes[cc]) < sound_alarm_theta)
    ]
    sub_a1_pass = (len(splitting_pairs) >= 1) and (len(draining_missed_by_sound_alarm) >= 1)
    sub_a1_verdict = "PASS" if sub_a1_pass else "DEFEATED"

    # Sub-test A(ii): Out-of-Time Alarm A0 (aggregate-only) vs A1 (bearer-channel-aware)
    # Causal features at year t predicting event E_{c,t} at t -> t+1:
    # Calibration: t in 2005..2016 (t+1 <= 2017); Boundary: t == 2017; Held-out: t in 2018..2022
    cal_records: list[dict[str, Any]] = []
    bnd_records: list[dict[str, Any]] = []
    oot_records: list[dict[str, Any]] = []

    for cc in countries:
        for t in range(2005, 2023):
            g_prod_t = (wb_vals[cc][t] - wb_vals[cc][t - 1]) / wb_vals[cc][t - 1]
            dl_prev = ilo_vals[cc][t] - ilo_vals[cc][t - 1]
            drop_l_t = -dl_prev
            g_share_prev = dl_prev / ilo_vals[cc][t - 1]
            decoupling_t = g_prod_t - g_share_prev
            dl_next = ilo_vals[cc][t + 1] - ilo_vals[cc][t]
            y_event = dl_next <= OOT_EROSION_TARGET
            rec = {
                "country": cc,
                "t": t,
                "next_t": t + 1,
                "g_prod": g_prod_t,
                "drop_l": drop_l_t,
                "decoupling": decoupling_t,
                "y_event": y_event,
            }
            if t <= 2016:
                cal_records.append(rec)
            elif t == 2017:
                bnd_records.append(rec)
            else:
                oot_records.append(rec)

    a0_dir, a0_th, a0_train_j = _calibrate_youden_1d(
        [(r["g_prod"], r["y_event"]) for r in cal_records]
    )
    b1_dir, b1_th, b1_train_j = _calibrate_youden_1d(
        [(r["drop_l"], r["y_event"]) for r in cal_records]
    )
    dec_dir, dec_th, dec_train_j = _calibrate_youden_1d(
        [(r["decoupling"], r["y_event"]) for r in cal_records]
    )

    def _eval_split(recs: Sequence[dict[str, Any]], use_decoupling: bool = False) -> dict[str, Any]:
        pairs: list[tuple[bool, bool, bool]] = []
        for r in recs:
            p0 = _trigger(r["g_prod"], a0_dir, a0_th)
            if use_decoupling:
                pb = _trigger(r["decoupling"], dec_dir, dec_th)
            else:
                pb = _trigger(r["drop_l"], b1_dir, b1_th)
            p1 = p0 or pb
            pairs.append((p0, p1, r["y_event"]))
        return _score_binary_pair(pairs)

    cal_primary = _eval_split(cal_records, use_decoupling=False)
    oot_primary = _eval_split(oot_records, use_decoupling=False)
    oot_decoupling_sens = _eval_split(oot_records, use_decoupling=True)
    bnd_primary = _eval_split(bnd_records, use_decoupling=False)

    # Kill rule K1 on held-out oot_primary
    k1_triggers: list[str] = []
    disc_ev = int(oot_primary["mcnemar_event_recall"]["discordant_pairs"])
    fnr0 = Fraction(oot_primary["A0"]["fnr_exact"])
    fnr1 = Fraction(oot_primary["A1"]["fnr_exact"])
    fpr0 = Fraction(oot_primary["A0"]["fpr_exact"])
    fpr1 = Fraction(oot_primary["A1"]["fpr_exact"])
    p_ev = Fraction(oot_primary["mcnemar_event_recall"]["p_value_exact"])

    if disc_ev < MIN_DISCORDANT_FOR_POWER:
        k1_triggers.append("discordant_event_pairs_lt_6_underpowered")
    if fnr1 >= fnr0:
        k1_triggers.append("a1_false_clearance_not_strictly_lower")
    if fpr1 > fpr0:
        k1_triggers.append("a1_false_alarm_rate_strictly_higher")
    if p_ev >= ALPHA:
        k1_triggers.append("mcnemar_event_p_ge_0_05")

    sub_a2_verdict = "DEFEATED" if k1_triggers else "PASS"
    leg_a_verdict = "PASS" if (sub_a1_verdict == "PASS" and sub_a2_verdict == "PASS") else "DEFEATED"

    return {
        "verdict": leg_a_verdict,
        "sub_test_i_prefix_blindness": {
            "verdict": sub_a1_verdict,
            "horizon": "2018-2023",
            "n_countries": len(countries),
            "n_returning_countries": len(returning_ccs),
            "n_draining_countries": len(draining_ccs),
            "n_splitting_pairs_within_3pp": len(splitting_pairs),
            "calibration_sound_alarm_theta": fmt_frac(sound_alarm_theta),
            "calibration_sound_alarm_theta_exact": frac_str(sound_alarm_theta),
            "held_out_draining_missed_by_sound_alarm": len(draining_missed_by_sound_alarm),
            "held_out_draining_missed_countries": draining_missed_by_sound_alarm,
            "held_out_returning_fp_by_sound_alarm": len(returning_fp_by_sound_alarm),
            "top_splitting_pairs": splitting_pairs[:10],
        },
        "sub_test_ii_oot_alarm": {
            "verdict": sub_a2_verdict,
            "k1_triggers": k1_triggers,
            "calibration_params": {
                "calibration_transitions": len(cal_records),
                "a0_direction": a0_dir,
                "a0_threshold": fmt_frac(a0_th, QUANT_6DP),
                "a0_threshold_exact": frac_str(a0_th),
                "a0_train_youden_j": fmt_frac(a0_train_j),
                "bearer_drop_direction": b1_dir,
                "bearer_drop_threshold": fmt_frac(b1_th, QUANT_6DP),
                "bearer_drop_threshold_exact": frac_str(b1_th),
                "bearer_drop_train_youden_j": fmt_frac(b1_train_j),
                "decoupling_sens_direction": dec_dir,
                "decoupling_sens_threshold": fmt_frac(dec_th, QUANT_6DP),
                "decoupling_sens_train_youden_j": fmt_frac(dec_train_j),
            },
            "calibration_2005_2016": cal_primary,
            "boundary_2017_2018": bnd_primary,
            "held_out_2018_2023": oot_primary,
            "held_out_decoupling_sensitivity": oot_decoupling_sens,
        },
        "panel_coverage": {
            "n_countries": len(countries),
            "years": "2004-2023",
            "countries": countries,
        },
    }


def _parse_iso_utc(ts: str) -> datetime:
    if ts.endswith("Z"):
        ts = ts[:-1] + "+00:00"
    return datetime.fromisoformat(ts).astimezone(timezone.utc)


def _june_metrics(nodes: Sequence[dict[str, Any]]) -> dict[str, Any]:
    n = len(nodes)
    if n == 0:
        return {
            "n": 0,
            "open_30d_rate": Fraction(0, 1),
            "mean_interactions": Fraction(0, 1),
            "bot_share": Fraction(0, 1),
            "non_bot_n": 0,
            "non_bot_open_30d_rate": Fraction(0, 1),
            "non_bot_mean_interactions": Fraction(0, 1),
        }
    open_30d = 0
    interactions = 0
    bots = 0
    nb_open_30d = 0
    nb_interactions = 0
    nb_n = 0
    for pr in nodes:
        created = _parse_iso_utc(pr["createdAt"])
        closed_raw = pr.get("closedAt")
        if closed_raw is None:
            is_open_30d = True
        else:
            closed = _parse_iso_utc(closed_raw)
            delta_s = int((closed - created).total_seconds())
            is_open_30d = delta_s > THIRTY_DAYS_SECONDS
        inter = int(pr["comments"]["totalCount"]) + int(pr["reviews"]["totalCount"])
        author = pr.get("author")
        is_bot = author is None or author.get("__typename") == "Bot"

        if is_open_30d:
            open_30d += 1
        interactions += inter
        if is_bot:
            bots += 1
        else:
            nb_n += 1
            if is_open_30d:
                nb_open_30d += 1
            nb_interactions += inter

    return {
        "n": n,
        "open_30d_rate": Fraction(open_30d, n),
        "mean_interactions": Fraction(interactions, n),
        "bot_share": Fraction(bots, n),
        "non_bot_n": nb_n,
        "non_bot_open_30d_rate": Fraction(nb_open_30d, nb_n) if nb_n else Fraction(0, 1),
        "non_bot_mean_interactions": Fraction(nb_interactions, nb_n) if nb_n else Fraction(0, 1),
    }


def evaluate_leg_b(data_dir: Path = DATA_DIR) -> dict[str, Any]:
    gh_dir = data_dir / "github_raw"
    repo_rows: list[dict[str, Any]] = []

    d_triage: list[Fraction] = []
    d_open30: list[Fraction] = []
    d_inter: list[Fraction] = []
    d_2026_triage: list[Fraction] = []
    d_2026_open30: list[Fraction] = []
    d_2026_inter: list[Fraction] = []

    for slug_name in LEG_B_REPOS:
        owner, name = slug_name.split("/")
        fname = f"{owner}__{name}".replace(".", "_") + ".json"
        raw = json.loads((gh_dir / fname).read_text(encoding="utf-8"))["data"]

        c_pre = raw["created_2021"]["issueCount"] + raw["created_2022"]["issueCount"]
        m_pre = raw["merged_2021"]["issueCount"] + raw["merged_2022"]["issueCount"]
        u_pre = raw["unmerged_closed_2021"]["issueCount"] + raw["unmerged_closed_2022"]["issueCount"]
        cl_pre = m_pre + u_pre

        c_post = raw["created_2024"]["issueCount"] + raw["created_2025"]["issueCount"]
        m_post = raw["merged_2024"]["issueCount"] + raw["merged_2025"]["issueCount"]
        u_post = raw["unmerged_closed_2024"]["issueCount"] + raw["unmerged_closed_2025"]["issueCount"]
        cl_post = m_post + u_post

        c_2026 = raw["created_2026"]["issueCount"]
        m_2026 = raw["merged_2026"]["issueCount"]
        u_2026 = raw["unmerged_closed_2026"]["issueCount"]
        cl_2026 = m_2026 + u_2026

        triage_pre = Fraction(u_pre, cl_pre) if cl_pre else Fraction(0, 1)
        triage_post = Fraction(u_post, cl_post) if cl_post else Fraction(0, 1)
        triage_2026 = Fraction(u_2026, cl_2026) if cl_2026 else Fraction(0, 1)

        jm_pre = _june_metrics(raw["june_2021"]["nodes"] + raw["june_2022"]["nodes"])
        jm_post = _june_metrics(raw["june_2024"]["nodes"] + raw["june_2025"]["nodes"])
        jm_2026 = _june_metrics(raw["june_2026"]["nodes"])

        dt = triage_post - triage_pre
        do = jm_post["open_30d_rate"] - jm_pre["open_30d_rate"]
        di = jm_post["mean_interactions"] - jm_pre["mean_interactions"]

        d_triage.append(dt)
        d_open30.append(do)
        d_inter.append(di)

        d_2026_triage.append(triage_2026 - triage_pre)
        d_2026_open30.append(jm_2026["open_30d_rate"] - jm_pre["open_30d_rate"])
        d_2026_inter.append(jm_2026["mean_interactions"] - jm_pre["mean_interactions"])

        worsened_flags = {
            "unmerged_triage_worsened": dt > LEG_B_TRIAGE_WORSEN_GT,
            "open_30d_worsened": do > LEG_B_OPEN30_WORSEN_GT,
            "interactions_worsened": di > 0,
        }
        worsened_count = sum(1 for v in worsened_flags.values() if v)
        agg_ok = (Fraction(c_post, 1) >= LEG_B_AGG_HEALTHY_RATIO * Fraction(c_pre, 1)) and (
            Fraction(cl_post, 1) >= LEG_B_AGG_HEALTHY_RATIO * Fraction(cl_pre, 1)
        )
        overload = worsened_count >= 2
        created_growth = Fraction(c_post - c_pre, c_pre) if c_pre else Fraction(0, 1)
        closed_growth = Fraction(cl_post - cl_pre, cl_pre) if cl_pre else Fraction(0, 1)

        # Annualized 2026 creation rate vs 2021-2022 annual average
        c_pre_ann = Fraction(c_pre, 2)
        c_2026_ann = Fraction(c_2026 * 365, DAYS_IN_2026_WINDOW)
        created_growth_2026 = (c_2026_ann - c_pre_ann) / c_pre_ann if c_pre_ann else Fraction(0, 1)

        repo_rows.append(
            {
                "repo": slug_name,
                "stargazers": raw["repo"]["stargazerCount"],
                "open_prs_snapshot": raw["repo"]["openPRsNow"]["totalCount"],
                "pre_2021_2022": {
                    "created": c_pre,
                    "merged": m_pre,
                    "closed_unmerged": u_pre,
                    "closed_total": cl_pre,
                    "unmerged_triage_share": fmt_frac(triage_pre),
                    "open_30d_rate": fmt_frac(jm_pre["open_30d_rate"]),
                    "mean_interactions_per_pr": fmt_frac(jm_pre["mean_interactions"]),
                    "june_sample_n": jm_pre["n"],
                    "bot_share": fmt_frac(jm_pre["bot_share"]),
                },
                "post_2024_2025": {
                    "created": c_post,
                    "merged": m_post,
                    "closed_unmerged": u_post,
                    "closed_total": cl_post,
                    "unmerged_triage_share": fmt_frac(triage_post),
                    "open_30d_rate": fmt_frac(jm_post["open_30d_rate"]),
                    "mean_interactions_per_pr": fmt_frac(jm_post["mean_interactions"]),
                    "june_sample_n": jm_post["n"],
                    "bot_share": fmt_frac(jm_post["bot_share"]),
                },
                "latest_2026": {
                    "created_350d": c_2026,
                    "merged_350d": m_2026,
                    "closed_unmerged_350d": u_2026,
                    "unmerged_triage_share": fmt_frac(triage_2026),
                    "open_30d_rate": fmt_frac(jm_2026["open_30d_rate"]),
                    "mean_interactions_per_pr": fmt_frac(jm_2026["mean_interactions"]),
                    "june_sample_n": jm_2026["n"],
                    "created_growth_annualized_vs_pre": fmt_frac(created_growth_2026),
                },
                "created_growth_exact": frac_str(created_growth),
                "created_growth": fmt_frac(created_growth),
                "closed_growth": fmt_frac(closed_growth),
                "delta_triage_share": fmt_frac(dt),
                "delta_open_30d_rate": fmt_frac(do),
                "delta_mean_interactions": fmt_frac(di),
                "worsened_flags": worsened_flags,
                "worsened_count": worsened_count,
                "a0_agg_healthy": agg_ok,
                "maintainer_overload": overload,
                "aggregate_blind_overload": bool(agg_ok and overload),
            }
        )

    # Matched-throughput splitting pairs: |created_growth(safe) - created_growth(over)| <= 3/20
    overloaded = [r for r in repo_rows if r["maintainer_overload"]]
    non_overloaded = [r for r in repo_rows if not r["maintainer_overload"]]
    splitting_pairs: list[dict[str, Any]] = []
    for r_safe in non_overloaded:
        # Ensure r_safe is genuinely non-draining (worsened_count <= 1 and not worsening on both rate channels)
        if r_safe["worsened_count"] > 1:
            continue
        gs = Fraction(r_safe["created_growth_exact"])
        for r_over in overloaded:
            go = Fraction(r_over["created_growth_exact"])
            diff = abs(gs - go)
            if diff <= LEG_B_THROUGHPUT_BAND:
                splitting_pairs.append(
                    {
                        "non_overloaded_repo": r_safe["repo"],
                        "non_overloaded_created_growth": r_safe["created_growth"],
                        "non_overloaded_worsened_count": r_safe["worsened_count"],
                        "overloaded_repo": r_over["repo"],
                        "overloaded_created_growth": r_over["created_growth"],
                        "overloaded_worsened_count": r_over["worsened_count"],
                        "created_growth_gap": fmt_frac(diff),
                        "created_growth_gap_exact": frac_str(diff),
                    }
                )
    splitting_pairs.sort(key=lambda p: Fraction(p["created_growth_gap_exact"]))

    wx_triage = exact_wilcoxon_signed_rank(d_triage)
    wx_open30 = exact_wilcoxon_signed_rank(d_open30)
    wx_inter = exact_wilcoxon_signed_rank(d_inter)

    wx_2026_triage = exact_wilcoxon_signed_rank(d_2026_triage)
    wx_2026_open30 = exact_wilcoxon_signed_rank(d_2026_open30)
    wx_2026_inter = exact_wilcoxon_signed_rank(d_2026_inter)

    def _fmt_wx(res: dict[str, Any]) -> dict[str, Any]:
        return {
            "n_nonzero": res["n_nonzero"],
            "w_plus": frac_str(res["w_plus"]),
            "w_minus": frac_str(res["w_minus"]),
            "direction": res["direction"],
            "p_value_exact": frac_str(res["p"]),
            "p_value": fmt_frac(res["p"], QUANT_6DP),
        }

    sig_worsen_channels = sum(
        1
        for res in (wx_triage, wx_open30, wx_inter)
        if res["direction"] == "positive" and res["p"] < ALPHA
    )
    blind_overloaded = [r["repo"] for r in repo_rows if r["aggregate_blind_overload"]]
    n_over = len(overloaded)
    majority_blind = (n_over > 0) and (len(blind_overloaded) * 2 > n_over)

    if len(splitting_pairs) >= 1 and majority_blind and sig_worsen_channels >= 2:
        verdict = "PASS"
    elif len(blind_overloaded) >= 1 or len(splitting_pairs) >= 1:
        verdict = "MIXED"
    else:
        verdict = "DEFEATED"

    return {
        "verdict": verdict,
        "n_repos": len(repo_rows),
        "n_a0_agg_healthy": sum(1 for r in repo_rows if r["a0_agg_healthy"]),
        "n_maintainer_overload": n_over,
        "n_aggregate_blind_overload": len(blind_overloaded),
        "aggregate_blind_overload_repos": blind_overloaded,
        "n_matched_throughput_splitting_pairs": len(splitting_pairs),
        "splitting_pairs": splitting_pairs[:10],
        "sig_worsening_channels_post_2024_2025": sig_worsen_channels,
        "paired_wilcoxon_2024_2025_vs_2021_2022": {
            "unmerged_triage_share": _fmt_wx(wx_triage),
            "open_30d_rate": _fmt_wx(wx_open30),
            "mean_interactions_per_pr": _fmt_wx(wx_inter),
        },
        "paired_wilcoxon_2026_vs_2021_2022": {
            "unmerged_triage_share": _fmt_wx(wx_2026_triage),
            "open_30d_rate": _fmt_wx(wx_2026_open30),
            "mean_interactions_per_pr": _fmt_wx(wx_2026_inter),
        },
        "repos": repo_rows,
    }


def evaluate_leg_c_status() -> dict[str, Any]:
    if str(LEG_C_DIR) not in sys.path:
        sys.path.insert(0, str(LEG_C_DIR))
    import mir_hw1_q5_bearer_gate as gate  # noqa: E402

    status = gate.pending_human_runs_status()
    cfg = gate.BearerGateConfig()
    return {
        **status,
        "gate_module": "empirical/mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py",
        "gate_test_suite": "empirical/mirror/real-repo-incidents-v1/test_mir_hw1_q5_bearer_gate.py",
        "pre_registered_thresholds": {
            "per_item_agency_budget_s": cfg.per_item_agency_budget_s,
            "agency_floor_s": cfg.agency_floor_s,
            "max_override_cost_s": cfg.max_override_cost_s,
            "dismissal_override_cost_s": cfg.dismissal_override_cost_s,
            "max_fp_triage_overhead_s": frac_str(cfg.max_fp_triage_overhead_s),
            "max_benign_fpr": frac_str(cfg.max_benign_fpr),
            "session_agency_budget_s": cfg.session_agency_budget_s,
        },
    }


def run_evaluation(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    manifest = verify_freeze_manifest(freeze_path)
    data_dir = freeze_path.parent / "data"
    leg_a = evaluate_leg_a(data_dir)
    leg_b = evaluate_leg_b(data_dir)
    leg_c = evaluate_leg_c_status()
    return {
        "schema": "Q5-BEARER-RETURN-V1-REPORT",
        "protocol_id": "Q5-BR-1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_stance": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "freeze_manifest_sha256": sha256_file(freeze_path),
        "locked_files_count": len(manifest["locked_files_sha256"]),
        "leg_a_macro_labour_oot": leg_a,
        "leg_b_github_oss_maintainer": leg_b,
        "leg_c_mir_hw_p1_bearer_gate": leg_c,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Q5-BR-1 offline evaluation / verification.")
    parser.add_argument("--write", action="store_true", help="Write results/q5_bearer_return_report.json.")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify FREEZE-SPEC.json SHA-256 locks and exact match against results/q5_bearer_return_report.json.",
    )
    args = parser.parse_args(argv)

    report = run_evaluation()
    if args.write:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.check:
        if not REPORT_PATH.is_file():
            raise FileNotFoundError(f"Missing report for --check: {REPORT_PATH}")
        on_disk = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        if on_disk != report:
            raise ValueError("On-disk q5_bearer_return_report.json differs from deterministic recomputation")

    summary = {
        "leg_a_verdict": report["leg_a_macro_labour_oot"]["verdict"],
        "leg_a_sub_i": report["leg_a_macro_labour_oot"]["sub_test_i_prefix_blindness"]["verdict"],
        "leg_a_sub_ii": report["leg_a_macro_labour_oot"]["sub_test_ii_oot_alarm"]["verdict"],
        "leg_b_verdict": report["leg_b_github_oss_maintainer"]["verdict"],
        "leg_c_status": report["leg_c_mir_hw_p1_bearer_gate"]["human_execution_status"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
