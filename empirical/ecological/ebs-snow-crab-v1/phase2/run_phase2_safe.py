#!/usr/bin/env python3
"""Out-of-time ecological scorer for EBS-SNOW-CRAB-V1 Phase 2 (PROTOCOL.md).

Evaluates harvest-only baseline A0 ((B_t - F_t)/B_t < 1/2) against thermal-augmented
A1 (A0 or delta_T_t > theta_T) calibrated strictly on 2010-2021 NOAA AFSC/NPFMC data
and scored once on strictly held-out 2022-2026 transitions.

Pure Python stdlib; exact Fraction/Decimal arithmetic; zero bare asserts; zero floats.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "data"
FREEZE_PATH = HERE / "FREEZE-SPEC-PHASE2.json"
REPORT_PATH = HERE / "results" / "phase2_report.json"

QUANT_4DP = Decimal("0.0001")
QUANT_6DP = Decimal("0.000001")

DECLINE_RATIO_LIMIT = Fraction(1, 2)
HARVEST_RATIO_LIMIT = Fraction(1, 4)
ALPHA_LIMIT = Fraction(1, 20)
MAX_MISSING_DT_RATIO = Fraction(1, 10)
MIN_DISCORDANT_FOR_ALPHA = 6


@dataclass(frozen=True)
class TransitionRow:
    stock_id: str
    year: int
    next_year: int
    split: str
    status: str
    b_t: Fraction | None
    b_next: Fraction | None
    f_t: Fraction | None
    delta_t: Fraction | None
    biomass_ratio: Fraction | None
    harvest_ratio: Fraction | None
    balance_ratio: Fraction | None
    is_severe_decline: bool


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
    locked = manifest.get("locked_data_sha256", {})
    if not locked:
        raise ValueError("FREEZE-SPEC-PHASE2.json has empty locked_data_sha256")
    for rel_path, expected_hash in locked.items():
        target = freeze_path.parent / rel_path
        if not target.is_file():
            raise FileNotFoundError(f"Missing locked data file: {target}")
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


def load_temperature_series(
    temp_csv: Path,
) -> tuple[Fraction, Fraction, dict[int, Fraction | None], dict[int, Fraction | None]]:
    raw_temps: dict[int, Fraction | None] = {}
    with temp_csv.open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            year = int(row["year"])
            if row["survey_conducted"] == "true":
                raw_temps[year] = Fraction(row["mean_gear_temperature_c"])
            else:
                raw_temps[year] = None

    baseline_vals = [
        val for yr, val in raw_temps.items() if 1982 <= yr <= 2021 and val is not None
    ]
    n_base = len(baseline_vals)
    if n_base < 2:
        raise ValueError("Insufficient baseline years for climatology")
    baseline_mean = sum(baseline_vals, Fraction(0, 1)) / Fraction(n_base, 1)

    sq_sum = sum((v - baseline_mean) * (v - baseline_mean) for v in baseline_vals)
    var_frac = sq_sum / Fraction(n_base - 1, 1)
    var_dec = Decimal(var_frac.numerator) / Decimal(var_frac.denominator)
    sd_dec = var_dec.sqrt().quantize(QUANT_6DP, rounding=ROUND_HALF_UP)
    baseline_sd = Fraction(sd_dec)

    anomalies: dict[int, Fraction | None] = {}
    for yr in range(2010, 2027):
        t_val = raw_temps.get(yr)
        anomalies[yr] = None if t_val is None else (t_val - baseline_mean)
    return baseline_mean, baseline_sd, raw_temps, anomalies


def load_safe_rows(safe_csv: Path) -> dict[tuple[str, int], dict[str, str]]:
    rows: dict[tuple[str, int], dict[str, str]] = {}
    with safe_csv.open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            rows[(row["stock_id"], int(row["year"]))] = row
    return rows


def extract_biomass(row: dict[str, str], biomass_mode: str) -> Fraction | None:
    if row["survey_available"] != "true":
        return None
    male = Fraction(row["survey_mature_male_t"])
    if biomass_mode == "mature_male":
        return male
    if biomass_mode == "mature_total":
        female = Fraction(row["survey_mature_female_t"])
        return male + female
    raise ValueError(f"Unknown biomass_mode: {biomass_mode}")


def build_transitions(
    safe_rows: dict[tuple[str, int], dict[str, str]],
    anomalies: dict[int, Fraction | None],
    biomass_mode: str = "mature_male",
) -> list[TransitionRow]:
    stock_ids = sorted({sid for sid, _ in safe_rows})
    transitions: list[TransitionRow] = []
    for sid in stock_ids:
        for year in range(2010, 2026):
            next_year = year + 1
            if next_year <= 2021:
                split = "calibration_2010_2021"
            elif year == 2021:
                split = "boundary_2021_2022"
            else:
                split = "held_out_2022_2026"

            r_cur = safe_rows[(sid, year)]
            r_nxt = safe_rows[(sid, next_year)]
            b_t = extract_biomass(r_cur, biomass_mode)
            b_next = extract_biomass(r_nxt, biomass_mode)
            f_t = (
                Fraction(r_cur["total_fishing_mortality_t"])
                if r_cur["fishery_available"] == "true"
                else None
            )
            delta_t = anomalies.get(year)

            if b_t is None or b_next is None or f_t is None or delta_t is None:
                transitions.append(
                    TransitionRow(
                        sid, year, next_year, split, "MISSING_SURVEY_OR_TEMP",
                        b_t, b_next, f_t, delta_t, None, None, None, False,
                    )
                )
                continue
            if b_t == Fraction(0, 1):
                transitions.append(
                    TransitionRow(
                        sid, year, next_year, split, "ZERO_BASELINE_BIOMASS",
                        b_t, b_next, f_t, delta_t, None, None, None, False,
                    )
                )
                continue

            b_ratio = b_next / b_t
            f_ratio = f_t / b_t
            bal_ratio = (b_t - f_t) / b_t
            severe = (b_ratio < DECLINE_RATIO_LIMIT) and (f_ratio < HARVEST_RATIO_LIMIT)
            transitions.append(
                TransitionRow(
                    sid, year, next_year, split, "EVALUABLE",
                    b_t, b_next, f_t, delta_t, b_ratio, f_ratio, bal_ratio, severe,
                )
            )
    return transitions


def calibrate_youden_threshold(train_rows: Sequence[TransitionRow]) -> Fraction:
    evaluable = [r for r in train_rows if r.status == "EVALUABLE" and r.delta_t is not None]
    positives = [r for r in evaluable if r.is_severe_decline]
    negatives = [r for r in evaluable if not r.is_severe_decline]
    unique_dts = sorted({r.delta_t for r in evaluable if r.delta_t is not None})
    candidates = [unique_dts[0] - Fraction(1, 10)]
    for idx in range(len(unique_dts) - 1):
        candidates.append((unique_dts[idx] + unique_dts[idx + 1]) / Fraction(2, 1))
    candidates.append(unique_dts[-1] + Fraction(1, 10))

    best_j: Fraction | None = None
    best_th = Fraction(0, 1)
    for th in candidates:
        tp = sum(1 for r in positives if r.delta_t is not None and r.delta_t > th)
        fp = sum(1 for r in negatives if r.delta_t is not None and r.delta_t > th)
        tpr = Fraction(tp, len(positives)) if positives else Fraction(0, 1)
        fpr = Fraction(fp, len(negatives)) if negatives else Fraction(0, 1)
        j_stat = tpr - fpr
        if best_j is None or j_stat > best_j or (j_stat == best_j and th > best_th):
            best_j = j_stat
            best_th = th
    return best_th


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value for discordant counts (b, c)."""
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    p = Fraction(2 * tail, 1 << n)
    return min(Fraction(1, 1), p)


def score_rule_pair(
    rows: Sequence[TransitionRow],
    theta_h: Fraction,
    theta_t: Fraction,
) -> dict[str, Any]:
    evaluable = [r for r in rows if r.status == "EVALUABLE"]
    tp_0 = fp_0 = fn_0 = tn_0 = 0
    tp_1 = fp_1 = fn_1 = tn_1 = 0
    b_event = c_event = 0
    b_acc = c_acc = 0

    for r in evaluable:
        bal = r.balance_ratio
        dt = r.delta_t
        if bal is None or dt is None:
            continue
        p0 = bal < theta_h
        p1 = p0 or (dt > theta_t)
        y = r.is_severe_decline

        if y and p0:
            tp_0 += 1
        elif (not y) and p0:
            fp_0 += 1
        elif y and (not p0):
            fn_0 += 1
        else:
            tn_0 += 1

        if y and p1:
            tp_1 += 1
        elif (not y) and p1:
            fp_1 += 1
        elif y and (not p1):
            fn_1 += 1
        else:
            tn_1 += 1

        if y:
            if p1 and (not p0):
                b_event += 1
            elif p0 and (not p1):
                c_event += 1

        c0_ok = p0 == y
        c1_ok = p1 == y
        if c1_ok and (not c0_ok):
            b_acc += 1
        elif c0_ok and (not c1_ok):
            c_acc += 1

    n_pos = tp_0 + fn_0
    n_neg = fp_0 + tn_0
    fc_0 = Fraction(fn_0, n_pos) if n_pos else Fraction(0, 1)
    fc_1 = Fraction(fn_1, n_pos) if n_pos else Fraction(0, 1)
    fa_0 = Fraction(fp_0, n_neg) if n_neg else Fraction(0, 1)
    fa_1 = Fraction(fp_1, n_neg) if n_neg else Fraction(0, 1)
    p_event = exact_mcnemar_two_sided(b_event, c_event)
    p_acc = exact_mcnemar_two_sided(b_acc, c_acc)

    return {
        "n_total_pairs": len(rows),
        "n_evaluable": len(evaluable),
        "n_severe_declines": n_pos,
        "n_non_events": n_neg,
        "theta_h_exact": frac_str(theta_h),
        "theta_t_exact": frac_str(theta_t),
        "theta_t_decimal": fmt_frac(theta_t, QUANT_6DP),
        "A0": {
            "tp": tp_0, "fp": fp_0, "fn": fn_0, "tn": tn_0,
            "false_clearance_rate_exact": frac_str(fc_0),
            "false_clearance_rate": fmt_frac(fc_0),
            "false_alarm_rate_exact": frac_str(fa_0),
            "false_alarm_rate": fmt_frac(fa_0),
        },
        "A1": {
            "tp": tp_1, "fp": fp_1, "fn": fn_1, "tn": tn_1,
            "false_clearance_rate_exact": frac_str(fc_1),
            "false_clearance_rate": fmt_frac(fc_1),
            "false_alarm_rate_exact": frac_str(fa_1),
            "false_alarm_rate": fmt_frac(fa_1),
        },
        "mcnemar_event_recall": {
            "b_a1_only": b_event,
            "c_a0_only": c_event,
            "p_value_exact": frac_str(p_event),
            "p_value": fmt_frac(p_event, QUANT_6DP),
        },
        "mcnemar_overall_accuracy": {
            "b_a1_correct_only": b_acc,
            "c_a0_correct_only": c_acc,
            "p_value_exact": frac_str(p_acc),
            "p_value": fmt_frac(p_acc, QUANT_6DP),
        },
    }


def evaluate_k1_verdict(
    held_out_score: dict[str, Any],
    overall_missing_dt: Fraction,
    held_out_missing_dt: Fraction,
) -> tuple[str, list[str]]:
    triggers: list[str] = []
    if overall_missing_dt > MAX_MISSING_DT_RATIO or held_out_missing_dt > MAX_MISSING_DT_RATIO:
        triggers.append("missing_delta_t_exceeds_10_percent")
        return "INCONCLUSIVE", triggers

    fc_0 = Fraction(held_out_score["A0"]["false_clearance_rate_exact"])
    fc_1 = Fraction(held_out_score["A1"]["false_clearance_rate_exact"])
    fa_0 = Fraction(held_out_score["A0"]["false_alarm_rate_exact"])
    fa_1 = Fraction(held_out_score["A1"]["false_alarm_rate_exact"])
    p_ev = Fraction(held_out_score["mcnemar_event_recall"]["p_value_exact"])
    n_events = int(held_out_score["n_severe_declines"])

    if fc_1 >= fc_0:
        triggers.append("a1_false_clearance_not_strictly_lower")
    if fa_1 > fa_0:
        triggers.append("a1_benign_false_alarms_strictly_higher")
    if p_ev >= ALPHA_LIMIT:
        triggers.append("mcnemar_event_p_ge_0_05")
    if n_events < MIN_DISCORDANT_FOR_ALPHA:
        triggers.append("held_out_severe_declines_lt_6_min_power")

    if triggers:
        return "DEFEATED", triggers
    return "CORROBORATED", triggers


def run_evaluation(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    manifest = verify_freeze_manifest(freeze_path)
    base_dir = freeze_path.parent / "data"
    temp_csv = base_dir / "ebs_coldpool_temp_1982_2026.csv"
    safe_csv = base_dir / "ebs_crab_safe_2010_2026.csv"

    baseline_mean, baseline_sd, raw_temps, anomalies = load_temperature_series(temp_csv)
    safe_rows = load_safe_rows(safe_csv)

    overall_years = list(range(2010, 2027))
    held_out_years = list(range(2022, 2027))
    overall_missing_cnt = sum(1 for y in overall_years if anomalies.get(y) is None)
    held_out_missing_cnt = sum(1 for y in held_out_years if anomalies.get(y) is None)
    overall_missing_dt = Fraction(overall_missing_cnt, len(overall_years))
    held_out_missing_dt = Fraction(held_out_missing_cnt, len(held_out_years))

    transitions_male = build_transitions(safe_rows, anomalies, biomass_mode="mature_male")
    transitions_total = build_transitions(safe_rows, anomalies, biomass_mode="mature_total")

    train_male = [r for r in transitions_male if r.split == "calibration_2010_2021"]
    held_male = [r for r in transitions_male if r.split == "held_out_2022_2026"]
    boundary_male = [r for r in transitions_male if r.split == "boundary_2021_2022"]

    train_total = [r for r in transitions_total if r.split == "calibration_2010_2021"]
    held_total = [r for r in transitions_total if r.split == "held_out_2022_2026"]

    theta_h = DECLINE_RATIO_LIMIT  # closed harvest-only balance (B_t - F_t)/B_t < 1/2
    theta_t_1sd = baseline_sd
    theta_t_youden = calibrate_youden_threshold(train_male)
    theta_t_youden_total = calibrate_youden_threshold(train_total)

    primary_held_1sd = score_rule_pair(held_male, theta_h, theta_t_1sd)
    verdict_primary, k1_triggers = evaluate_k1_verdict(
        primary_held_1sd, overall_missing_dt, held_out_missing_dt
    )

    sensitivity_held_youden = score_rule_pair(held_male, theta_h, theta_t_youden)
    sensitivity_total_1sd = score_rule_pair(held_total, theta_h, theta_t_1sd)
    sensitivity_total_youden = score_rule_pair(held_total, theta_h, theta_t_youden_total)

    def serialize_transitions(items: Sequence[TransitionRow]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for r in items:
            out.append({
                "stock_id": r.stock_id,
                "year": r.year,
                "next_year": r.next_year,
                "split": r.split,
                "status": r.status,
                "b_t_tonnes": frac_str(r.b_t) if r.b_t is not None else None,
                "b_next_tonnes": frac_str(r.b_next) if r.b_next is not None else None,
                "f_t_tonnes": frac_str(r.f_t) if r.f_t is not None else None,
                "delta_t_c": fmt_frac(r.delta_t, QUANT_6DP) if r.delta_t is not None else None,
                "biomass_ratio": fmt_frac(r.biomass_ratio) if r.biomass_ratio is not None else None,
                "harvest_ratio": fmt_frac(r.harvest_ratio) if r.harvest_ratio is not None else None,
                "balance_ratio": fmt_frac(r.balance_ratio) if r.balance_ratio is not None else None,
                "is_severe_decline": r.is_severe_decline,
            })
        return out

    return {
        "schema": "EBS-SNOW-CRAB-V1-PHASE2-REPORT",
        "substrate": "external-world",
        "verdict": verdict_primary,
        "k1_triggers": k1_triggers,
        "freeze_manifest_sha256": sha256_file(freeze_path),
        "locked_data_sha256": manifest["locked_data_sha256"],
        "climatology_1982_2021": {
            "mean_gear_temp_c_exact": frac_str(baseline_mean),
            "mean_gear_temp_c": fmt_frac(baseline_mean, QUANT_6DP),
            "sd_gear_temp_c_exact": frac_str(baseline_sd),
            "sd_gear_temp_c": fmt_frac(baseline_sd, QUANT_6DP),
        },
        "missingness": {
            "delta_t_2010_2026_missing_exact": frac_str(overall_missing_dt),
            "delta_t_2010_2026_missing_pct": fmt_frac(overall_missing_dt * Fraction(100, 1)),
            "delta_t_2022_2026_missing_exact": frac_str(held_out_missing_dt),
            "delta_t_2022_2026_missing_pct": fmt_frac(held_out_missing_dt * Fraction(100, 1)),
            "note_2020": "2020 survey & coldpool cancelled (COVID-19); 2019->2020 and 2020->2021 marked MISSING_SURVEY_OR_TEMP.",
            "note_2026": "2026/27 fishery incomplete as of Dec 2026 and 2027 survey not yet conducted; 2026->2027 unavailable.",
        },
        "primary_mature_male": {
            "calibration_2010_2021_1sd": score_rule_pair(train_male, theta_h, theta_t_1sd),
            "held_out_2022_2026_1sd": primary_held_1sd,
            "calibration_2010_2021_youden": score_rule_pair(train_male, theta_h, theta_t_youden),
            "held_out_2022_2026_youden": sensitivity_held_youden,
            "boundary_2021_2022_events": [
                e for e in serialize_transitions(boundary_male) if e["is_severe_decline"]
            ],
            "calibration_events": [
                e for e in serialize_transitions(train_male) if e["is_severe_decline"]
            ],
            "held_out_transitions": serialize_transitions(held_male),
        },
        "sensitivity_mature_total": {
            "held_out_2022_2026_1sd": sensitivity_total_1sd,
            "held_out_2022_2026_youden": sensitivity_total_youden,
            "held_out_events": [
                e for e in serialize_transitions(held_total) if e["is_severe_decline"]
            ],
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run EBS-SNOW-CRAB-V1 Phase 2 out-of-time scoring.")
    parser.add_argument("--write", action="store_true", help="Write phase2_report.json.")
    args = parser.parse_args(argv)

    report = run_evaluation()
    if args.write:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    summary = {
        "verdict": report["verdict"],
        "k1_triggers": report["k1_triggers"],
        "held_out_1sd": report["primary_mature_male"]["held_out_2022_2026_1sd"]["mcnemar_event_recall"],
        "held_out_youden": report["primary_mature_male"]["held_out_2022_2026_youden"]["mcnemar_event_recall"],
    }
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
