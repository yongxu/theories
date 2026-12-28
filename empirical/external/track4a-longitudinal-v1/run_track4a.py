#!/usr/bin/env python3
"""Exact rational evaluation harness for TRACK4A-LONGITUDINAL-V1.

Pure Python 3.11+ stdlib only. ZERO floating-point literals, parsing, or arithmetic.
ZERO imports from formal/, mirror/, wen/, or agent_guard.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter, defaultdict
from datetime import date
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
CORE_TEAM_IDS = frozenset({1972, 1261, 1976})  # genart, secdir, opsdir
SECONDARY_TEAM_IDS = frozenset({1972, 1261, 1976, 2174, 1982, 1974, 1970, 1975})
EVALUABLE_STATES = frozenset({"completed", "no-response"})
ALL_STATES_SENS = frozenset({"completed", "no-response", "rejected"})
KNOWN_ASSIGN_STATES = (
    "accepted",
    "assigned",
    "completed",
    "no-response",
    "overtaken",
    "part-completed",
    "rejected",
    "unknown",
    "withdrawn",
)


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def quarter_of(iso_ts: str) -> tuple[int, int]:
    """Return (year, quarter 1..4) from ISO date or timestamp prefix YYYY-MM-DD."""
    y = int(iso_ts[0:4])
    m = int(iso_ts[5:7])
    q = (m - 1) // 3 + 1
    return (y, q)


def quarter_index(yq: tuple[int, int]) -> int:
    return yq[0] * 4 + (yq[1] - 1)


def quarter_from_index(idx: int) -> tuple[int, int]:
    return (idx // 4, idx % 4 + 1)


def quarter_label(yq: tuple[int, int]) -> str:
    return f"{yq[0]}Q{yq[1]}"


def quarter_range(start: tuple[int, int], end: tuple[int, int]) -> list[tuple[int, int]]:
    s = quarter_index(start)
    e = quarter_index(end)
    return [quarter_from_index(i) for i in range(s, e + 1)]


def parse_iso_date(iso_ts: str | None) -> date | None:
    if not iso_ts or len(iso_ts) < 10:
        return None
    return date.fromisoformat(iso_ts[:10])


def exact_median_int(values: list[int]) -> Fraction | None:
    if not values:
        return None
    s = sorted(values)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return Fraction(s[mid], 1)
    return Fraction(s[mid - 1] + s[mid], 2)


def exact_ols_1d(xs: list[Fraction], ys: list[Fraction]) -> tuple[Fraction, Fraction]:
    """Fit y = a + b*x by exact closed-form rational OLS."""
    n = len(xs)
    if n < 2 or len(ys) != n:
        raise ValueError("OLS requires at least 2 paired points")
    x_bar = sum(xs, Fraction(0)) / n
    y_bar = sum(ys, Fraction(0)) / n
    sxx = sum((x - x_bar) * (x - x_bar) for x in xs)
    if sxx == 0:
        raise ValueError("Degenerate predictor (zero variance)")
    sxy = sum((x - x_bar) * (y - y_bar) for x, y in zip(xs, ys))
    b = sxy / sxx
    a = y_bar - b * x_bar
    return a, b


def _solve_linear_system(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination with partial pivoting over Q."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular normal matrix")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        aug[col] = [v / piv_val for v in aug[col]]
        for r in range(n):
            if r == col:
                continue
            factor = aug[r][col]
            if factor != 0:
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(n + 1)]
    return [aug[r][n] for r in range(n)]


def exact_ols_2d(
    x1s: list[Fraction], x2s: list[Fraction], ys: list[Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    """Fit y = a + b1*x1 + b2*x2 by exact rational normal equations."""
    n = len(ys)
    if n < 3 or len(x1s) != n or len(x2s) != n:
        raise ValueError("2D OLS requires at least 3 rows")
    rows = [(Fraction(1), x1, x2) for x1, x2 in zip(x1s, x2s)]
    xtx = [[Fraction(0)] * 3 for _ in range(3)]
    xty = [Fraction(0)] * 3
    for row, y in zip(rows, ys):
        for i in range(3):
            xty[i] += row[i] * y
            for j in range(3):
                xtx[i][j] += row[i] * row[j]
    a, b1, b2 = _solve_linear_system(xtx, xty)
    return a, b1, b2


def exact_sse(actual: list[Fraction], pred: list[Fraction]) -> Fraction:
    return sum((a - p) * (a - p) for a, p in zip(actual, pred))


def exact_mae(actual: list[Fraction], pred: list[Fraction]) -> Fraction:
    n = len(actual)
    return sum(abs(a - p) for a, p in zip(actual, pred)) / n


def exact_sign_test_one_sided(wins: int, n_trials: int) -> Fraction:
    """Exact P(X >= wins) for X ~ Binomial(n_trials, 1/2)."""
    if n_trials <= 0:
        return Fraction(1, 1)
    if wins <= 0:
        return Fraction(1, 1)
    if wins > n_trials:
        return Fraction(0, 1)
    num = sum(math.comb(n_trials, k) for k in range(wins, n_trials + 1))
    den = 1 << n_trials
    return Fraction(num, den)


def compare_errors_sign_test(
    actual: list[Fraction], pred_model: list[Fraction], pred_base: list[Fraction]
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    for y, pm, pb in zip(actual, pred_model, pred_base):
        em = abs(y - pm)
        eb = abs(y - pb)
        if em < eb:
            wins += 1
        elif em > eb:
            losses += 1
        else:
            ties += 1
    n = len(actual)
    p_ties_nonwin = exact_sign_test_one_sided(wins, n)
    p_drop_ties = exact_sign_test_one_sided(wins, wins + losses)
    return {
        "n_total": n,
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "p_one_sided_ties_as_nonwins": frac_str(p_ties_nonwin),
        "p_one_sided_drop_ties_descriptive": frac_str(p_drop_ties),
        "passes_1_in_20": p_ties_nonwin <= Fraction(1, 20),
    }


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_freeze_locks(base_dir: Path) -> tuple[bool, list[str]]:
    freeze_path = base_dir / "FREEZE-SPEC.json"
    if not freeze_path.exists():
        return False, ["missing FREEZE-SPEC.json"]
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    locked = spec.get("locked_sha256", {})
    if not isinstance(locked, dict) or not locked:
        return False, ["locked_sha256 missing or empty"]
    errors: list[str] = []
    repo_root = base_dir.parents[2]
    for rel, expected in sorted(locked.items()):
        target = repo_root / rel
        if not target.exists():
            errors.append(f"missing locked file: {rel}")
            continue
        actual = _sha256_file(target)
        if actual != expected:
            errors.append(f"sha256 mismatch for {rel}: expected {expected}, got {actual}")
    return len(errors) == 0, errors


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if line:
                rows.append(json.loads(line))
    return rows


def build_quarterly_panel(
    requests: list[dict[str, Any]],
    assignments: list[dict[str, Any]],
    team_ids: frozenset[int],
    start_q: tuple[int, int],
    end_q: tuple[int, int],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Construct exact quarterly series (K_t, C_t, X_t, Y_t) and confounder diagnostics."""
    rr_by_id: dict[int, dict[str, Any]] = {}
    k_by_q: Counter[int] = Counter()
    sla_windows_by_year: dict[int, list[int]] = defaultdict(list)
    dropped_missing_deadline = 0
    dropped_neg_deadline = 0

    for rr in requests:
        rr_by_id[int(rr["id"])] = rr
        if int(rr["team_id"]) not in team_ids:
            continue
        rt = rr.get("time")
        if not rt:
            continue
        yq = quarter_of(rt)
        qi = quarter_index(yq)
        if quarter_index(start_q) <= qi <= quarter_index(end_q):
            k_by_q[qi] += 1
        d_req = parse_iso_date(rt)
        d_dl = parse_iso_date(rr.get("deadline"))
        if d_dl is None:
            dropped_missing_deadline += 1
        elif d_req is not None:
            if d_dl < d_req:
                dropped_neg_deadline += 1
            elif quarter_index(start_q) <= qi <= quarter_index(end_q):
                sla_windows_by_year[yq[0]].append((d_dl - d_req).days)

    # Map strictly lagged active reviewers by assignment quarter (ALL states!)
    reviewers_by_assign_q: dict[int, set[str]] = defaultdict(set)
    # Group assignments by parent request quarter
    assigns_by_req_q: dict[int, list[tuple[dict[str, Any], dict[str, Any]]]] = defaultdict(list)
    orphan_assignments = 0

    for a in assignments:
        rr = rr_by_id.get(int(a["rr_id"]))
        if rr is None:
            orphan_assignments += 1
            continue
        if int(rr["team_id"]) not in team_ids:
            continue
        ao = a.get("assigned_on")
        rh = a.get("reviewer_hash")
        if ao and rh:
            aqi = quarter_index(quarter_of(ao))
            reviewers_by_assign_q[aqi].add(rh)
        rt = rr.get("time")
        if rt:
            rqi = quarter_index(quarter_of(rt))
            assigns_by_req_q[rqi].append((a, rr))

    quarters = quarter_range(start_q, end_q)
    series: list[dict[str, Any]] = []
    missing_completed_ts_total = 0
    neg_window_assign_total = 0
    missing_dl_assign_total = 0

    for t_idx, yq in enumerate(quarters):
        qi = quarter_index(yq)
        k_t = k_by_q.get(qi, 0)

        # Strictly lagged 4-quarter window [qi-4, qi-1]: zero overlap with q_t
        lagged_reviewers: set[str] = set()
        for prev_qi in range(qi - 4, qi):
            lagged_reviewers.update(reviewers_by_assign_q.get(prev_qi, set()))
        c_t = len(lagged_reviewers)

        state_counts: Counter[str] = Counter()
        total_linked = 0
        evaluable_n = 0
        breach_n = 0
        completed_n = 0
        late_completed_n = 0
        all_states_n = 0
        all_states_breach_n = 0
        lag_days: list[int] = []
        q_neg_dl = 0
        q_miss_dl = 0
        q_miss_comp_ts = 0

        for a, rr in assigns_by_req_q.get(qi, []):
            total_linked += 1
            st = a.get("state") or "unknown"
            state_counts[st] += 1

            d_req = parse_iso_date(rr.get("time"))
            d_dl = parse_iso_date(rr.get("deadline"))
            if d_dl is None:
                q_miss_dl += 1
                missing_dl_assign_total += 1
                continue
            if d_req is not None and d_dl < d_req:
                q_neg_dl += 1
                neg_window_assign_total += 1
                continue

            d_comp = parse_iso_date(a.get("completed_on"))
            d_assign = parse_iso_date(a.get("assigned_on"))
            is_late_comp = False
            if st == "completed":
                if d_comp is None:
                    q_miss_comp_ts += 1
                    missing_completed_ts_total += 1
                    continue
                completed_n += 1
                is_late_comp = d_comp > d_dl
                if is_late_comp:
                    late_completed_n += 1
                if d_assign is not None:
                    lag_days.append((d_comp - d_assign).days)

            if st in EVALUABLE_STATES:
                evaluable_n += 1
                if st == "no-response" or is_late_comp:
                    breach_n += 1

            if st in ALL_STATES_SENS:
                all_states_n += 1
                if st in ("no-response", "rejected") or is_late_comp:
                    all_states_breach_n += 1

        y_t = Fraction(breach_n, evaluable_n) if evaluable_n > 0 else None
        y_late = Fraction(late_completed_n, completed_n) if completed_n > 0 else None
        y_all = Fraction(all_states_breach_n, all_states_n) if all_states_n > 0 else None
        y_med_lag = exact_median_int(lag_days)
        x_t = Fraction(k_t, c_t) if c_t > 0 else None
        mult = Fraction(total_linked, k_t) if k_t > 0 else None

        series.append(
            {
                "t": t_idx,
                "quarter": quarter_label(yq),
                "year": yq[0],
                "q": yq[1],
                "K_t": k_t,
                "C_t": c_t,
                "X_t": x_t,
                "Y_t": y_t,
                "evaluable_n": evaluable_n,
                "breach_n": breach_n,
                "completed_n": completed_n,
                "late_completed_n": late_completed_n,
                "Y_t_late_only": y_late,
                "all_states_n": all_states_n,
                "all_states_breach_n": all_states_breach_n,
                "Y_t_all_states": y_all,
                "Y_t_median_lag_days": y_med_lag,
                "total_linked_assignments": total_linked,
                "assignments_per_request": mult,
                "dropped_neg_deadline": q_neg_dl,
                "dropped_missing_deadline": q_miss_dl,
                "dropped_completed_missing_ts": q_miss_comp_ts,
                "state_counts": {s: state_counts.get(s, 0) for s in KNOWN_ASSIGN_STATES},
            }
        )

    yearly_sla = {
        str(yr): (frac_str(m) if (m := exact_median_int(vals)) is not None else None)
        for yr, vals in sorted(sla_windows_by_year.items())
    }
    diagnostics = {
        "orphan_assignments_skipped": orphan_assignments,
        "requests_missing_deadline_all_years": dropped_missing_deadline,
        "requests_neg_deadline_all_years": dropped_neg_deadline,
        "assignments_dropped_missing_deadline": missing_dl_assign_total,
        "assignments_dropped_neg_deadline": neg_window_assign_total,
        "assignments_dropped_completed_missing_ts": missing_completed_ts_total,
        "yearly_median_sla_window_days": yearly_sla,
    }
    return series, diagnostics


def evaluate_cohort(
    series: list[dict[str, Any]],
    train_end_q: str,
    freeze_ok: bool,
    min_total: int = 24,
    min_heldout: int = 10,
) -> dict[str, Any]:
    train = [r for r in series if r["quarter"] <= train_end_q]
    test = [r for r in series if r["quarter"] > train_end_q]

    c_train = [r["C_t"] for r in train]
    c_test = [r["C_t"] for r in test]
    g0_checks = {
        "freeze_locks_ok": freeze_ok,
        "total_quarters_ge_24": len(series) >= min_total,
        "heldout_quarters_ge_10": len(test) >= min_heldout,
        "min_C_train_gt_0": bool(c_train) and min(c_train) > 0,
        "min_C_heldout_gt_0": bool(c_test) and min(c_test) > 0,
        "C_train_non_constant": bool(c_train) and max(c_train) > min(c_train),
        "all_Y_t_defined": all(r["Y_t"] is not None for r in series),
        "all_X_t_defined": all(r["X_t"] is not None for r in series),
        "train_ge_3": len(train) >= 3,
    }
    g0_pass = all(g0_checks.values())

    if not g0_pass:
        return {
            "G0_integrity": False,
            "G0_checks": g0_checks,
            "n_total": len(series),
            "n_train": len(train),
            "n_heldout": len(test),
            "overall_verdict": "INCONCLUSIVE",
            "lambda_chosen_by_system": None,
        }

    x_tr = [r["X_t"] for r in train]
    k_tr = [Fraction(r["K_t"], 1) for r in train]
    c_tr_f = [Fraction(r["C_t"], 1) for r in train]
    t_tr = [Fraction(r["t"], 1) for r in train]
    y_tr = [r["Y_t"] for r in train]

    x_te = [r["X_t"] for r in test]
    k_te = [Fraction(r["K_t"], 1) for r in test]
    c_te_f = [Fraction(r["C_t"], 1) for r in test]
    t_te = [Fraction(r["t"], 1) for r in test]
    y_te = [r["Y_t"] for r in test]

    # Exact rational OLS strictly on Train
    a_ratio, b_ratio = exact_ols_1d(x_tr, y_tr)
    a_inflow, b_inflow = exact_ols_1d(k_tr, y_tr)
    a_trend, b_trend = exact_ols_1d(t_tr, y_tr)
    y_train_mean = sum(y_tr, Fraction(0)) / len(y_tr)
    y_train_last = y_tr[-1]

    # Descriptive 2D additive OLS: a + b1*K_t + b2*C_t
    b3_error = None
    try:
        a_add, b1_add, b2_add = exact_ols_2d(k_tr, c_tr_f, y_tr)
        pred_b3 = [a_add + b1_add * k + b2_add * c for k, c in zip(k_te, c_te_f)]
        b3_params = {"a": frac_str(a_add), "b_K": frac_str(b1_add), "b_C": frac_str(b2_add)}
        b3_sse = exact_sse(y_te, pred_b3)
        b3_mae = exact_mae(y_te, pred_b3)
    except ValueError as err:
        b3_error = str(err)
        pred_b3 = []
        b3_params = {}
        b3_sse = None
        b3_mae = None

    # Held-out predictions
    pred_ratio = [a_ratio + b_ratio * x for x in x_te]
    # B0_persistence: 1-step-ahead actual previous quarter (stronger bar!)
    last_train_y = y_tr[-1]
    pred_b0 = [last_train_y] + y_te[:-1]
    pred_b1 = [a_inflow + b_inflow * k for k in k_te]
    pred_b2 = [a_trend + b_trend * t for t in t_te]
    pred_b0_mean = [y_train_mean for _ in test]
    pred_b0_last = [y_train_last for _ in test]

    sse_ratio = exact_sse(y_te, pred_ratio)
    sse_b0 = exact_sse(y_te, pred_b0)
    sse_b1 = exact_sse(y_te, pred_b1)
    sse_b2 = exact_sse(y_te, pred_b2)
    sse_b0_mean = exact_sse(y_te, pred_b0_mean)
    sse_b0_last = exact_sse(y_te, pred_b0_last)

    mae_ratio = exact_mae(y_te, pred_ratio)
    mae_b0 = exact_mae(y_te, pred_b0)
    mae_b1 = exact_mae(y_te, pred_b1)
    mae_b2 = exact_mae(y_te, pred_b2)
    mae_b0_mean = exact_mae(y_te, pred_b0_mean)
    mae_b0_last = exact_mae(y_te, pred_b0_last)

    st_b0 = compare_errors_sign_test(y_te, pred_ratio, pred_b0)
    st_b1 = compare_errors_sign_test(y_te, pred_ratio, pred_b1)
    st_b2 = compare_errors_sign_test(y_te, pred_ratio, pred_b2)

    g1 = b_ratio > 0
    g2 = sse_ratio < sse_b0
    g3 = sse_ratio < sse_b1
    g4 = sse_ratio < sse_b2
    g5 = mae_ratio < min(mae_b0, mae_b1, mae_b2)
    g6 = st_b0["passes_1_in_20"] and st_b1["passes_1_in_20"] and st_b2["passes_1_in_20"]

    if g1 and g2 and g3 and g4 and g5 and g6:
        verdict = "PASS"
    elif g1 and g2 and g3 and g4:
        verdict = "MIXED"
    else:
        verdict = "DEFEATED"

    heldout_predictions = []
    for i, r in enumerate(test):
        heldout_predictions.append(
            {
                "quarter": r["quarter"],
                "K_t": r["K_t"],
                "C_t": r["C_t"],
                "X_t": frac_str(r["X_t"]),
                "Y_t": frac_str(r["Y_t"]),
                "pred_M_cap_ratio": frac_str(pred_ratio[i]),
                "pred_B0_persistence": frac_str(pred_b0[i]),
                "pred_B1_inflow_only": frac_str(pred_b1[i]),
                "pred_B2_linear_time_trend": frac_str(pred_b2[i]),
            }
        )

    return {
        "G0_integrity": True,
        "G0_checks": g0_checks,
        "n_total": len(series),
        "n_train": len(train),
        "n_heldout": len(test),
        "train_range": [train[0]["quarter"], train[-1]["quarter"]],
        "heldout_range": [test[0]["quarter"], test[-1]["quarter"]],
        "C_train_min_max": [min(c_train), max(c_train)],
        "C_heldout_min_max": [min(c_test), max(c_test)],
        "lambda_chosen_by_system": None,
        "models": {
            "M_cap_ratio": {
                "params": {"a": frac_str(a_ratio), "b": frac_str(b_ratio)},
                "heldout_sse": frac_str(sse_ratio),
                "heldout_mse": frac_str(sse_ratio / len(test)),
                "heldout_mae": frac_str(mae_ratio),
            },
            "B0_persistence": {
                "params": {},
                "heldout_sse": frac_str(sse_b0),
                "heldout_mse": frac_str(sse_b0 / len(test)),
                "heldout_mae": frac_str(mae_b0),
            },
            "B1_inflow_only": {
                "params": {"a": frac_str(a_inflow), "b": frac_str(b_inflow)},
                "heldout_sse": frac_str(sse_b1),
                "heldout_mse": frac_str(sse_b1 / len(test)),
                "heldout_mae": frac_str(mae_b1),
            },
            "B2_linear_time_trend": {
                "params": {"a": frac_str(a_trend), "b": frac_str(b_trend)},
                "heldout_sse": frac_str(sse_b2),
                "heldout_mse": frac_str(sse_b2 / len(test)),
                "heldout_mae": frac_str(mae_b2),
            },
            "descriptive_B0_train_mean": {
                "params": {"mean": frac_str(y_train_mean)},
                "heldout_sse": frac_str(sse_b0_mean),
                "heldout_mae": frac_str(mae_b0_mean),
            },
            "descriptive_B0_train_last": {
                "params": {"last_train_Y": frac_str(y_train_last)},
                "heldout_sse": frac_str(sse_b0_last),
                "heldout_mae": frac_str(mae_b0_last),
            },
            "descriptive_B3_additive_KC": {
                "params": b3_params,
                "error": b3_error,
                "heldout_sse": frac_str(b3_sse) if b3_sse is not None else None,
                "heldout_mae": frac_str(b3_mae) if b3_mae is not None else None,
            },
        },
        "sign_tests_vs_M_cap_ratio": {
            "B0_persistence": st_b0,
            "B1_inflow_only": st_b1,
            "B2_linear_time_trend": st_b2,
        },
        "gates": {
            "G0_integrity": True,
            "G1_direction": g1,
            "G2_beats_B0": g2,
            "G3_beats_B1": g3,
            "G4_beats_B2": g4,
            "G5_mae": g5,
            "G6_sign_test": g6,
        },
        "overall_verdict": verdict,
        "heldout_predictions": heldout_predictions,
    }


def serialize_panel(series: list[dict[str, Any]]) -> list[dict[str, Any]]:
    out = []
    for r in series:
        item = dict(r)
        for key in ("X_t", "Y_t", "Y_t_late_only", "Y_t_all_states", "Y_t_median_lag_days", "assignments_per_request"):
            v = item[key]
            item[key] = frac_str(v) if isinstance(v, Fraction) else v
        out.append(item)
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="TRACK4A-LONGITUDINAL-V1 exact evaluator")
    parser.add_argument("--check-freeze", action="store_true", help="Verify FREEZE-SPEC.json SHA-256 locks only")
    parser.add_argument("--write-results", action="store_true", help="Write results/summary.json")
    args = parser.parse_args(argv)

    freeze_ok, freeze_errs = verify_freeze_locks(HERE)
    if args.check_freeze:
        if freeze_ok:
            print("FREEZE_CHECK: OK")
            return 0
        for e in freeze_errs:
            print(f"FREEZE_CHECK_ERR: {e}", file=sys.stderr)
        return 1

    if not freeze_ok:
        for e in freeze_errs:
            print(f"FREEZE_CHECK_ERR: {e}", file=sys.stderr)
        return 1

    data_dir = HERE / "data"
    requests = load_jsonl(data_dir / "review_requests.jsonl")
    assignments = load_jsonl(data_dir / "review_assignments.jsonl")
    provenance = json.loads((data_dir / "PROVENANCE.json").read_text(encoding="utf-8"))

    # Primary balanced 3-team cohort: 2015Q1..2026Q2 (2014 warm-up), train <= 2022Q4
    primary_series, primary_diag = build_quarterly_panel(
        requests, assignments, CORE_TEAM_IDS, (2015, 1), (2026, 2)
    )
    primary_eval = evaluate_cohort(primary_series, "2022Q4", freeze_ok=True)

    # Secondary non-deciding 8-team balanced cohort: 2018Q1..2026Q2 (2017 warm-up)
    secondary_series, secondary_diag = build_quarterly_panel(
        requests, assignments, SECONDARY_TEAM_IDS, (2018, 1), (2026, 2)
    )
    secondary_eval = evaluate_cohort(secondary_series, "2022Q4", freeze_ok=True, min_total=24, min_heldout=10)

    summary = {
        "schema": "track4a-summary/v1",
        "experiment_id": "TRACK4A-LONGITUDINAL-V1",
        "standing": "external-world",
        "hard_cap_usd": "0.00",
        "lambda_chosen_by_system": None,
        "provenance_fetched_at_utc": provenance["fetched_at_utc"],
        "overall_verdict": primary_eval["overall_verdict"],
        "primary_core_3_teams": {
            "teams": ["genart", "secdir", "opsdir"],
            "evaluation": primary_eval,
            "diagnostics": primary_diag,
            "quarterly_series": serialize_panel(primary_series),
        },
        "secondary_robustness_8_teams": {
            "teams": ["genart", "secdir", "opsdir", "tsvart", "rtgdir", "intdir", "yangdoctors", "iotdir"],
            "note": "Non-deciding robustness check only.",
            "evaluation": secondary_eval,
            "diagnostics": secondary_diag,
            "quarterly_series": serialize_panel(secondary_series),
        },
    }

    if args.write_results:
        res_dir = HERE / "results"
        res_dir.mkdir(parents=True, exist_ok=True)
        out_path = res_dir / "summary.json"
        out_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"WROTE {out_path.name} sha256={_sha256_file(out_path)} verdict={summary['overall_verdict']}")
    else:
        print(json.dumps({"overall_verdict": summary["overall_verdict"], "gates": primary_eval.get("gates")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
