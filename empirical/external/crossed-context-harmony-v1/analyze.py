#!/usr/bin/env python3
"""Pre-registered offline benchmark for Crossed-Context Non-Nestedness,
Harmony (和) Survival Advantage, and Shared-Shock Collapse Wall (CCH-V1).

Pure Python 3 stdlib only. Exact int / Fraction arithmetic for all core
quantities, Wilcoxon signed-rank p-values, and permutation test comparisons.
Deterministic 50-digit Decimal arithmetic solely for square roots in
Pearson/Spearman correlations and formatted decimal summaries.
Zero bare asserts.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
import random
import sys
import zipfile
from decimal import Decimal, ROUND_HALF_EVEN, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Any

getcontext().prec = 50
getcontext().rounding = ROUND_HALF_EVEN

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
WB_ZIP_PATH = REPO_ROOT / "empirical/human/q5-bearer-return-v1/data/wb_SL_GDP_PCAP_EM_KD_raw.zip"
EBS_CSV_PATH = REPO_ROOT / "empirical/ecological/ebs-snow-crab-v1/phase2/data/ebs_crab_safe_2010_2026.csv"
PROTOCOL_PATH = SCRIPT_DIR / "PROTOCOL.md"
ANALYZE_PATH = SCRIPT_DIR / "analyze.py"
FREEZE_SPEC_PATH = SCRIPT_DIR / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = SCRIPT_DIR / "RESULTS.json"

PERMUTATION_SEED = 20261222
PERMUTATION_B = 100_000
ALPHA = Fraction(1, 20)
INVVAR_EPS = Fraction(1, 1_000_000)

WB_CAL_YEARS = list(range(1992, 2007))   # 15 transitions (levels 1991..2006)
WB_TEST_YEARS = list(range(2008, 2024))  # 16 transitions (levels 2007..2023)
WB_ALL_LEVEL_YEARS = list(range(1991, 2024))  # 33 levels


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def frac_to_dec_str(x: Fraction, places: int = 6) -> str:
    d = Decimal(x.numerator) / Decimal(x.denominator)
    q = Decimal(10) ** (-places)
    return str(d.quantize(q, rounding=ROUND_HALF_EVEN))


def frac_record(x: Fraction, places: int = 6) -> dict[str, Any]:
    dec6 = frac_to_dec_str(x, places)
    if x.numerator.bit_length() <= 256 and x.denominator.bit_length() <= 256:
        return {"exact": f"{x.numerator}/{x.denominator}", "decimal": dec6}
    return {
        "exact_bit_lengths": [x.numerator.bit_length(), x.denominator.bit_length()],
        "decimal_12": frac_to_dec_str(x, 12),
        "decimal": dec6,
    }


def dec_to_str(d: Decimal, places: int = 6) -> str:
    q = Decimal(10) ** (-places)
    return str(d.quantize(q, rounding=ROUND_HALF_EVEN))


def frac_to_dec(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def mean_frac(xs: list[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("mean_frac requires non-empty sequence")
    return sum(xs, Fraction(0)) / len(xs)


def median_frac(xs: list[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("median_frac requires non-empty sequence")
    s = sorted(xs)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return s[mid]
    return (s[mid - 1] + s[mid]) / 2


def var_pop_frac(xs: list[Fraction]) -> Fraction:
    if not xs:
        raise ValueError("var_pop_frac requires non-empty sequence")
    mu = mean_frac(xs)
    return sum((x - mu) * (x - mu) for x in xs) / len(xs)


def average_ranks(values: list[Fraction] | list[Decimal]) -> list[Fraction]:
    """Exact rational 1-based average ranks (handling ties exactly)."""
    n = len(values)
    indexed = sorted(range(n), key=lambda i: values[i])
    ranks = [Fraction(0)] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and values[indexed[j]] == values[indexed[i]]:
            j += 1
        # 1-based positions (i+1)..j -> average is (i + 1 + j) / 2
        avg_rank = Fraction(i + 1 + j, 2)
        for k in range(i, j):
            ranks[indexed[k]] = avg_rank
        i = j
    return ranks


def pearson_decimal(xs: list[Fraction], ys: list[Fraction]) -> Decimal:
    """Deterministic 50-digit Decimal Pearson correlation over exact Fraction inputs."""
    n = len(xs)
    if n == 0 or n != len(ys):
        raise ValueError("pearson_decimal requires equal non-empty lists")
    mx = mean_frac(xs)
    my = mean_frac(ys)
    dx = [x - mx for x in xs]
    dy = [y - my for y in ys]
    num = sum(a * b for a, b in zip(dx, dy))
    sxx = sum(a * a for a in dx)
    syy = sum(b * b for b in dy)
    if sxx == 0 or syy == 0:
        return Decimal(0)
    denom = (frac_to_dec(sxx) * frac_to_dec(syy)).sqrt()
    if denom == 0:
        return Decimal(0)
    return frac_to_dec(num) / denom


def _scale_to_exact_ints(xs: list[Fraction]) -> list[int]:
    """Multiply exact Fractions by their LCM denominator to obtain exact ints."""
    lcm_d = 1
    for x in xs:
        lcm_d = math.lcm(lcm_d, x.denominator)
    return [x.numerator * (lcm_d // x.denominator) for x in xs]


def spearman_with_perm(
    xs: list[Fraction] | list[Decimal],
    ys: list[Fraction] | list[Decimal],
    b_perms: int = PERMUTATION_B,
    seed: int = PERMUTATION_SEED,
) -> dict[str, Any]:
    """Spearman rank correlation with exact-integer two-sided Monte Carlo permutation p-value."""
    rx = average_ranks(xs)
    ry = average_ranks(ys)
    rho = pearson_decimal(rx, ry)
    mx = mean_frac(rx)
    my = mean_frac(ry)
    cx = [r - mx for r in rx]
    cy = [r - my for r in ry]
    ix = _scale_to_exact_ints(cx)
    iy = _scale_to_exact_ints(cy)
    obs_abs = abs(sum(a * b for a, b in zip(ix, iy)))
    if sum(a * a for a in ix) == 0 or sum(b * b for b in iy) == 0:
        p_frac = Fraction(1, 1)
        return {
            "rho": dec_to_str(Decimal(0)),
            "rho_raw": Decimal(0),
            "p_value": frac_record(p_frac),
            "p_frac": p_frac,
            "hits": b_perms,
            "B": b_perms,
            "degenerate": True,
        }
    rng = random.Random(seed)
    perm = list(ix)
    hits = 0
    for _ in range(b_perms):
        rng.shuffle(perm)
        dot = sum(a * b for a, b in zip(perm, iy))
        if abs(dot) >= obs_abs:
            hits += 1
    p_frac = Fraction(hits + 1, b_perms + 1)
    return {
        "rho": dec_to_str(rho),
        "rho_raw": rho,
        "p_value": frac_record(p_frac),
        "p_frac": p_frac,
        "hits": hits,
        "B": b_perms,
        "degenerate": False,
    }


def solve_linear_exact(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact rational Gaussian elimination with partial pivoting."""
    m = len(mat)
    aug = [list(mat[i]) + [rhs[i]] for i in range(m)]
    for col in range(m):
        pivot = None
        for r in range(col, m):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix in solve_linear_exact")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        for j in range(col, m + 1):
            aug[col][j] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, m + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][m] for i in range(m)]


def ols_residuals_exact(target: list[Fraction], controls: list[list[Fraction]]) -> list[Fraction]:
    """Exact rational OLS residuals of target on [1, controls...], dropping collinear columns if any."""
    n = len(target)
    cols: list[list[Fraction]] = [[Fraction(1)] * n]
    for c in controls:
        # Try adding column c; skip if exact collinearity makes Z^T Z singular
        cand_cols = cols + [c]
        k = len(cand_cols)
        ztz = [
            [sum(cand_cols[a][i] * cand_cols[b][i] for i in range(n)) for b in range(k)]
            for a in range(k)
        ]
        try:
            solve_linear_exact(ztz, [Fraction(0)] * k)
            cols = cand_cols
        except ValueError:
            continue
    k = len(cols)
    ztz = [
        [sum(cols[a][i] * cols[b][i] for i in range(n)) for b in range(k)]
        for a in range(k)
    ]
    zty = [sum(cols[a][i] * target[i] for i in range(n)) for a in range(k)]
    beta = solve_linear_exact(ztz, zty)
    return [
        target[i] - sum(beta[a] * cols[a][i] for a in range(k))
        for i in range(n)
    ]


def partial_spearman_with_perm(
    xs: list[Fraction],
    ys: list[Fraction],
    controls: list[list[Fraction]],
    b_perms: int = PERMUTATION_B,
    seed: int = PERMUTATION_SEED,
) -> dict[str, Any]:
    """Partial Spearman rank correlation with exact rational rank-residual OLS
    and exact-integer Freedman-Lane residual permutation p-value.
    """
    rx = average_ranks(xs)
    ry = average_ranks(ys)
    rc = [average_ranks(c) for c in controls]
    ex = ols_residuals_exact(rx, rc)
    ey = ols_residuals_exact(ry, rc)
    rho = pearson_decimal(ex, ey)
    # ex and ey have exact zero sum due to intercept column
    ix = _scale_to_exact_ints(ex)
    iy = _scale_to_exact_ints(ey)
    obs_abs = abs(sum(a * b for a, b in zip(ix, iy)))
    if sum(a * a for a in ix) == 0 or sum(b * b for b in iy) == 0:
        p_frac = Fraction(1, 1)
        return {
            "rho": dec_to_str(Decimal(0)),
            "rho_raw": Decimal(0),
            "p_value": frac_record(p_frac),
            "p_frac": p_frac,
            "hits": b_perms,
            "B": b_perms,
            "degenerate": True,
        }
    rng = random.Random(seed)
    perm = list(ix)
    hits = 0
    for _ in range(b_perms):
        rng.shuffle(perm)
        dot = sum(a * b for a, b in zip(perm, iy))
        if abs(dot) >= obs_abs:
            hits += 1
    p_frac = Fraction(hits + 1, b_perms + 1)
    return {
        "rho": dec_to_str(rho),
        "rho_raw": rho,
        "p_value": frac_record(p_frac),
        "p_frac": p_frac,
        "hits": hits,
        "B": b_perms,
        "degenerate": False,
    }


def wilcoxon_signed_rank_exact(diffs: list[Fraction]) -> dict[str, Any]:
    """Exact two-sided Wilcoxon signed-rank test via dynamic programming (zero floats)."""
    nonzero = [d for d in diffs if d != 0]
    m = len(nonzero)
    n_pos = sum(1 for d in nonzero if d > 0)
    n_neg = sum(1 for d in nonzero if d < 0)
    n_zero = len(diffs) - m
    if m == 0:
        return {
            "n_total": len(diffs),
            "n_nonzero": 0,
            "n_pos": 0,
            "n_neg": 0,
            "n_zero": n_zero,
            "w_plus": frac_record(Fraction(0)),
            "w_minus": frac_record(Fraction(0)),
            "w_plus_frac": Fraction(0),
            "w_minus_frac": Fraction(0),
            "p_value": frac_record(Fraction(1, 1)),
            "p_frac": Fraction(1, 1),
        }
    abs_vals = [abs(d) for d in nonzero]
    ranks = average_ranks(abs_vals)
    # Doubled ranks are exact positive integers (since average ranks have denominator 1 or 2)
    doubled = []
    for r in ranks:
        dr = r * 2
        if dr.denominator != 1:
            raise ValueError(f"Expected half-integer average rank, got {r}")
        doubled.append(dr.numerator)
    s_tot = sum(doubled)
    w_plus_2 = sum(dr for dr, d in zip(doubled, nonzero) if d > 0)
    w_minus_2 = s_tot - w_plus_2
    # DP count of subsets summing to s
    dp = [0] * (s_tot + 1)
    dp[0] = 1
    running_max = 0
    for dr in doubled:
        for s in range(running_max, -1, -1):
            c = dp[s]
            if c:
                dp[s + dr] += c
        running_max += dr
    obs_dev = abs(2 * w_plus_2 - s_tot)
    tail = sum(c for s, c in enumerate(dp) if abs(2 * s - s_tot) >= obs_dev)
    p_frac = Fraction(tail, 1 << m)
    w_plus_f = Fraction(w_plus_2, 2)
    w_minus_f = Fraction(w_minus_2, 2)
    return {
        "n_total": len(diffs),
        "n_nonzero": m,
        "n_pos": n_pos,
        "n_neg": n_neg,
        "n_zero": n_zero,
        "w_plus": frac_record(w_plus_f),
        "w_minus": frac_record(w_minus_f),
        "w_plus_frac": w_plus_f,
        "w_minus_frac": w_minus_f,
        "p_value": frac_record(p_frac),
        "p_frac": p_frac,
    }


def compute_cci(growth_by_unit: dict[str, list[Fraction]], unit_ids: list[str]) -> tuple[Fraction, Fraction]:
    """Compute exact (CCI_quad, CCI_pair) on calibration growth trajectories.
    live(t, u) := (g_{u,t} >= 0).
    """
    m = len(unit_ids)
    t_len = len(growth_by_unit[unit_ids[0]])
    n_pairs = m * (m - 1) // 2
    n_ctx_pairs = t_len * (t_len - 1) // 2
    if n_pairs == 0 or n_ctx_pairs == 0:
        return Fraction(0), Fraction(0)
    quad_sum = 0
    crossed_pairs = 0
    for i in range(m):
        ga = growth_by_unit[unit_ids[i]]
        for j in range(i + 1, m):
            gb = growth_by_unit[unit_ids[j]]
            n_ab = 0
            n_ba = 0
            for a, b in zip(ga, gb):
                if a >= 0 and b < 0:
                    n_ab += 1
                elif b >= 0 and a < 0:
                    n_ba += 1
            if n_ab > 0 and n_ba > 0:
                crossed_pairs += 1
                quad_sum += n_ab * n_ba
    cci_quad = Fraction(quad_sum, n_pairs * n_ctx_pairs)
    cci_pair = Fraction(crossed_pairs, n_pairs)
    return cci_quad, cci_pair


def compute_mean_pairwise_corr(growth_by_unit: dict[str, list[Fraction]], unit_ids: list[str]) -> Decimal:
    """Mean pairwise Pearson correlation across all unordered pairs in unit_ids."""
    m = len(unit_ids)
    corrs: list[Decimal] = []
    for i in range(m):
        for j in range(i + 1, m):
            corrs.append(pearson_decimal(growth_by_unit[unit_ids[i]], growth_by_unit[unit_ids[j]]))
    if not corrs:
        return Decimal(0)
    return sum(corrs, Decimal(0)) / Decimal(len(corrs))


def compute_portfolios(
    cal_growth: dict[str, list[Fraction]],
    unit_ids: list[str],
    he_max_weight: Fraction = Fraction(1, 2),
) -> dict[str, dict[str, Fraction]]:
    """Compute exact Fraction portfolio weights strictly from calibration growth."""
    m = len(unit_ids)
    means = {u: mean_frac(cal_growth[u]) for u in unit_ids}
    # Deterministic ranking by descending mean growth, tie-break ascending unit_id
    ranked = sorted(unit_ids, key=lambda u: (-means[u], u))

    # 1. 同 (mono_best_hist)
    w_mono = {u: Fraction(1) if u == ranked[0] else Fraction(0) for u in unit_ids}

    # 2. B_eq (equal-weight)
    w_eq = {u: Fraction(1, m) for u in unit_ids}

    # 3. B_top2 (top-2 historical equal-weight)
    top2 = set(ranked[:2])
    w_top2 = {u: Fraction(1, len(top2)) if u in top2 else Fraction(0) for u in unit_ids}

    # 4. B_invvar (inverse-variance risk parity)
    inv_vars = {u: Fraction(1, 1) / (var_pop_frac(cal_growth[u]) + INVVAR_EPS) for u in unit_ids}
    inv_sum = sum(inv_vars.values(), Fraction(0))
    w_invvar = {u: inv_vars[u] / inv_sum for u in unit_ids}

    # 5. 和 (he_polyphonic: viable crossed-context rescue with heterogeneity floor cap)
    t_len = len(cal_growth[unit_ids[0]])
    scores: dict[str, Fraction] = {}
    for u in unit_ids:
        sc = 1
        gu = cal_growth[u]
        for t in range(t_len):
            if gu[t] >= 0:
                others_failing = sum(1 for v in unit_ids if v != u and cal_growth[v][t] < 0)
                sc += 1 + others_failing
        scores[u] = Fraction(sc, 1)
    s_tot = sum(scores.values(), Fraction(0))
    w_he = {u: scores[u] / s_tot for u in unit_ids}
    # Apply HeterogeneityFloor cap (exact one-pass redistribution when max > he_max_weight)
    max_u = max(unit_ids, key=lambda u: (w_he[u], u))
    if w_he[max_u] > he_max_weight:
        rem_cap = Fraction(1, 1) - he_max_weight
        rem_score_sum = sum(scores[v] for v in unit_ids if v != max_u)
        w_he = {
            u: he_max_weight if u == max_u else rem_cap * scores[u] / rem_score_sum
            for u in unit_ids
        }

    return {
        "mono_best_hist": w_mono,
        "he_polyphonic": w_he,
        "B_eq": w_eq,
        "B_top2": w_top2,
        "B_invvar": w_invvar,
    }


def eval_portfolio_series(
    weights: dict[str, Fraction],
    growth_by_unit: dict[str, list[Fraction]],
    unit_ids: list[str],
) -> list[Fraction]:
    t_len = len(growth_by_unit[unit_ids[0]])
    return [
        sum(weights[u] * growth_by_unit[u][t] for u in unit_ids)
        for t in range(t_len)
    ]


def portfolio_metrics(series: list[Fraction]) -> dict[str, Fraction]:
    t_len = len(series)
    shortfall = sum((max(Fraction(0), -g) for g in series), Fraction(0)) / t_len
    survival = Fraction(sum(1 for g in series if g >= 0), t_len)
    trough = min(series)
    mean_g = mean_frac(series)
    return {
        "shortfall": shortfall,
        "survival": survival,
        "trough": trough,
        "mean_growth": mean_g,
    }


def load_wb_panel(zip_path: Path = WB_ZIP_PATH) -> tuple[list[dict[str, Any]], dict[str, dict[int, Fraction]]]:
    """Load complete 1991..2023 sovereign country panel from frozen WB WDI ZIP."""
    with zipfile.ZipFile(zip_path) as z:
        meta_name = next(n for n in z.namelist() if n.startswith("Metadata_Country") and n.endswith(".csv"))
        api_name = next(n for n in z.namelist() if n.startswith("API_") and n.endswith(".csv"))
        meta: dict[str, tuple[str, str]] = {}
        for row in csv.DictReader(io.StringIO(z.read(meta_name).decode("utf-8-sig"))):
            region = row["Region"].strip()
            if region:
                meta[row["Country Code"].strip()] = (region, row["IncomeGroup"].strip())

        rows = list(csv.reader(io.StringIO(z.read(api_name).decode("utf-8-sig"))))
        header = rows[4]
        yr_idx = {int(header[i]): i for i in range(4, len(header)) if header[i].isdigit()}

        countries: list[dict[str, Any]] = []
        levels: dict[str, dict[int, Fraction]] = {}
        for row in rows[5:]:
            if len(row) < 5:
                continue
            code = row[1].strip()
            if code not in meta:
                continue
            vals: dict[int, Fraction] = {}
            complete = True
            for y in WB_ALL_LEVEL_YEARS:
                raw = row[yr_idx[y]].strip()
                if not raw:
                    complete = False
                    break
                val = Fraction(raw)
                if val <= 0:
                    complete = False
                    break
                vals[y] = val
            if complete:
                reg, inc = meta[code]
                countries.append({
                    "code": code,
                    "name": row[0].strip(),
                    "region": reg,
                    "income_group": inc,
                })
                levels[code] = vals

    countries.sort(key=lambda c: (c["region"], c["income_group"], c["code"]))
    return countries, levels


def build_wb_ensembles(countries: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Deterministic exogenous partition of 168 countries into 42 strictly disjoint 4-country ensembles."""
    if len(countries) != 168:
        raise ValueError(f"Expected 168 eligible sovereign countries, got {len(countries)}")
    w_pool = [countries[i] for i in range(len(countries)) if (i // 4) % 2 == 0]
    x_pool = [countries[i] for i in range(len(countries)) if (i // 4) % 2 == 1]
    ensembles: list[dict[str, Any]] = []
    # 21 within-stratum contiguous blocks
    for k in range(21):
        members = w_pool[4 * k : 4 * k + 4]
        ensembles.append({
            "id": f"W_{k:02d}",
            "stratum_type": "within",
            "members": [m["code"] for m in members],
            "regions": sorted({m["region"] for m in members}),
            "income_groups": sorted({m["income_group"] for m in members}),
        })
    # 21 cross-stratum stride-21 blocks
    for j in range(21):
        members = [x_pool[j], x_pool[j + 21], x_pool[j + 42], x_pool[j + 63]]
        ensembles.append({
            "id": f"X_{j:02d}",
            "stratum_type": "cross",
            "members": [m["code"] for m in members],
            "regions": sorted({m["region"] for m in members}),
            "income_groups": sorted({m["income_group"] for m in members}),
        })
    return ensembles


def run_leg_a(zip_path: Path = WB_ZIP_PATH, b_perms: int = PERMUTATION_B) -> dict[str, Any]:
    countries, levels = load_wb_panel(zip_path)
    ensembles = build_wb_ensembles(countries)

    # Precompute annual growth rates for all 168 countries
    cal_growth_all: dict[str, list[Fraction]] = {}
    test_growth_all: dict[str, list[Fraction]] = {}
    for c in countries:
        code = c["code"]
        lv = levels[code]
        cal_growth_all[code] = [(lv[y] - lv[y - 1]) / lv[y - 1] for y in WB_CAL_YEARS]
        test_growth_all[code] = [(lv[y] - lv[y - 1]) / lv[y - 1] for y in WB_TEST_YEARS]

    # Objective global shared-base shock years (top quartile = 4 of 16 held-out years)
    year_stats: list[dict[str, Any]] = []
    for idx_t, y in enumerate(WB_TEST_YEARS):
        gs = [test_growth_all[c["code"]][idx_t] for c in countries]
        phi = Fraction(sum(1 for g in gs if g < 0), len(countries))
        mean_sf = sum((max(Fraction(0), -g) for g in gs), Fraction(0)) / len(countries)
        year_stats.append({
            "year": y,
            "idx": idx_t,
            "phi_global": phi,
            "mean_global_shortfall": mean_sf,
        })
    ranked_years = sorted(
        year_stats,
        key=lambda d: (-d["phi_global"], -d["mean_global_shortfall"], d["year"]),
    )
    shock_year_set = {d["year"] for d in ranked_years[:4]}
    worst_shock_year = ranked_years[0]["year"]
    worst_shock_idx = ranked_years[0]["idx"]
    shock_indices = [i for i, y in enumerate(WB_TEST_YEARS) if y in shock_year_set]
    normal_indices = [i for i, y in enumerate(WB_TEST_YEARS) if y not in shock_year_set]

    # Score every ensemble
    ens_records: list[dict[str, Any]] = []
    cci_quads: list[Fraction] = []
    cci_pairs: list[Fraction] = []
    b_vars: list[Fraction] = []
    b_fails: list[Fraction] = []
    b_disps: list[Fraction] = []
    b_invcorrs: list[Decimal] = []
    cal_corrs: list[Decimal] = []
    test_corrs: list[Decimal] = []

    delta_d_he_mono: list[Fraction] = []
    delta_s_he_mono: list[Fraction] = []
    delta_m_he_mono: list[Fraction] = []
    delta_g_he_mono: list[Fraction] = []

    sf_by_port: dict[str, list[Fraction]] = {
        k: [] for k in ("mono_best_hist", "he_polyphonic", "B_eq", "B_top2", "B_invvar")
    }
    surv_by_port: dict[str, list[Fraction]] = {
        k: [] for k in ("mono_best_hist", "he_polyphonic", "B_eq", "B_top2", "B_invvar")
    }
    trough_by_port: dict[str, list[Fraction]] = {
        k: [] for k in ("mono_best_hist", "he_polyphonic", "B_eq", "B_top2", "B_invvar")
    }
    joint_collapse_all: list[Fraction] = []
    he_sf_shock: list[Fraction] = []
    he_sf_normal: list[Fraction] = []
    jc_shock: list[Fraction] = []
    jc_normal: list[Fraction] = []
    worst_year_he_contracts = 0
    worst_year_mono_contracts = 0
    worst_year_joint_contracts = 0

    for ens in ensembles:
        uids = ens["members"]
        cal_g = {u: cal_growth_all[u] for u in uids}
        test_g = {u: test_growth_all[u] for u in uids}

        cci_q, cci_p = compute_cci(cal_g, uids)
        pred_var = mean_frac([var_pop_frac(cal_g[u]) for u in uids])
        pred_fail = mean_frac([
            Fraction(sum(1 for g in cal_g[u] if g < 0), len(WB_CAL_YEARS)) for u in uids
        ])
        pred_disp = var_pop_frac([mean_frac(cal_g[u]) for u in uids])
        cal_corr = compute_mean_pairwise_corr(cal_g, uids)
        test_corr = compute_mean_pairwise_corr(test_g, uids)

        ports = compute_portfolios(cal_g, uids, he_max_weight=Fraction(1, 2))
        series_map = {name: eval_portfolio_series(w, test_g, uids) for name, w in ports.items()}
        metrics_map = {name: portfolio_metrics(s) for name, s in series_map.items()}

        s_he = series_map["he_polyphonic"]
        s_mono = series_map["mono_best_hist"]
        m_he = metrics_map["he_polyphonic"]
        m_mono = metrics_map["mono_best_hist"]

        dd = m_mono["shortfall"] - m_he["shortfall"]
        ds = m_he["survival"] - m_mono["survival"]
        dm = m_he["trough"] - m_mono["trough"]
        dg = m_he["mean_growth"] - m_mono["mean_growth"]

        jc = Fraction(
            sum(1 for a, b in zip(s_he, s_mono) if a < 0 and b < 0),
            len(WB_TEST_YEARS),
        )
        sf_sh = sum((max(Fraction(0), -s_he[i]) for i in shock_indices), Fraction(0)) / len(shock_indices)
        sf_no = sum((max(Fraction(0), -s_he[i]) for i in normal_indices), Fraction(0)) / len(normal_indices)
        jc_sh = Fraction(
            sum(1 for i in shock_indices if s_he[i] < 0 and s_mono[i] < 0),
            len(shock_indices),
        )
        jc_no = Fraction(
            sum(1 for i in normal_indices if s_he[i] < 0 and s_mono[i] < 0),
            len(normal_indices),
        )

        if s_he[worst_shock_idx] < 0:
            worst_year_he_contracts += 1
        if s_mono[worst_shock_idx] < 0:
            worst_year_mono_contracts += 1
        if s_he[worst_shock_idx] < 0 and s_mono[worst_shock_idx] < 0:
            worst_year_joint_contracts += 1

        cci_quads.append(cci_q)
        cci_pairs.append(cci_p)
        b_vars.append(pred_var)
        b_fails.append(pred_fail)
        b_disps.append(pred_disp)
        cal_corrs.append(cal_corr)
        b_invcorrs.append(Decimal(1) - cal_corr)
        test_corrs.append(test_corr)

        delta_d_he_mono.append(dd)
        delta_s_he_mono.append(ds)
        delta_m_he_mono.append(dm)
        delta_g_he_mono.append(dg)
        joint_collapse_all.append(jc)
        he_sf_shock.append(sf_sh)
        he_sf_normal.append(sf_no)
        jc_shock.append(jc_sh)
        jc_normal.append(jc_no)

        for name in sf_by_port:
            sf_by_port[name].append(metrics_map[name]["shortfall"])
            surv_by_port[name].append(metrics_map[name]["survival"])
            trough_by_port[name].append(metrics_map[name]["trough"])

        ens_records.append({
            "id": ens["id"],
            "stratum_type": ens["stratum_type"],
            "members": uids,
            "mono_choice": next(u for u, w in ports["mono_best_hist"].items() if w == 1),
            "he_weights": {u: frac_record(w) for u, w in ports["he_polyphonic"].items()},
            "CCI_quad": frac_record(cci_q),
            "CCI_pair": frac_record(cci_p),
            "B_pred_var": frac_record(pred_var),
            "B_pred_fail": frac_record(pred_fail),
            "B_pred_disp": frac_record(pred_disp),
            "cal_mean_corr": dec_to_str(cal_corr),
            "test_mean_corr": dec_to_str(test_corr),
            "delta_D_he_vs_mono": frac_record(dd),
            "delta_S_he_vs_mono": frac_record(ds),
            "delta_M_he_vs_mono": frac_record(dm),
            "delta_mean_growth_he_vs_mono": frac_record(dg),
            "joint_collapse_test": frac_record(jc),
            "he_shortfall_shock": frac_record(sf_sh),
            "he_shortfall_normal": frac_record(sf_no),
            "portfolios": {
                name: {k: frac_record(v) for k, v in metrics_map[name].items()}
                for name in metrics_map
            },
        })

    # Gate G0
    distinct_cci = len(set(cci_quads))
    n_mono_shortfall_pos = sum(1 for x in sf_by_port["mono_best_hist"] if x > 0)
    g0_pass = (len(ensembles) == 42) and (distinct_cci >= 10) and (n_mono_shortfall_pos >= 20)

    # H1 tests
    h1a = spearman_with_perm(cci_quads, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED)
    h1b = partial_spearman_with_perm(
        cci_quads, delta_d_he_mono, [b_vars, b_fails], b_perms=b_perms, seed=PERMUTATION_SEED + 1
    )
    h1c_wilcoxon = wilcoxon_signed_rank_exact(delta_d_he_mono)

    # Rival predictor Spearman comparisons on delta_D
    pred_cci_pair = spearman_with_perm(cci_pairs, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 2)
    pred_var_sp = spearman_with_perm(b_vars, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 3)
    pred_fail_sp = spearman_with_perm(b_fails, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 4)
    pred_disp_sp = spearman_with_perm(b_disps, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 5)
    pred_invcorr_sp = spearman_with_perm(b_invcorrs, delta_d_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 6)

    # Within-stratum vs cross-stratum diagnostic checks
    w_idx = [i for i, e in enumerate(ensembles) if e["stratum_type"] == "within"]
    x_idx = [i for i, e in enumerate(ensembles) if e["stratum_type"] == "cross"]
    h1_within_sp = spearman_with_perm(
        [cci_quads[i] for i in w_idx],
        [delta_d_he_mono[i] for i in w_idx],
        b_perms=b_perms,
        seed=PERMUTATION_SEED + 7,
    )
    h1_cross_sp = spearman_with_perm(
        [cci_quads[i] for i in x_idx],
        [delta_d_he_mono[i] for i in x_idx],
        b_perms=b_perms,
        seed=PERMUTATION_SEED + 8,
    )
    stratum_ind = [Fraction(1) if e["stratum_type"] == "cross" else Fraction(0) for e in ensembles]
    h1_partial_with_stratum = partial_spearman_with_perm(
        cci_quads,
        delta_d_he_mono,
        [b_vars, b_fails, stratum_ind],
        b_perms=b_perms,
        seed=PERMUTATION_SEED + 9,
    )

    # Secondary H1 outcomes
    h1_sec_surv = spearman_with_perm(cci_quads, delta_s_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 10)
    h1_sec_trough = spearman_with_perm(cci_quads, delta_m_he_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 11)
    # Also test CCI_quad against B_eq vs mono_best_hist advantage
    delta_d_eq_mono = [m - e for m, e in zip(sf_by_port["mono_best_hist"], sf_by_port["B_eq"])]
    h1_sec_eq_vs_mono = spearman_with_perm(cci_quads, delta_d_eq_mono, b_perms=b_perms, seed=PERMUTATION_SEED + 12)

    # Portfolio head-to-head paired Wilcoxon comparisons (positive diff => he_polyphonic has LOWER shortfall)
    port_h2h = {}
    for rival in ("mono_best_hist", "B_eq", "B_top2", "B_invvar"):
        diffs = [r - h for r, h in zip(sf_by_port[rival], sf_by_port["he_polyphonic"])]
        w_res = wilcoxon_signed_rank_exact(diffs)
        port_h2h[f"he_vs_{rival}"] = {
            "mean_shortfall_reduction": frac_record(mean_frac(diffs)),
            "median_shortfall_reduction": frac_record(median_frac(diffs)),
            "he_strictly_better_count": w_res["n_pos"],
            "rival_strictly_better_count": w_res["n_neg"],
            "ties": w_res["n_zero"],
            "wilcoxon_p": w_res["p_value"],
            "w_plus": w_res["w_plus"],
            "w_minus": w_res["w_minus"],
        }

    # H2 tests
    h2a_1 = spearman_with_perm(test_corrs, sf_by_port["he_polyphonic"], b_perms=b_perms, seed=PERMUTATION_SEED + 20)
    h2a_2 = spearman_with_perm(test_corrs, joint_collapse_all, b_perms=b_perms, seed=PERMUTATION_SEED + 21)
    h2a_causal_sf = spearman_with_perm(cal_corrs, sf_by_port["he_polyphonic"], b_perms=b_perms, seed=PERMUTATION_SEED + 22)
    h2a_causal_jc = spearman_with_perm(cal_corrs, joint_collapse_all, b_perms=b_perms, seed=PERMUTATION_SEED + 23)

    sf_shock_diffs = [sh - no for sh, no in zip(he_sf_shock, he_sf_normal)]
    jc_shock_diffs = [sh - no for sh, no in zip(jc_shock, jc_normal)]
    h2b_1 = wilcoxon_signed_rank_exact(sf_shock_diffs)
    h2b_2 = wilcoxon_signed_rank_exact(jc_shock_diffs)
    h2b_3_pass = worst_year_he_contracts >= 21

    # Evaluate exact pre-registered gates
    h1a_pass = (h1a["rho_raw"] > 0) and (h1a["p_frac"] < ALPHA)
    h1b_pass = (h1b["rho_raw"] > 0) and (h1b["p_frac"] < ALPHA)
    h1c_pass = (
        (h1c_wilcoxon["w_plus_frac"] > h1c_wilcoxon["w_minus_frac"])
        and (h1c_wilcoxon["p_frac"] < ALPHA)
        and (median_frac(delta_d_he_mono) > 0)
    )
    h1_pred_beat_pass = (h1a["rho_raw"] > pred_var_sp["rho_raw"]) and (h1a["rho_raw"] > pred_disp_sp["rho_raw"])

    if h1a_pass and h1b_pass and h1c_pass and h1_pred_beat_pass:
        h1_verdict = "PASS"
    elif (not h1a_pass) and (not h1b_pass):
        h1_verdict = "DEFEATED"
    else:
        h1_verdict = "MIXED"

    h2a_1_pass = (h2a_1["rho_raw"] > 0) and (h2a_1["p_frac"] < ALPHA)
    h2a_2_pass = (h2a_2["rho_raw"] > 0) and (h2a_2["p_frac"] < ALPHA)
    h2b_1_pass = (h2b_1["w_plus_frac"] > h2b_1["w_minus_frac"]) and (h2b_1["p_frac"] < ALPHA)
    h2b_2_pass = (h2b_2["w_plus_frac"] > h2b_2["w_minus_frac"]) and (h2b_2["p_frac"] < ALPHA)

    if h2a_1_pass and h2a_2_pass and h2b_1_pass and h2b_2_pass and h2b_3_pass:
        h2_verdict = "PASS"
    elif ((not h2a_1_pass) and (not h2a_2_pass)) and ((not h2b_1_pass) or (not h2b_3_pass)):
        h2_verdict = "DEFEATED"
    else:
        h2_verdict = "MIXED"

    if not g0_pass:
        overall_verdict = "DEFEATED_DEGENERATE" if distinct_cci < 10 else "UNDERPOWERED"
    elif h1_verdict == "PASS" and h2_verdict == "PASS":
        overall_verdict = "PASS"
    elif h1_verdict == "DEFEATED" and h2_verdict == "DEFEATED":
        overall_verdict = "DEFEATED"
    else:
        overall_verdict = "MIXED"

    def _strip_raw(d: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in d.items() if k not in ("rho_raw", "p_frac", "w_plus_frac", "w_minus_frac")}

    return {
        "substrate": "World Bank WDI SL.GDP.PCAP.EM.KD (168 sovereign countries, 1991-2023)",
        "calibration_transitions": f"{WB_CAL_YEARS[0]}-{WB_CAL_YEARS[-1]} ({len(WB_CAL_YEARS)} transitions)",
        "boundary_excluded": "2006->2007",
        "test_transitions": f"{WB_TEST_YEARS[0]}-{WB_TEST_YEARS[-1]} ({len(WB_TEST_YEARS)} transitions)",
        "n_countries": len(countries),
        "n_ensembles": len(ensembles),
        "gate_g0": {
            "pass": g0_pass,
            "n_ensembles": len(ensembles),
            "distinct_cci_quad": distinct_cci,
            "n_mono_shortfall_pos": n_mono_shortfall_pos,
        },
        "global_year_shock_profile": [
            {
                "year": d["year"],
                "phi_global": frac_record(d["phi_global"]),
                "mean_global_shortfall": frac_record(d["mean_global_shortfall"]),
                "is_top_quartile_shock": d["year"] in shock_year_set,
            }
            for d in year_stats
        ],
        "shock_years_top_quartile": sorted(shock_year_set),
        "worst_shock_year": worst_shock_year,
        "portfolio_summary": {
            name: {
                "mean_shortfall": frac_record(mean_frac(sf_by_port[name])),
                "median_shortfall": frac_record(median_frac(sf_by_port[name])),
                "mean_survival": frac_record(mean_frac(surv_by_port[name])),
                "mean_trough": frac_record(mean_frac(trough_by_port[name])),
            }
            for name in sf_by_port
        },
        "h1_crossed_context": {
            "verdict": h1_verdict,
            "h1a_raw_spearman_cci_quad_vs_delta_D": {**_strip_raw(h1a), "pass": h1a_pass},
            "h1b_partial_spearman_ctrl_var_fail": {**_strip_raw(h1b), "pass": h1b_pass},
            "h1c_he_beats_mono_wilcoxon": {
                **_strip_raw(h1c_wilcoxon),
                "mean_delta_D": frac_record(mean_frac(delta_d_he_mono)),
                "median_delta_D": frac_record(median_frac(delta_d_he_mono)),
                "pass": h1c_pass,
            },
            "h1_pred_beat_var_and_disp": h1_pred_beat_pass,
            "rival_predictors_vs_delta_D": {
                "CCI_pair": _strip_raw(pred_cci_pair),
                "B_pred_var": _strip_raw(pred_var_sp),
                "B_pred_fail": _strip_raw(pred_fail_sp),
                "B_pred_disp": _strip_raw(pred_disp_sp),
                "B_pred_invcorr": _strip_raw(pred_invcorr_sp),
            },
            "portfolio_head_to_head": port_h2h,
            "diagnostics": {
                "within_stratum_only_spearman": _strip_raw(h1_within_sp),
                "cross_stratum_only_spearman": _strip_raw(h1_cross_sp),
                "partial_ctrl_var_fail_stratum": _strip_raw(h1_partial_with_stratum),
                "secondary_delta_survival_spearman": _strip_raw(h1_sec_surv),
                "secondary_delta_trough_spearman": _strip_raw(h1_sec_trough),
                "secondary_cci_vs_Beq_minus_mono": _strip_raw(h1_sec_eq_vs_mono),
                "mean_growth_tradeoff_he_minus_mono": frac_record(mean_frac(delta_g_he_mono)),
                "median_growth_tradeoff_he_minus_mono": frac_record(median_frac(delta_g_he_mono)),
            },
        },
        "h2_collapse_wall": {
            "verdict": h2_verdict,
            "h2a_1_corr_vs_he_shortfall": {**_strip_raw(h2a_1), "pass": h2a_1_pass},
            "h2a_2_corr_vs_joint_collapse": {**_strip_raw(h2a_2), "pass": h2a_2_pass},
            "h2a_causal_cal_corr_diagnostics": {
                "cal_corr_vs_he_shortfall": _strip_raw(h2a_causal_sf),
                "cal_corr_vs_joint_collapse": _strip_raw(h2a_causal_jc),
            },
            "h2b_1_shock_vs_normal_he_shortfall": {
                **_strip_raw(h2b_1),
                "mean_he_shortfall_shock": frac_record(mean_frac(he_sf_shock)),
                "mean_he_shortfall_normal": frac_record(mean_frac(he_sf_normal)),
                "pass": h2b_1_pass,
            },
            "h2b_2_shock_vs_normal_joint_collapse": {
                **_strip_raw(h2b_2),
                "mean_joint_collapse_shock": frac_record(mean_frac(jc_shock)),
                "mean_joint_collapse_normal": frac_record(mean_frac(jc_normal)),
                "pass": h2b_2_pass,
            },
            "h2b_3_worst_shock_year_collapse": {
                "worst_shock_year": worst_shock_year,
                "he_contracting_ensembles": worst_year_he_contracts,
                "mono_contracting_ensembles": worst_year_mono_contracts,
                "joint_contracting_ensembles": worst_year_joint_contracts,
                "total_ensembles": len(ensembles),
                "he_contract_fraction": frac_record(Fraction(worst_year_he_contracts, len(ensembles))),
                "pass": h2b_3_pass,
            },
        },
        "overall_verdict": overall_verdict,
        "ensembles": ens_records,
    }


def run_leg_b_ebs(csv_path: Path = EBS_CSV_PATH, b_perms: int = PERMUTATION_B) -> dict[str, Any]:
    """Secondary non-gating ecological companion on eligible NOAA EBS crab stocks (val > 0 across all 16 survey years)."""
    by_stock: dict[str, dict[int, Fraction]] = {}
    with csv_path.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["survey_available"].strip().lower() != "true":
                continue
            sid = row["stock_id"].strip()
            yr = int(row["year"].strip())
            male = Fraction(row["survey_mature_male_t"].strip())
            female = Fraction(row["survey_mature_female_t"].strip())
            by_stock.setdefault(sid, {})[yr] = male + female
    cal_level_years = list(range(2010, 2018))  # 2010..2017 -> 7 transitions
    test_level_years = [2018, 2019, 2021, 2022, 2023, 2024, 2025, 2026]  # 7 transitions
    all_req_years = cal_level_years + test_level_years
    stocks = sorted(
        s for s, lv in by_stock.items()
        if all(y in lv and lv[y] > 0 for y in all_req_years)
    )
    excluded_stocks = sorted(set(by_stock.keys()) - set(stocks))

    cal_g: dict[str, list[Fraction]] = {}
    test_g: dict[str, list[Fraction]] = {}
    for s in stocks:
        lv = by_stock[s]
        cal_g[s] = [
            (lv[cal_level_years[i]] - lv[cal_level_years[i - 1]]) / lv[cal_level_years[i - 1]]
            for i in range(1, len(cal_level_years))
        ]
        test_g[s] = [
            (lv[test_level_years[i]] - lv[test_level_years[i - 1]]) / lv[test_level_years[i - 1]]
            for i in range(1, len(test_level_years))
        ]

    pairs = []
    cci_qs: list[Fraction] = []
    delta_ds: list[Fraction] = []
    test_corrs: list[Decimal] = []
    he_sfs: list[Fraction] = []
    jcs: list[Fraction] = []
    for i in range(len(stocks)):
        for j in range(i + 1, len(stocks)):
            uids = [stocks[i], stocks[j]]
            cg = {u: cal_g[u] for u in uids}
            tg = {u: test_g[u] for u in uids}
            cci_q, cci_p = compute_cci(cg, uids)
            ports = compute_portfolios(cg, uids, he_max_weight=Fraction(3, 4))
            s_he = eval_portfolio_series(ports["he_polyphonic"], tg, uids)
            s_mono = eval_portfolio_series(ports["mono_best_hist"], tg, uids)
            s_eq = eval_portfolio_series(ports["B_eq"], tg, uids)
            m_he = portfolio_metrics(s_he)
            m_mono = portfolio_metrics(s_mono)
            m_eq = portfolio_metrics(s_eq)
            dd = m_mono["shortfall"] - m_he["shortfall"]
            tc = compute_mean_pairwise_corr(tg, uids)
            jc = Fraction(sum(1 for a, b in zip(s_he, s_mono) if a < 0 and b < 0), len(s_he))
            cci_qs.append(cci_q)
            delta_ds.append(dd)
            test_corrs.append(tc)
            he_sfs.append(m_he["shortfall"])
            jcs.append(jc)
            pairs.append({
                "pair": uids,
                "mono_choice": next(u for u, w in ports["mono_best_hist"].items() if w == 1),
                "CCI_quad": frac_record(cci_q),
                "CCI_pair": frac_record(cci_p),
                "test_corr": dec_to_str(tc),
                "mono_shortfall": frac_record(m_mono["shortfall"]),
                "he_shortfall": frac_record(m_he["shortfall"]),
                "B_eq_shortfall": frac_record(m_eq["shortfall"]),
                "delta_D_he_vs_mono": frac_record(dd),
                "joint_collapse_test": frac_record(jc),
            })

    sp_h1 = spearman_with_perm(cci_qs, delta_ds, b_perms=b_perms, seed=PERMUTATION_SEED + 100)
    sp_h2_sf = spearman_with_perm(test_corrs, he_sfs, b_perms=b_perms, seed=PERMUTATION_SEED + 101)
    sp_h2_jc = spearman_with_perm(test_corrs, jcs, b_perms=b_perms, seed=PERMUTATION_SEED + 102)
    # Heatwave transitions 2018->2019 (idx 0) and 2019->2021 (idx 1)
    heatwave_he_contracts = 0
    for p in pairs:
        uids = p["pair"]
        ports = compute_portfolios({u: cal_g[u] for u in uids}, uids, he_max_weight=Fraction(3, 4))
        s_he = eval_portfolio_series(ports["he_polyphonic"], {u: test_g[u] for u in uids}, uids)
        if s_he[0] < 0 or s_he[1] < 0:
            heatwave_he_contracts += 1

    def _strip(d: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in d.items() if k not in ("rho_raw", "p_frac")}

    return {
        "standing": "NON_GATING_SECONDARY_ECOLOGICAL",
        "substrate": "NOAA EBS Crab SAFE eligible stocks mature biomass (2010-2026, excl. 2020, val > 0)",
        "n_stocks": len(stocks),
        "eligible_stocks": stocks,
        "excluded_zero_biomass_stocks": excluded_stocks,
        "n_pairs": len(pairs),
        "cal_transitions": "2011-2017 (7 transitions)",
        "test_transitions": "2018->2019, 2019->2021, 2021->2022..2025->2026 (7 transitions)",
        "h1_cci_quad_vs_delta_D": _strip(sp_h1),
        "h2_test_corr_vs_he_shortfall": _strip(sp_h2_sf),
        "h2_test_corr_vs_joint_collapse": _strip(sp_h2_jc),
        "mean_delta_D_he_vs_mono": frac_record(mean_frac(delta_ds)),
        "heatwave_2018_2021_he_contracting_pairs": f"{heatwave_he_contracts}/{len(pairs)}",
        "pairs": pairs,
    }


def build_freeze_spec() -> dict[str, Any]:
    files = {
        "PROTOCOL.md": PROTOCOL_PATH,
        "analyze.py": ANALYZE_PATH,
        "wb_SL_GDP_PCAP_EM_KD_raw.zip": WB_ZIP_PATH,
        "ebs_crab_safe_2010_2026.csv": EBS_CSV_PATH,
    }
    locked = {}
    for label, p in files.items():
        locked[label] = {
            "repo_relative_path": str(p.relative_to(REPO_ROOT)),
            "sha256": sha256_file(p),
            "bytes": p.stat().st_size,
        }
    return {
        "benchmark_id": "CCH-V1",
        "permutation_seed": PERMUTATION_SEED,
        "permutation_B": PERMUTATION_B,
        "alpha": f"{ALPHA.numerator}/{ALPHA.denominator}",
        "invvar_eps": f"{INVVAR_EPS.numerator}/{INVVAR_EPS.denominator}",
        "wb_cal_years": WB_CAL_YEARS,
        "wb_test_years": WB_TEST_YEARS,
        "locked_files": locked,
    }


def verify_freeze_spec(freeze_path: Path = FREEZE_SPEC_PATH) -> list[str]:
    if not freeze_path.exists():
        return [f"Missing freeze spec: {freeze_path}"]
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    errors: list[str] = []
    for label, entry in spec.get("locked_files", {}).items():
        p = REPO_ROOT / entry["repo_relative_path"]
        if not p.exists():
            errors.append(f"Missing locked file {label}: {p}")
            continue
        actual = sha256_file(p)
        if actual != entry["sha256"]:
            errors.append(f"SHA-256 mismatch for {label}: expected {entry['sha256']}, got {actual}")
    return errors


def build_full_report(b_perms: int = PERMUTATION_B) -> dict[str, Any]:
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
    return {
        "benchmark_id": "CCH-V1",
        "freeze_spec_sha256": sha256_file(FREEZE_SPEC_PATH),
        "locked_files": spec["locked_files"],
        "permutation_seed": PERMUTATION_SEED,
        "permutation_B": b_perms,
        "leg_a_primary": run_leg_a(WB_ZIP_PATH, b_perms=b_perms),
        "leg_b_secondary_ecological": run_leg_b_ebs(EBS_CSV_PATH, b_perms=b_perms),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="CCH-V1 preregistered crossed-context harmony benchmark")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--freeze", action="store_true", help="Write FREEZE-SPEC.json before scoring")
    group.add_argument("--score", action="store_true", help="Verify freeze SHA-256 locks and write RESULTS.json")
    group.add_argument("--check", action="store_true", help="Verify freeze locks and deterministic replay against RESULTS.json")
    group.add_argument("--schema-only", action="store_true", help="Verify data loading & partition shape without scoring")
    args = parser.parse_args(argv)

    if args.schema_only:
        countries, _ = load_wb_panel(WB_ZIP_PATH)
        ensembles = build_wb_ensembles(countries)
        all_members = [u for e in ensembles for u in e["members"]]
        if len(all_members) != 168 or len(set(all_members)) != 168:
            print("ERROR: ensemble partition is not disjoint 168", file=sys.stderr)
            return 1
        print(f"SCHEMA OK: {len(countries)} countries -> {len(ensembles)} disjoint 4-country ensembles (21 within, 21 cross)")
        return 0

    if args.freeze:
        spec = build_freeze_spec()
        FREEZE_SPEC_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {FREEZE_SPEC_PATH.relative_to(REPO_ROOT)}")
        for k, v in spec["locked_files"].items():
            print(f"  {k}: {v['sha256']} ({v['bytes']} bytes)")
        return 0

    errors = verify_freeze_spec(FREEZE_SPEC_PATH)
    if errors:
        for e in errors:
            print(f"FREEZE ERROR: {e}", file=sys.stderr)
        return 1

    report = build_full_report(b_perms=PERMUTATION_B)
    if args.score:
        RESULTS_JSON_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        leg_a = report["leg_a_primary"]
        print(f"Wrote {RESULTS_JSON_PATH.relative_to(REPO_ROOT)}")
        print(f"Overall Verdict: {leg_a['overall_verdict']} (H1={leg_a['h1_crossed_context']['verdict']}, H2={leg_a['h2_collapse_wall']['verdict']})")
        return 0

    if args.check:
        if not RESULTS_JSON_PATH.exists():
            print(f"ERROR: {RESULTS_JSON_PATH} not found", file=sys.stderr)
            return 1
        existing = json.loads(RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        if existing != report:
            print("ERROR: Deterministic replay mismatch against RESULTS.json", file=sys.stderr)
            return 1
        print("CHECK OK: freeze SHA-256 locks and deterministic replay match RESULTS.json verbatim.")
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
