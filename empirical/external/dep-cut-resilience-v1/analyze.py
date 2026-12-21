"""Score the frozen hypotheses on data/snapshot.json and write RESULTS.json/.md."""

from __future__ import annotations

import json
import math
import random
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from freeze import verify  # noqa: E402

SEED = 20261221
PERMUTATIONS = 100_000
ALPHA = 0.05
MIN_ROOTS = 30
MIN_POSITIVE = 15
BASELINES = ("B1_direct", "B2_transitive", "B3_max_fanout")
CONTROLS = ("B2_transitive", "crate_size", "age_days", "activity_prior_365d")


def ranks(xs):
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    out = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg = (i + j) / 2 + 1
        for k in range(i, j + 1):
            out[order[k]] = avg
        i = j + 1
    return out


def pearson(x, y):
    n = len(x)
    mx, my = sum(x) / n, sum(y) / n
    sxy = sum((a - mx) * (b - my) for a, b in zip(x, y))
    sxx = sum((a - mx) ** 2 for a in x)
    syy = sum((b - my) ** 2 for b in y)
    if sxx <= 1e-12 or syy <= 1e-12:
        return 0.0
    return sxy / math.sqrt(sxx * syy)


def spearman(x, y):
    return pearson(ranks(x), ranks(y))


def _solve(a, b):
    n = len(a)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(m[r][c]))
        if abs(m[p][c]) < 1e-12:
            return None
        m[c], m[p] = m[p], m[c]
        for r in range(n):
            if r != c:
                f = m[r][c] / m[c][c]
                for k in range(c, n + 1):
                    m[r][k] -= f * m[c][k]
    return [m[i][n] / m[i][i] for i in range(n)]


def residuals(y, cols):
    """OLS residuals of y on an intercept plus cols. Drops a column if singular."""
    cols = [c for c in cols if max(c) - min(c) > 1e-12]
    while True:
        x = [[1.0] + [c[i] for c in cols] for i in range(len(y))]
        xtx = [[sum(r[a] * r[b] for r in x) for b in range(len(x[0]))] for a in range(len(x[0]))]
        xty = [sum(r[a] * yy for r, yy in zip(x, y)) for a in range(len(x[0]))]
        beta = _solve(xtx, xty)
        if beta is not None or not cols:
            break
        cols = cols[:-1]
    if beta is None:
        mean = sum(y) / len(y)
        return [v - mean for v in y]
    return [yy - sum(b * v for b, v in zip(beta, r)) for r, yy in zip(x, y)]


def partial_test(h, y, controls, label):
    rh, ry = ranks(h), ranks(y)
    rc = [ranks(c) for c in controls]
    eh, ey = residuals(rh, rc), residuals(ry, rc)
    rho = pearson(eh, ey)
    rng = random.Random(SEED)
    hits = 0
    perm = eh[:]
    for _ in range(PERMUTATIONS):
        rng.shuffle(perm)
        if abs(pearson(perm, ey)) >= abs(rho) - 1e-12:
            hits += 1
    p = Fraction(hits + 1, PERMUTATIONS + 1)
    return {"predictor": label, "partial_spearman": round(rho, 6), "permutation_p": str(p),
            "permutation_p_float": float(p), "permutations": PERMUTATIONS, "seed": SEED,
            "degenerate": max(h) == min(h)}


def mann_whitney_greater(a, b):
    """One-sided permutation test that values in a tend to exceed values in b."""
    if not a or not b:
        return None
    pooled = a + b
    r = ranks(pooled)
    stat = sum(r[: len(a)])
    rng = random.Random(SEED)
    idx = list(range(len(pooled)))
    hits = 0
    for _ in range(PERMUTATIONS):
        rng.shuffle(idx)
        if sum(r[i] for i in idx[: len(a)]) >= stat - 1e-9:
            hits += 1
    p = Fraction(hits + 1, PERMUTATIONS + 1)
    return {"n_rigid": len(a), "n_other": len(b), "rank_sum_rigid": stat,
            "median_lag_rigid": sorted(a)[len(a) // 2], "median_lag_other": sorted(b)[len(b) // 2],
            "permutation_p_one_sided": str(p), "p_float": float(p)}


def score(snapshot):
    roots = [r["name"] for r in snapshot["sample"]]
    by = defaultdict(list)
    for e in snapshot["events"]:
        by[e["root"]].append(e)
    rows = []
    for r in snapshot["sample"]:
        ev = by[r["name"]]
        rows.append({
            "name": r["name"], **{k: r["predictors"][k] for k in (*BASELINES, "H_rigid_cut", "H2_extra_constraints")},
            **r["controls"],
            "Y_exposure_days": round(sum(e["lag_days"] for e in ev), 6),
            "Y2_events": len(ev),
            "Y_noninfo_days": round(sum(e["lag_days"] for e in ev if not e["informational"]), 6),
            "censored_events": sum(1 for e in ev if e["censored"]),
        })
    n = len(rows)
    y = [r["Y_exposure_days"] for r in rows]
    positive = sum(1 for v in y if v > 0)
    col = lambda k: [float(r[k]) for r in rows]  # noqa: E731
    controls = [col(k) for k in CONTROLS]
    out = {"n_roots": n, "roots_positive_Y": positive, "events": len(snapshot["events"]),
           "advisory_groups_in_window": len(snapshot["advisory_groups"]), "rows": rows}
    g0 = n >= MIN_ROOTS and positive >= MIN_POSITIVE
    out["G0_data_adequacy"] = {"pass": g0, "rule": f"n_roots >= {MIN_ROOTS} and roots with Y>0 >= {MIN_POSITIVE}"}
    raw = {k: round(spearman(col(k), y), 6) for k in (*BASELINES, "H_rigid_cut", "H2_extra_constraints")}
    out["raw_spearman_vs_Y"] = raw
    out["H_distribution"] = {"zero": sum(1 for r in rows if r["H_rigid_cut"] == 0),
                             "nonzero": sum(1 for r in rows if r["H_rigid_cut"] > 0),
                             "max": max((r["H_rigid_cut"] for r in rows), default=0)}
    if not g0:
        out["verdict"] = "UNDERPOWERED"
        return out
    g1 = partial_test(col("H_rigid_cut"), y, controls, "H_rigid_cut")
    out["G1_partial"] = {**g1, "pass": g1["partial_spearman"] > 0 and g1["permutation_p_float"] < ALPHA}
    best = max(raw[k] for k in BASELINES)
    out["G2_beats_naive"] = {"pass": raw["H_rigid_cut"] > best, "H": raw["H_rigid_cut"], "best_baseline": best}
    if g1["degenerate"]:
        out["verdict"] = "DEFEATED_DEGENERATE"
    elif out["G1_partial"]["pass"] and out["G2_beats_naive"]["pass"]:
        out["verdict"] = "PASS"
    else:
        out["verdict"] = "DEFEATED"
    sec = {}
    s = partial_test(col("H2_extra_constraints"), y, controls, "H2_extra_constraints")
    sec["H2_partial"] = s
    yn = [r["Y_noninfo_days"] for r in rows]
    sec["H_partial_noninformational"] = partial_test(col("H_rigid_cut"), yn, controls, "H_rigid_cut")
    sec["H_partial_event_count"] = partial_test(col("H_rigid_cut"), [float(r["Y2_events"]) for r in rows],
                                                controls, "H_rigid_cut")
    lags_rigid = [e["lag_days"] for e in snapshot["events"] if e["rigid_into_affected"]]
    lags_other = [e["lag_days"] for e in snapshot["events"] if not e["rigid_into_affected"]]
    sec["event_level_rigid_vs_other"] = mann_whitney_greater(lags_rigid, lags_other)
    sec["events_absorbed_same_instant"] = sum(1 for e in snapshot["events"] if e["lag_days"] == 0)
    sec["events_censored"] = sum(1 for e in snapshot["events"] if e["censored"])
    out["secondary_diagnostic"] = sec
    return out


def render(res, spec):
    lines = ["# dep-cut-resilience-v1 results", "",
             f"Frozen {spec['frozen_utc']} ({spec['registration_kind']}). Scored once by `analyze.py`.", "",
             f"**Verdict: `{res['verdict']}`**", "",
             f"- Roots: {res['n_roots']}; roots with positive exposure-days: {res['roots_positive_Y']}; "
             f"exposure events: {res['events']}; advisory groups in window: {res['advisory_groups_in_window']}.",
             f"- G0 data adequacy: {'PASS' if res['G0_data_adequacy']['pass'] else 'FAIL'} ({res['G0_data_adequacy']['rule']}).",
             f"- H distribution: {res['H_distribution']}."]
    if "G1_partial" in res:
        g1, g2 = res["G1_partial"], res["G2_beats_naive"]
        lines += [f"- G1 partial Spearman(H, Y | {', '.join(CONTROLS)}) = {g1['partial_spearman']}, "
                  f"permutation p = {g1['permutation_p']} ≈ {g1['permutation_p_float']:.5f} → "
                  f"{'PASS' if g1['pass'] else 'DEFEATED'}.",
                  f"- G2 raw Spearman H = {g2['H']} vs best naive baseline = {g2['best_baseline']} → "
                  f"{'PASS' if g2['pass'] else 'DEFEATED'}."]
    lines += ["", "## Raw Spearman with exposure-days", "", "| predictor | rho |", "|---|---|"]
    lines += [f"| {k} | {v} |" for k, v in res["raw_spearman_vs_Y"].items()]
    if "secondary_diagnostic" in res:
        lines += ["", "## Secondary (diagnostic only, no verdict weight)", "", "```json",
                  json.dumps(res["secondary_diagnostic"], indent=1), "```"]
    lines += ["", "## Per-root rows", "", "```json", json.dumps(res["rows"], indent=1), "```", ""]
    return "\n".join(lines)


def main():
    spec = verify()
    snapshot = json.loads((HERE / "data" / "snapshot.json").read_text(encoding="utf-8"))
    res = score(snapshot)
    res["freeze_spec_sha256"] = spec["file_sha256"]
    (HERE / "RESULTS.json").write_text(json.dumps(res, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render(res, spec), encoding="utf-8")
    print(res["verdict"])


if __name__ == "__main__":
    main()
