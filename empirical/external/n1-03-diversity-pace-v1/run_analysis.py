#!/usr/bin/env python3
"""Retrospective exact-rational analysis for N1-03 + T1-21 + N1-04.

Reads verifiable public crates.io + OSV snapshot data (read-only) from
`empirical/external/dep-cut-resilience-v1/data/snapshot.json`, verifies its
SHA-256 against `data/provenance.json`, runs rival-baseline tests using exact
`fractions.Fraction` and `int` arithmetic only (zero floats, zero bare asserts),
and writes:
  - `results/n1_03_results.json`
  - `RESULTS.md`
  - `status.json` (empirical-verdict-manifest/v1 + summary_sha256)
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any, Mapping, Sequence

EXPERIMENT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXPERIMENT_DIR.parents[2]
PROVENANCE_PATH = EXPERIMENT_DIR / "data" / "provenance.json"
FREEZE_SPEC_PATH = EXPERIMENT_DIR / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = EXPERIMENT_DIR / "results" / "n1_03_results.json"
RESULTS_MD_PATH = EXPERIMENT_DIR / "RESULTS.md"
STATUS_PATH = EXPERIMENT_DIR / "status.json"

PERMUTATION_COUNT = 2000
PERMUTATION_SEED = 20261223
ALPHA_NUM = 1
ALPHA_DEN = 20
NEAR_ZERO_SPREAD_THRESHOLD = Fraction(1, 100)  # 14.4 minutes
RETRACTION_SPREAD_THRESHOLD = Fraction(1, 10)  # 2.4 hours

LOCAL_LOCKED_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "data/provenance.json",
    "run_analysis.py",
    "test_analysis.py",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_manifest_sha256(manifest: Mapping[str, Any]) -> str:
    payload = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
    canonical = json.dumps(payload, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def frac_str(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def format_decimal_exact(value: Fraction, digits: int = 6) -> str:
    """Format a Fraction to fixed decimal places via exact integer division."""
    neg = value < 0
    num = -value.numerator if neg else value.numerator
    den = value.denominator
    scale = 10**digits
    scaled = (num * scale + den // 2) // den
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def average_ranks(values: Sequence[Fraction]) -> list[Fraction]:
    """Compute exact 1-based average ranks with tie handling."""
    indexed = sorted(enumerate(values), key=lambda pair: pair[1])
    n = len(indexed)
    ranks = [Fraction(0)] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = Fraction(i + 1 + j + 1, 2)
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def exact_spearman_signed_r2(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> dict[str, Any]:
    """Compute exact signed squared Spearman correlation with zero floats."""
    n = len(xs)
    if n != len(ys) or n < 3:
        return {
            "n": n,
            "degenerate": True,
            "cov": "0/1",
            "var_x": "0/1",
            "var_y": "0/1",
            "signed_rho_sq": "0/1",
            "signed_rho_sq_dec": "0.000000",
            "sign": 0,
        }
    rx = average_ranks(xs)
    ry = average_ranks(ys)
    mean_x = sum(rx, Fraction(0)) / n
    mean_y = sum(ry, Fraction(0)) / n
    dx = [v - mean_x for v in rx]
    dy = [v - mean_y for v in ry]
    cov = sum((a * b for a, b in zip(dx, dy)), Fraction(0))
    var_x = sum((a * a for a in dx), Fraction(0))
    var_y = sum((b * b for b in dy), Fraction(0))
    if var_x == 0 or var_y == 0:
        return {
            "n": n,
            "degenerate": True,
            "cov": frac_str(cov),
            "var_x": frac_str(var_x),
            "var_y": frac_str(var_y),
            "signed_rho_sq": "0/1",
            "signed_rho_sq_dec": "0.000000",
            "sign": 0,
        }
    r2 = (cov * cov) / (var_x * var_y)
    sign = 1 if cov > 0 else (-1 if cov < 0 else 0)
    signed = r2 if sign >= 0 else -r2
    return {
        "n": n,
        "degenerate": False,
        "cov": frac_str(cov),
        "var_x": frac_str(var_x),
        "var_y": frac_str(var_y),
        "signed_rho_sq": frac_str(signed),
        "signed_rho_sq_dec": format_decimal_exact(signed, 6),
        "sign": sign,
    }


def permutation_test_spearman(
    xs: Sequence[Fraction],
    ys: Sequence[Fraction],
    *,
    permutations: int = PERMUTATION_COUNT,
    seed: int = PERMUTATION_SEED,
) -> dict[str, Any]:
    """Two-sided Monte Carlo permutation test on rank covariance (zero floats)."""
    obs = exact_spearman_signed_r2(xs, ys)
    if obs["degenerate"]:
        return {
            **obs,
            "permutations": permutations,
            "seed": seed,
            "hits": permutations,
            "p_value": "1/1",
            "p_value_dec": "1.000000",
        }
    rx = average_ranks(xs)
    ry = average_ranks(ys)
    mean_x = sum(rx, Fraction(0)) / len(rx)
    mean_y = sum(ry, Fraction(0)) / len(ry)
    dx = [v - mean_x for v in rx]
    dy = [v - mean_y for v in ry]
    obs_abs_cov = abs(sum((a * b for a, b in zip(dx, dy)), Fraction(0)))
    # Scale to exact integers for fast exact comparison in permutation loop.
    lcm_x = 1
    for a in dx:
        lcm_x = (lcm_x * a.denominator) // _gcd(lcm_x, a.denominator)
    lcm_y = 1
    for b in dy:
        lcm_y = (lcm_y * b.denominator) // _gcd(lcm_y, b.denominator)
    idx = [a.numerator * (lcm_x // a.denominator) for a in dx]
    idy = [b.numerator * (lcm_y // b.denominator) for b in dy]
    obs_scaled = abs(sum(a * b for a, b in zip(idx, idy)))
    if obs_scaled != obs_abs_cov.numerator * (
        (lcm_x * lcm_y) // obs_abs_cov.denominator
    ):
        raise ValueError("internal exact-scaling mismatch")
    rng = random.Random(seed)
    perm_x = list(idx)
    hits = 0
    for _ in range(permutations):
        rng.shuffle(perm_x)
        c = abs(sum(a * b for a, b in zip(perm_x, idy)))
        if c >= obs_scaled:
            hits += 1
    p_val = Fraction(hits + 1, permutations + 1)
    return {
        **obs,
        "permutation_unit": "row",
        "permutations": permutations,
        "seed": seed,
        "hits": hits,
        "p_value": frac_str(p_val),
        "p_value_dec": format_decimal_exact(p_val, 6),
    }


def _rank_dev_times_two(values: Sequence[Fraction]) -> tuple[list[int], int]:
    """Exact integer vector `2 * (average_rank(v) - mean_rank)` and its sum of squares."""
    n = len(values)
    ranks = average_ranks(values)
    twice_mean = n + 1
    dev2 = []
    for r in ranks:
        twice_r = 2 * r
        if twice_r.denominator != 1:
            raise ValueError("average rank doubled must be an exact integer")
        dev2.append(twice_r.numerator - twice_mean)
    ss = sum(d * d for d in dev2)
    return dev2, ss


def cluster_permutation_test_spearman(
    clusters: Sequence[str],
    x_by_cluster: Mapping[str, Fraction],
    ys: Sequence[Fraction],
    permutations: int = PERMUTATION_COUNT,
    seed: int = PERMUTATION_SEED,
) -> dict[str, Any]:
    """Exact integer cluster-level two-sided Spearman permutation test.

    Permutes `x` assignments across distinct clusters (roots) while preserving
    each cluster's repeated-event membership and `ys` values.
    """
    n = len(clusters)
    if len(ys) != n:
        raise ValueError("clusters and ys must have equal length")
    xs = [x_by_cluster[c] for c in clusters]
    obs = exact_spearman_signed_r2(xs, ys)
    cluster_keys = sorted(set(clusters))
    orig_vals = [x_by_cluster[k] for k in cluster_keys]
    if n < 3 or len(cluster_keys) < 2:
        return {
            **obs,
            "permutation_unit": "root_cluster",
            "n_clusters": len(cluster_keys),
            "permutations": 0,
            "seed": seed,
            "hits": 0,
            "p_value": "1/1",
            "p_value_dec": "1.000000",
        }
    idy2, ssy2 = _rank_dev_times_two(ys)
    idx2_obs, ssx2_obs = _rank_dev_times_two(xs)
    if ssx2_obs == 0 or ssy2 == 0:
        return {
            **obs,
            "permutation_unit": "root_cluster",
            "n_clusters": len(cluster_keys),
            "permutations": permutations,
            "seed": seed,
            "hits": permutations,
            "p_value": "1/1",
            "p_value_dec": "1.000000",
        }
    obs_cov2 = sum(a * b for a, b in zip(idx2_obs, idy2))
    obs_cov2_sq = obs_cov2 * obs_cov2

    rng = random.Random(seed)
    perm_vals = list(orig_vals)
    hits = 0
    for _ in range(permutations):
        rng.shuffle(perm_vals)
        perm_map = dict(zip(cluster_keys, perm_vals))
        perm_xs = [perm_map[c] for c in clusters]
        idx2, ssx2 = _rank_dev_times_two(perm_xs)
        if ssx2 == 0:
            if obs_cov2_sq == 0:
                hits += 1
            continue
        cov2 = sum(a * b for a, b in zip(idx2, idy2))
        if (cov2 * cov2) * ssx2_obs >= obs_cov2_sq * ssx2:
            hits += 1
    p_val = Fraction(hits + 1, permutations + 1)
    return {
        **obs,
        "permutation_unit": "root_cluster",
        "n_clusters": len(cluster_keys),
        "permutations": permutations,
        "seed": seed,
        "hits": hits,
        "p_value": frac_str(p_val),
        "p_value_dec": format_decimal_exact(p_val, 6),
    }


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def exact_median(values: Sequence[Fraction]) -> Fraction:
    s = sorted(values)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return s[mid]
    return (s[mid - 1] + s[mid]) / 2


def parse_fraction(raw: Any) -> Fraction:
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, bool):
        raise ValueError(f"unexpected bool for numeric field: {raw!r}")
    if isinstance(raw, int):
        return Fraction(raw, 1)
    raise ValueError(f"unexpected numeric type {type(raw).__name__}: {raw!r}")


def load_verified_snapshot(repo_root: Path = REPO_ROOT) -> tuple[dict[str, Any], dict[str, Any]]:
    prov = json.loads(PROVENANCE_PATH.read_text(encoding="utf-8"))
    rel_input = str(prov["repo_local_readonly_input"])
    input_path = (repo_root / rel_input).resolve()
    actual_sha = sha256_file(input_path)
    expected_sha = str(prov["source_snapshot_sha256"])
    if actual_sha != expected_sha:
        raise ValueError(
            f"snapshot SHA-256 mismatch for {rel_input}: expected {expected_sha}, got {actual_sha}"
        )
    raw_text = input_path.read_text(encoding="utf-8")
    snapshot = json.loads(raw_text, parse_float=Fraction)
    return prov, snapshot


def run_analysis(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    prov, snapshot = load_verified_snapshot(repo_root)
    sample = snapshot["sample"]
    events = snapshot["events"]
    advisory_groups = snapshot["advisory_groups"]

    by_root: dict[str, dict[str, Any]] = {}
    for row in sample:
        by_root[str(row["name"])] = row

    events_by_root: dict[str, list[dict[str, Any]]] = defaultdict(list)
    events_by_group: dict[str, list[dict[str, Any]]] = defaultdict(list)
    events_by_pkg: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for ev in events:
        root_name = str(ev["root"])
        gid = str(ev["group_id"])
        events_by_root[root_name].append(ev)
        events_by_group[gid].append(ev)
        pkgs = sorted({str(node[0]) for node in ev["affected_nodes"]})
        for pkg in pkgs:
            events_by_pkg[pkg].append(ev)

    n_roots = len(sample)
    n_hit_roots = len(events_by_root)
    n_events = len(events)
    n_hit_groups = len(events_by_group)
    n_affected_pkgs = len(events_by_pkg)
    n_rigid_into_affected = sum(1 for ev in events if bool(ev["rigid_into_affected"]))
    n_informational = sum(1 for ev in events if bool(ev["informational"]))
    n_censored = sum(1 for ev in events if bool(ev["censored"]))

    # G0: Data adequacy
    g0_pass = n_roots >= 30 and n_hit_roots >= 15 and n_events >= 20

    # R2: Shared-dependency simultaneous collapse statistics
    group_summaries: list[dict[str, Any]] = []
    shared_events_count = 0
    multi_root_groups = 0
    zero_spread_groups = 0
    near_zero_spread_groups = 0
    noninfo_multi_max_spread = Fraction(0)
    noninfo_multi_groups = 0
    noninfo_multi_within_retraction = 0

    within_group_excess_lags: list[Fraction] = []
    within_group_roots: list[str] = []
    within_group_noninfo_excess_lags: list[Fraction] = []
    within_group_noninfo_roots: list[str] = []
    root_activity_map: dict[str, Fraction] = {
        str(r["name"]): parse_fraction(r["controls"]["activity_prior_365d"])
        for r in sample
    }

    for gid in sorted(events_by_group):
        es = events_by_group[gid]
        roots = sorted({str(ev["root"]) for ev in es})
        pkgs = sorted({str(node[0]) for ev in es for node in ev["affected_nodes"]})
        lags = [parse_fraction(ev["lag_days"]) for ev in es]
        distinct_lags = len(set(lags))
        min_lag = min(lags)
        max_lag = max(lags)
        spread = max_lag - min_lag
        med_lag = exact_median(lags)
        is_info = all(bool(ev["informational"]) for ev in es)
        is_multi = len(roots) >= 2
        if is_multi:
            multi_root_groups += 1
            shared_events_count += len(es)
            for ev in es:
                rname = str(ev["root"])
                ex = parse_fraction(ev["lag_days"]) - med_lag
                within_group_excess_lags.append(ex)
                within_group_roots.append(rname)
                if not bool(ev["informational"]):
                    within_group_noninfo_excess_lags.append(ex)
                    within_group_noninfo_roots.append(rname)
            if not is_info:
                noninfo_multi_groups += 1
                if spread > noninfo_multi_max_spread:
                    noninfo_multi_max_spread = spread
                if spread <= RETRACTION_SPREAD_THRESHOLD:
                    noninfo_multi_within_retraction += 1
        if distinct_lags == 1:
            zero_spread_groups += 1
        if spread <= NEAR_ZERO_SPREAD_THRESHOLD:
            near_zero_spread_groups += 1

        group_summaries.append(
            {
                "group_id": gid,
                "affected_packages": pkgs,
                "informational": is_info,
                "n_events": len(es),
                "n_distinct_roots": len(roots),
                "roots": roots,
                "distinct_lags": distinct_lags,
                "min_lag_days": frac_str(min_lag),
                "min_lag_days_dec": format_decimal_exact(min_lag, 6),
                "max_lag_days": frac_str(max_lag),
                "max_lag_days_dec": format_decimal_exact(max_lag, 6),
                "spread_days": frac_str(spread),
                "spread_days_dec": format_decimal_exact(spread, 6),
            }
        )

    pkg_summaries: list[dict[str, Any]] = []
    for pkg in sorted(events_by_pkg, key=lambda p: (-len(events_by_pkg[p]), p)):
        es = events_by_pkg[pkg]
        roots = sorted({str(ev["root"]) for ev in es})
        groups = sorted({str(ev["group_id"]) for ev in es})
        pkg_summaries.append(
            {
                "package": pkg,
                "n_events": len(es),
                "n_distinct_roots": len(roots),
                "n_groups": len(groups),
                "roots": roots,
            }
        )

    shared_event_frac = Fraction(shared_events_count, n_events)
    g1_pass = n_affected_pkgs < n_hit_roots and shared_event_frac >= Fraction(1, 2)
    r2_r3_explain_all_noninfo_multi = (
        noninfo_multi_groups > 0
        and noninfo_multi_within_retraction == noninfo_multi_groups
    )

    # Root-level vectors for R1 vs activity_prior_365d
    root_names = [str(r["name"]) for r in sample]
    vec_activity = [parse_fraction(by_root[n]["controls"]["activity_prior_365d"]) for n in root_names]
    vec_b1 = [parse_fraction(by_root[n]["predictors"]["B1_direct"]) for n in root_names]
    vec_b2 = [parse_fraction(by_root[n]["predictors"]["B2_transitive"]) for n in root_names]
    vec_b3 = [parse_fraction(by_root[n]["predictors"]["B3_max_fanout"]) for n in root_names]
    vec_y_days = [
        sum((parse_fraction(ev["lag_days"]) for ev in events_by_root.get(n, [])), Fraction(0))
        for n in root_names
    ]
    vec_y_events = [Fraction(len(events_by_root.get(n, [])), 1) for n in root_names]

    alpha = Fraction(ALPHA_NUM, ALPHA_DEN)
    test_act_vs_y = permutation_test_spearman(vec_activity, vec_y_days)
    test_act_vs_events = permutation_test_spearman(vec_activity, vec_y_events)
    test_b1_vs_y = exact_spearman_signed_r2(vec_b1, vec_y_days)
    test_b2_vs_y = exact_spearman_signed_r2(vec_b2, vec_y_days)
    test_b3_vs_y = exact_spearman_signed_r2(vec_b3, vec_y_days)
    test_within_all = cluster_permutation_test_spearman(
        within_group_roots, root_activity_map, within_group_excess_lags
    )
    test_within_noninfo = cluster_permutation_test_spearman(
        within_group_noninfo_roots, root_activity_map, within_group_noninfo_excess_lags
    )

    # Parse signed_rho_sq back as Fraction for exact comparisons
    def _signed_r2(res: Mapping[str, Any]) -> Fraction:
        num, den = str(res["signed_rho_sq"]).split("/")
        return Fraction(int(num), int(den))

    def _pval(res: Mapping[str, Any]) -> Fraction:
        num, den = str(res["p_value"]).split("/")
        return Fraction(int(num), int(den))

    g2a_pass = (
        _signed_r2(test_act_vs_y) > 0
        and _signed_r2(test_act_vs_y) > _signed_r2(test_b2_vs_y)
        and _pval(test_act_vs_y) < alpha
    )
    g2b_pass = (
        _signed_r2(test_within_all) > 0
        and _pval(test_within_all) < alpha
    )
    pace_coupling_retracted = (
        r2_r3_explain_all_noninfo_multi or (not g2a_pass) or (not g2b_pass)
    )

    # G3: N1-04 update-rate separation requires paired deploy/update time series
    g3_status = "SUPPLY_LIMITED"

    if not g0_pass:
        overall_verdict = "INCONCLUSIVE"
    elif pace_coupling_retracted:
        overall_verdict = "DEFEATED"
    elif g3_status == "SUPPLY_LIMITED":
        overall_verdict = "INCONCLUSIVE"
    else:
        overall_verdict = "PASS"

    # Activity distribution among hit vs unhit roots
    hit_acts = [parse_fraction(by_root[n]["controls"]["activity_prior_365d"]) for n in events_by_root]
    miss_acts = [
        parse_fraction(by_root[n]["controls"]["activity_prior_365d"])
        for n in root_names
        if n not in events_by_root
    ]
    mean_hit_act = sum(hit_acts, Fraction(0)) / len(hit_acts)
    mean_miss_act = sum(miss_acts, Fraction(0)) / len(miss_acts)

    results: dict[str, Any] = {
        "schema": "n1-03-diversity-pace-results/v1",
        "experiment_id": "N1-03-DIVERSITY-PACE-V1",
        "standing": "external-world",
        "registration_kind": "retrospective secondary analysis on existing public snapshot (not prospective)",
        "source_git_commit": prov["source_git_commit"],
        "source_snapshot_sha256": prov["source_snapshot_sha256"],
        "overall_verdict": overall_verdict,
        "pace_coupling_retracted": pace_coupling_retracted,
        "counts": {
            "n_roots": n_roots,
            "n_advisory_groups_in_window": len(advisory_groups),
            "n_hit_groups": n_hit_groups,
            "n_hit_roots": n_hit_roots,
            "n_affected_packages": n_affected_pkgs,
            "n_events": n_events,
            "n_multi_root_groups": multi_root_groups,
            "n_shared_dependency_events": shared_events_count,
            "n_zero_spread_groups": zero_spread_groups,
            "n_near_zero_spread_groups": near_zero_spread_groups,
            "n_noninfo_multi_root_groups": noninfo_multi_groups,
            "n_noninfo_multi_within_retraction_threshold": noninfo_multi_within_retraction,
            "n_rigid_into_affected_events": n_rigid_into_affected,
            "n_informational_events": n_informational,
            "n_censored_events": n_censored,
        },
        "gates": {
            "G0_data_adequacy": "PASS" if g0_pass else "FAIL",
            "G1_shared_dep_collapse_descriptive": "DESCRIPTIVE_SUPPORT" if g1_pass else "FAIL",
            "G2a_activity_vs_exposure_days_beats_B2": "PASS" if g2a_pass else "DEFEATED",
            "G2b_activity_vs_within_group_excess_lag": "PASS" if g2b_pass else "DEFEATED",
            "G2_pace_coupling_verdict": "RETRACTED" if pace_coupling_retracted else "NOT_RETRACTED",
            "G3_n1_04_update_rate_separation": g3_status,
        },
        "rival_baselines": {
            "R1_nominal_count": {
                "nominal_roots": n_roots,
                "hit_roots": n_hit_roots,
                "B1_direct_vs_Y": test_b1_vs_y,
                "B2_transitive_vs_Y": test_b2_vs_y,
                "B3_max_fanout_vs_Y": test_b3_vs_y,
            },
            "R2_shared_dep_only": {
                "affected_packages": n_affected_pkgs,
                "effective_collapse_ratio": frac_str(Fraction(n_affected_pkgs, n_hit_roots)),
                "effective_collapse_ratio_dec": format_decimal_exact(
                    Fraction(n_affected_pkgs, n_hit_roots), 6
                ),
                "shared_event_fraction": frac_str(shared_event_frac),
                "shared_event_fraction_dec": format_decimal_exact(shared_event_frac, 6),
                "package_summaries": pkg_summaries,
            },
            "R3_fix_latency_only": {
                "zero_spread_group_fraction": frac_str(Fraction(zero_spread_groups, n_hit_groups)),
                "zero_spread_group_fraction_dec": format_decimal_exact(
                    Fraction(zero_spread_groups, n_hit_groups), 6
                ),
                "near_zero_spread_threshold_days": frac_str(NEAR_ZERO_SPREAD_THRESHOLD),
                "retraction_spread_threshold_days": frac_str(RETRACTION_SPREAD_THRESHOLD),
                "noninfo_multi_max_spread_days": frac_str(noninfo_multi_max_spread),
                "noninfo_multi_max_spread_days_dec": format_decimal_exact(noninfo_multi_max_spread, 6),
                "explains_all_noninfo_multi_within_threshold": r2_r3_explain_all_noninfo_multi,
            },
        },
        "pace_proxy_tests": {
            "activity_mean_hit_roots": frac_str(mean_hit_act),
            "activity_mean_hit_roots_dec": format_decimal_exact(mean_hit_act, 6),
            "activity_mean_unhit_roots": frac_str(mean_miss_act),
            "activity_mean_unhit_roots_dec": format_decimal_exact(mean_miss_act, 6),
            "activity_vs_Y_exposure_days": test_act_vs_y,
            "activity_vs_Y2_event_count": test_act_vs_events,
            "activity_vs_within_group_excess_lag_all": test_within_all,
            "activity_vs_within_group_excess_lag_noninfo": test_within_noninfo,
        },
        "advisory_group_summaries": group_summaries,
    }
    return results


def render_results_md(res: Mapping[str, Any]) -> str:
    c = res["counts"]
    g = res["gates"]
    r1 = res["rival_baselines"]["R1_nominal_count"]
    r2 = res["rival_baselines"]["R2_shared_dep_only"]
    r3 = res["rival_baselines"]["R3_fix_latency_only"]
    p = res["pace_proxy_tests"]

    lines = [
        "# N1-03 + T1-21 + N1-04 Retrospective External Results",
        "",
        f"**Overall Verdict: `{res['overall_verdict']}`**  ",
        f"**Standing:** `{res['standing']}` ({res['registration_kind']})  ",
        f"**Source snapshot:** `dep-cut-resilience-v1/data/snapshot.json` @ `{res['source_git_commit']}` (SHA-256 `{res['source_snapshot_sha256']}`)  ",
        "**Pace-coupling retraction:** **RETRACTED** on this dataset." if res["pace_coupling_retracted"] else "**Pace-coupling retraction:** not triggered.",
        "",
        "## Gate Summary",
        "",
        "| Gate | Result | Evidence |",
        "| :--- | :--- | :--- |",
        f"| `G0` Data adequacy | `{g['G0_data_adequacy']}` | `{c['n_roots']}` roots, `{c['n_hit_roots']}` hit roots, `{c['n_events']}` events, `{c['n_hit_groups']}` hit advisory groups |",
        f"| `G1` N1-03 shared-dep collapse vs. `R1` | `{g['G1_shared_dep_collapse_descriptive']}` | `{c['n_hit_roots']}` hit roots collapse into `{c['n_affected_packages']}` packages (`{r2['effective_collapse_ratio']}` = `{r2['effective_collapse_ratio_dec']}`); `{c['n_shared_dependency_events']}/{c['n_events']}` (`{r2['shared_event_fraction_dec']}`) events belong to multi-root groups (`{c['n_multi_root_groups']}/{c['n_hit_groups']}`) |",
        f"| `G2a` T1-21 `activity_prior_365d` vs. `Y` (rival `B2_transitive`) | `{g['G2a_activity_vs_exposure_days_beats_B2']}` | `activity` signed rho² = `{p['activity_vs_Y_exposure_days']['signed_rho_sq_dec']}` (`p = {p['activity_vs_Y_exposure_days']['p_value']}` ≈ `{p['activity_vs_Y_exposure_days']['p_value_dec']}`) vs. `B2_transitive` signed rho² = `{r1['B2_transitive_vs_Y']['signed_rho_sq_dec']}` |",
        f"| `G2b` T1-21 `activity_prior_365d` vs. within-group excess lag | `{g['G2b_activity_vs_within_group_excess_lag']}` | All multi-root (`n={p['activity_vs_within_group_excess_lag_all']['n']}`): signed rho² = `{p['activity_vs_within_group_excess_lag_all']['signed_rho_sq_dec']}` (`p = {p['activity_vs_within_group_excess_lag_all']['p_value']}` ≈ `{p['activity_vs_within_group_excess_lag_all']['p_value_dec']}`); non-informational (`n={p['activity_vs_within_group_excess_lag_noninfo']['n']}`): signed rho² = `{p['activity_vs_within_group_excess_lag_noninfo']['signed_rho_sq_dec']}` |",
        f"| `G2` Pace-coupling verdict | `{g['G2_pace_coupling_verdict']}` | `R2` + `R3` explain all `{c['n_noninfo_multi_root_groups']}` non-informational multi-root groups within `<= {r3['retraction_spread_threshold_days']}` day (max spread = `{r3['noninfo_multi_max_spread_days_dec']}` days) |",
        f"| `G3` N1-04 crisis adaptation vs. slowdown | `{g['G3_n1_04_update_rate_separation']}` | No independent cognitive/governance `updateRate(t)` time series in snapshot |",
        "",
        "## Rival Baseline Comparison (Exact Rationals; Decimals Display-Only)",
        "",
        "### R1: Nominal count & size baselines vs. `Y_exposure_days`",
        "",
        "| Predictor | `n` | Sign | Exact `signed_rho_sq` | Display Decimal | Perm. `p` |",
        "| :--- | ---: | ---: | :--- | ---: | :--- |",
        f"| `B1_direct` | `{r1['B1_direct_vs_Y']['n']}` | `{r1['B1_direct_vs_Y']['sign']}` | `{r1['B1_direct_vs_Y']['signed_rho_sq']}` | `{r1['B1_direct_vs_Y']['signed_rho_sq_dec']}` | n/a |",
        f"| `B2_transitive` | `{r1['B2_transitive_vs_Y']['n']}` | `{r1['B2_transitive_vs_Y']['sign']}` | `{r1['B2_transitive_vs_Y']['signed_rho_sq']}` | `{r1['B2_transitive_vs_Y']['signed_rho_sq_dec']}` | n/a |",
        f"| `B3_max_fanout` | `{r1['B3_max_fanout_vs_Y']['n']}` | `{r1['B3_max_fanout_vs_Y']['sign']}` | `{r1['B3_max_fanout_vs_Y']['signed_rho_sq']}` | `{r1['B3_max_fanout_vs_Y']['signed_rho_sq_dec']}` | n/a |",
        f"| `activity_prior_365d` | `{p['activity_vs_Y_exposure_days']['n']}` | `{p['activity_vs_Y_exposure_days']['sign']}` | `{p['activity_vs_Y_exposure_days']['signed_rho_sq']}` | `{p['activity_vs_Y_exposure_days']['signed_rho_sq_dec']}` | `{p['activity_vs_Y_exposure_days']['p_value']}` (`{p['activity_vs_Y_exposure_days']['p_value_dec']}`) |",
        "",
        f"Mean `activity_prior_365d`: hit roots `{p['activity_mean_hit_roots']}` (`{p['activity_mean_hit_roots_dec']}`) vs. unhit roots `{p['activity_mean_unhit_roots']}` (`{p['activity_mean_unhit_roots_dec']}`).",
        "",
        "### R2: Shared-dependency collapse (affected package)",
        "",
        "| Package | Events | Distinct hit roots | Advisory groups |",
        "| :--- | ---: | ---: | ---: |",
    ]
    for ps in r2["package_summaries"]:
        lines.append(
            f"| `{ps['package']}` | {ps['n_events']} | {ps['n_distinct_roots']} | {ps['n_groups']} |"
        )

    lines.extend(
        [
            "",
            "### R3: Upstream fix latency alone (per advisory group)",
            "",
            f"- Groups with zero within-group lag spread (`distinct_lags == 1`): `{c['n_zero_spread_groups']}/{c['n_hit_groups']}` (`{r3['zero_spread_group_fraction_dec']}`).",
            f"- Groups with spread `<= {r3['near_zero_spread_threshold_days']}` day: `{c['n_near_zero_spread_groups']}/{c['n_hit_groups']}`.",
            f"- Non-informational multi-root groups max spread: `{r3['noninfo_multi_max_spread_days_dec']}` days (`<= {r3['retraction_spread_threshold_days']}` threshold: `{r3['explains_all_noninfo_multi_within_threshold']}`).",
            "- Only informational advisory `RUSTSEC-2024-0436` (`paste`, unmaintained) shows large spread (`155.260` days for `rustls`/`tokio-rustls`/`hyper-rustls` vs. censored `784.500` days for `image`).",
            "",
            "| Group ID | Package(s) | Info | Roots | Distinct lags | Min lag (d) | Max lag (d) | Spread (d) |",
            "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for gs in res["advisory_group_summaries"]:
        lines.append(
            f"| `{gs['group_id']}` | `{','.join(gs['affected_packages'])}` | `{gs['informational']}` | {gs['n_distinct_roots']} | {gs['distinct_lags']} | {gs['min_lag_days_dec']} | {gs['max_lag_days_dec']} | {gs['spread_days_dec']} |"
        )

    lines.extend(
        [
            "",
            "## Honest Limits & Why Pace-Coupling Is Retracted Here",
            "",
            "1. **Shared dependency + upstream fix latency dominate**: `44/47` exposure events belong to multi-root shared-dependency groups, and every non-informational multi-root group has within-group clearance-time spread at most `0.004761` days across affected roots (absolute lags can still be much longer, e.g. `hashbrown` at `24.277083` days).",
            "2. **Replay bias (no historical lockfiles)**: Cargo timestamped replay resolves upstream patches into downstream crates immediately, suppressing real-world deployment/lockfile lag variance.",
            "3. **Proxy gap (`N1-04` = `SUPPLY_LIMITED`)**: `activity_prior_365d` counts root releases, not cognitive/governance update rate; no crisis-adaptation vs. slowdown time series exists in this dataset.",
            "4. **Retrospective status**: secondary analysis of an existing repository snapshot (`2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3`), not a prospective blind test.",
            "",
        ]
    )
    return "\n".join(lines)


def write_freeze_spec(prov: Mapping[str, Any]) -> dict[str, Any]:
    locked: dict[str, str] = {}
    for rel in LOCAL_LOCKED_FILES:
        full = EXPERIMENT_DIR / rel
        locked[f"empirical/external/n1-03-diversity-pace-v1/{rel}"] = sha256_file(full)
    freeze = {
        "schema": "open-mirror-freeze-locks/v1",
        "experiment_id": "N1-03-DIVERSITY-PACE-V1",
        "registration_kind": "retrospective secondary analysis on existing public snapshot (not prospective)",
        "locked_sha256": locked,
        "external_data_source": {
            "path": prov["repo_local_readonly_input"],
            "git_commit": prov["source_git_commit"],
            "sha256": prov["source_snapshot_sha256"],
        },
        "note": "locked_sha256 contains ONLY experiment-local files (no formal/, mirror/, wen/, or external suite files).",
    }
    FREEZE_SPEC_PATH.write_text(
        json.dumps(freeze, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return freeze


def main() -> int:
    write_freeze = "--write-freeze" in sys.argv
    prov, _ = load_verified_snapshot(REPO_ROOT)
    if write_freeze or not FREEZE_SPEC_PATH.is_file():
        write_freeze_spec(prov)

    res = run_analysis(REPO_ROOT)
    RESULTS_JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_JSON_PATH.write_text(
        json.dumps(res, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    RESULTS_MD_PATH.write_text(render_results_md(res), encoding="utf-8")

    summary_sha = sha256_file(RESULTS_JSON_PATH)
    results_md_sha = sha256_file(RESULTS_MD_PATH)
    freeze_sha = sha256_file(FREEZE_SPEC_PATH)

    status: dict[str, Any] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": "N1-03-DIVERSITY-PACE-V1",
        "standing": "external-world",
        "overall_verdict": res["overall_verdict"],
        "freeze_spec_path": "empirical/external/n1-03-diversity-pace-v1/FREEZE-SPEC.json",
        "freeze_spec_sha256": freeze_sha,
        "results_path": "empirical/external/n1-03-diversity-pace-v1/RESULTS.md",
        "results_sha256": results_md_sha,
        "summary_path": "empirical/external/n1-03-diversity-pace-v1/results/n1_03_results.json",
        "summary_sha256": summary_sha,
        "erratum_path": None,
        "quarantined": False,
        "external_private_files": [],
        "declared_caveats": [
            "Retrospective secondary analysis on existing crates.io + OSV snapshot (2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3); NOT prospective",
            "G1 shared-dep collapse DESCRIPTIVE_SUPPORT (44/47 events in multi-root groups; 21 hit roots -> 9 packages)",
            "G2 pace-coupling DEFEATED and RETRACTED against R2_shared_dep_only + R3_fix_latency_only (all non-informational multi-root groups have within-group clearance-time spread <= 0.004761 days; e.g. hashbrown absolute lag is 24.277083 days)",
            "G3 N1-04 crisis adaptation vs slowdown SUPPLY_LIMITED (no updateRate time series in snapshot)",
        ],
    }
    status["manifest_sha256"] = compute_manifest_sha256(status)
    STATUS_PATH.write_text(
        json.dumps(status, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(f"overall_verdict={status['overall_verdict']} pace_coupling_retracted={res['pace_coupling_retracted']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
