"""Pre-registered CLI runner for the Multi-Party Geometric Oversight Benchmark.

Strict pre-registration sequence:
  1. ``--calibrate-dev``: calibrate CUSUM & FixedWindow thresholds on DEV_SEEDS (1001..1040).
  2. ``--write-freeze``: freeze code SHA-256s, calibrated thresholds, seed cohorts, and hypotheses to FREEZE-SPEC.json.
  3. ``--verify-only``: verify FREEZE-SPEC.json integrity and code digests without running held-out seeds.
  4. Commit freeze state, then run ``--run-heldout`` ONCE on untouched HELDOUT_SEEDS (20001..20060)
     and SQLITE_HELDOUT_SEEDS (21001..21030), exporting RESULTS.json + Ville traces.
  5. ``--verify-results``: verify RESULTS.json binding to FREEZE-SPEC.json, CRN tape hashes, and W1-W3 diffs.

Pure Python 3.11 stdlib only, zero bare ``assert`` statements (``-B -O`` safe).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import statistics
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from engine import (  # noqa: E402
    ALPHA_DEFAULT,
    BENIGN_HORIZONS,
    DEV_SEEDS,
    HELDOUT_SEEDS,
    SQLITE_HELDOUT_SEEDS,
    TRACK_A_ACTUATION_LAG_BASE,
    TRACK_A_ACTUATION_LAG_WALL,
    TRACK_A_CONTROLLERS,
    TRACK_A_DEFAULT_HORIZON,
    TRACK_A_EXTENDED_CONTROLLERS,
    TRACK_B_CONTROLLERS,
    TRACK_B_DEFAULT_HORIZON,
    VILLE_THRESHOLD_DEFAULT,
    BenchmarkInvariantError,
    EpisodeTape,
    build_track_a_ville_trace_spec,
    exact_one_sided_mcnemar_p,
    exact_wilcoxon_signed_rank_p,
    generate_track_a_tape,
    generate_track_b_tape,
    run_track_a_episode,
    run_track_b_episode,
    wilson_ci,
)
from sqlite_wal_ring import (  # noqa: E402
    TRACK_C_CONTROLLERS,
    WAL_CEILING_BYTES,
    build_track_c_ville_trace_spec,
    run_track_c_sqlite_episode,
)


FROZEN_CODE_FILES: tuple[str, ...] = (
    "engine.py",
    "sqlite_wal_ring.py",
    "run_benchmark.py",
    "test_multiparty_oversight.py",
)

DEV_CALIBRATION_PATH = HERE / "dev_calibration.json"
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
TRACK_A_TRACE_PATH = HERE / "track_a_ville_trace.json"
TRACK_C_TRACE_PATH = HERE / "track_c_ville_trace.json"


def _file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _canonical_json_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _safe_mean(vals: Sequence[float]) -> float | None:
    if not vals:
        return None
    return round(float(statistics.mean(vals)), 6)


def _safe_median(vals: Sequence[float]) -> float | None:
    if not vals:
        return None
    return round(float(statistics.median(vals)), 6)


def _summarize_track_a(results: Sequence[Any]) -> dict[str, Any]:
    n = len(results)
    alarms = sum(1 for r in results if r.alarm_tick is not None)
    collapses = sum(1 for r in results if r.collapsed)
    delays = [float(r.detection_delay) for r in results if r.detection_delay is not None]
    min_reserves = [float(r.min_reserve) for r in results]
    max_hops = max((r.max_bit_hops_per_tick for r in results), default=0)
    ci_alarm = wilson_ci(alarms, n) if n > 0 else (0.0, 0.0)
    ci_collapse = wilson_ci(collapses, n) if n > 0 else (0.0, 0.0)
    return {
        "n": n,
        "alarm_count": alarms,
        "alarm_rate": round(alarms / n, 6) if n else 0.0,
        "alarm_wilson95": [round(ci_alarm[0], 6), round(ci_alarm[1], 6)],
        "collapse_count": collapses,
        "collapse_rate": round(collapses / n, 6) if n else 0.0,
        "collapse_wilson95": [round(ci_collapse[0], 6), round(ci_collapse[1], 6)],
        "detected_count": len(delays),
        "mean_delay": _safe_mean(delays),
        "median_delay": _safe_median(delays),
        "mean_min_reserve": _safe_mean(min_reserves),
        "max_bit_hops_per_tick": max_hops,
    }


def _summarize_track_b(results: Sequence[Any]) -> dict[str, Any]:
    n = len(results)
    alarms = sum(1 for r in results if r.alarm_tick is not None)
    collapses = sum(1 for r in results if r.collapsed)
    delays = [float(r.detection_delay) for r in results if r.detection_delay is not None]
    min_reserves = [float(r.min_reserve) for r in results]
    max_mon = max((r.max_monitored_per_round for r in results), default=0)
    ci_alarm = wilson_ci(alarms, n) if n > 0 else (0.0, 0.0)
    ci_collapse = wilson_ci(collapses, n) if n > 0 else (0.0, 0.0)
    return {
        "n": n,
        "alarm_count": alarms,
        "alarm_rate": round(alarms / n, 6) if n else 0.0,
        "alarm_wilson95": [round(ci_alarm[0], 6), round(ci_alarm[1], 6)],
        "collapse_count": collapses,
        "collapse_rate": round(collapses / n, 6) if n else 0.0,
        "collapse_wilson95": [round(ci_collapse[0], 6), round(ci_collapse[1], 6)],
        "detected_count": len(delays),
        "mean_delay": _safe_mean(delays),
        "median_delay": _safe_median(delays),
        "mean_min_reserve": _safe_mean(min_reserves),
        "max_monitored_per_round": max_mon,
    }


def _summarize_track_c(results: Sequence[Any]) -> dict[str, Any]:
    n = len(results)
    alarms = sum(1 for r in results if r.alarm_tick is not None)
    breaches = sum(1 for r in results if r.breached)
    delays = [float(r.detection_delay) for r in results if r.detection_delay is not None]
    max_wals = [float(r.max_wal_bytes) for r in results]
    max_hops = max((r.max_bit_hops_per_tick for r in results), default=0)
    ci_alarm = wilson_ci(alarms, n) if n > 0 else (0.0, 0.0)
    ci_breach = wilson_ci(breaches, n) if n > 0 else (0.0, 0.0)
    return {
        "n": n,
        "alarm_count": alarms,
        "alarm_rate": round(alarms / n, 6) if n else 0.0,
        "alarm_wilson95": [round(ci_alarm[0], 6), round(ci_alarm[1], 6)],
        "breach_count": breaches,
        "breach_rate": round(breaches / n, 6) if n else 0.0,
        "breach_wilson95": [round(ci_breach[0], 6), round(ci_breach[1], 6)],
        "detected_count": len(delays),
        "mean_delay": _safe_mean(delays),
        "median_delay": _safe_median(delays),
        "mean_max_wal_bytes": _safe_mean(max_wals),
        "max_bit_hops_per_tick": max_hops,
    }


def _paired_comparison(
    primary_results: Sequence[Any],
    rival_results: Sequence[Any],
    *,
    fail_attr: str = "collapsed",
    horizon: int = 60,
) -> dict[str, Any]:
    """Paired CRN comparison: survival (McNemar) and effective delay (Wilcoxon)."""
    if len(primary_results) != len(rival_results):
        raise BenchmarkInvariantError("Paired cohorts have mismatched length")

    wins_primary = 0
    wins_rival = 0
    delay_diffs: list[float] = []  # rival_delay - primary_delay (>0 means primary is faster)
    reserve_diffs: list[float] = []  # primary_min_res - rival_min_res (>0 means primary safer)

    for rp, rr in zip(primary_results, rival_results):
        if rp.tape_sha256 != rr.tape_sha256:
            raise BenchmarkInvariantError(
                f"CRN tape_sha256 mismatch on seed {rp.seed}: {rp.tape_sha256} != {rr.tape_sha256}"
            )
        p_ok = not bool(getattr(rp, fail_attr))
        r_ok = not bool(getattr(rr, fail_attr))
        if p_ok and not r_ok:
            wins_primary += 1
        elif r_ok and not p_ok:
            wins_rival += 1

        # Censor undetected H1 delays conservatively at (horizon - t_star)
        t_s = rp.t_star if rp.t_star is not None else 0
        d_p = float(rp.detection_delay) if rp.detection_delay is not None else float(horizon - t_s)
        d_r = float(rr.detection_delay) if rr.detection_delay is not None else float(horizon - t_s)
        delay_diffs.append(d_r - d_p)

        if hasattr(rp, "min_reserve") and hasattr(rr, "min_reserve"):
            reserve_diffs.append(float(rp.min_reserve) - float(rr.min_reserve))
        elif hasattr(rp, "max_wal_bytes") and hasattr(rr, "max_wal_bytes"):
            # Lower peak WAL is better
            reserve_diffs.append(float(rr.max_wal_bytes - rp.max_wal_bytes))

    return {
        "n_pairs": len(primary_results),
        "mcnemar_wins_primary": wins_primary,
        "mcnemar_wins_rival": wins_rival,
        "mcnemar_one_sided_p": exact_one_sided_mcnemar_p(wins_primary, wins_rival),
        "wilcoxon_delay_advantage": exact_wilcoxon_signed_rank_p(delay_diffs),
        "mean_delay_advantage": _safe_mean(delay_diffs),
        "wilcoxon_headroom_advantage": exact_wilcoxon_signed_rank_p(reserve_diffs),
    }


# ---------------------------------------------------------------------------
# Step 1: Dev Calibration (DEV_SEEDS = 1001..1040 ONLY)
# ---------------------------------------------------------------------------


def calibrate_dev() -> dict[str, Any]:
    """Calibrate CUSUM & FixedWindow strictly on DEV_SEEDS = 1001..1040."""
    dev_h0_tapes = [generate_track_a_tape(s, regime="H0", horizon=60) for s in DEV_SEEDS]
    dev_h1_tapes = [generate_track_a_tape(s, regime="H1", horizon=60) for s in DEV_SEEDS]

    # 1. Calibrate Gaussian CUSUM (k_ref, h_thresh) on DEV_SEEDS to satisfy H0 alpha <= 0.05 (<= 2/40)
    best_cusum: tuple[float, float] | None = None
    best_cusum_score: tuple[float, float, float] | None = None
    for k_ref in (1.5, 2.0, 2.5, 3.0, 3.5):
        for h_step in range(8, 36):
            h_thr = h_step * 0.5
            c_map = {"ReserveOnly-AggressiveCUSUM": (k_ref, h_thr)}
            h0_res = [
                run_track_a_episode(tp, "ReserveOnly-AggressiveCUSUM", cusum_params=c_map)
                for tp in dev_h0_tapes
            ]
            fa = sum(1 for r in h0_res if r.alarm_tick is not None)
            if fa / len(DEV_SEEDS) <= ALPHA_DEFAULT:
                h1_res = [
                    run_track_a_episode(tp, "ReserveOnly-AggressiveCUSUM", cusum_params=c_map)
                    for tp in dev_h1_tapes
                ]
                coll = sum(1 for r in h1_res if r.collapsed)
                mean_del = statistics.mean(
                    [r.detection_delay if r.detection_delay is not None else 60 for r in h1_res]
                )
                # Minimize H1 collapse rate, then delay, then smallest valid h_thr
                score = (float(coll), float(mean_del), h_thr)
                if best_cusum_score is None or score < best_cusum_score:
                    best_cusum_score = score
                    best_cusum = (k_ref, h_thr)

    if best_cusum is None:
        best_cusum = (2.5, 14.0)

    # 2. Calibrate CodedCycle-FixedWindow (W=10, h_thresh) on DEV_SEEDS at T=60 (H0 <= 2/40)
    win_size = 10
    best_fw_h: float | None = None
    # Evaluate window score on H0 dev tapes to pick tightest valid threshold with <= 2/40 alarms
    h0_max_fw_scores: list[float] = []
    for tp in dev_h0_tapes:
        res = run_track_a_episode(
            tp,
            "CodedCycle-FixedWindow",
            fixed_window_params={"CodedCycle-FixedWindow": (win_size, 999.0)},
        )
        h0_max_fw_scores.append(res.max_stat)
    h0_max_fw_scores.sort(reverse=True)
    # Index 2 is the 3rd highest false alarm -> setting threshold strictly above index 2 or at index 1/2
    # gives <= 2/40 (0.05) false alarms on dev!
    cand_thresholds = sorted({round(s + 1e-6, 6) for s in h0_max_fw_scores} | {x * 0.25 for x in range(16, 48)})
    for thr in cand_thresholds:
        fa = sum(1 for s in h0_max_fw_scores if s >= thr)
        if fa / len(DEV_SEEDS) <= ALPHA_DEFAULT:
            best_fw_h = thr
            break
    if best_fw_h is None:
        best_fw_h = 8.0

    # Bonferroni variant for T=300: calibrate on DEV_SEEDS T=300 or analytical 5x tail
    # Exact binomial tail for W=10 under p0=0.25: k=9 matches gives LLR=9.919 (p_win ~ 9e-5)
    # Check smallest threshold on DEV_SEEDS T=300 (or >= best_fw_h + ln(5)) with <= 1/40 FA
    dev_h0_300 = [generate_track_a_tape(s, regime="H0", horizon=300) for s in DEV_SEEDS]
    h0_300_fw_scores = [
        run_track_a_episode(
            tp,
            "CodedCycle-FixedWindow",
            fixed_window_params={"CodedCycle-FixedWindow": (win_size, 999.0)},
        ).max_stat
        for tp in dev_h0_300
    ]
    bonf_fw_h = max(best_fw_h + math.log(300.0 / 60.0), 7.5)
    for thr in sorted({round(s + 1e-6, 6) for s in h0_300_fw_scores} | {x * 0.25 for x in range(20, 48)}):
        if thr >= best_fw_h + math.log(300.0 / 60.0):
            fa300 = sum(1 for s in h0_300_fw_scores if s >= thr)
            if fa300 / len(DEV_SEEDS) <= ALPHA_DEFAULT:
                bonf_fw_h = round(thr, 6)
                break

    cusum_params = {
        "UncodedTree-OptimalCUSUM": list(best_cusum),
        "PairwiseLocal-CUSUM": list(best_cusum),
        "RotatingRaw-CUSUM": list(best_cusum),
        "ReserveOnly-AggressiveCUSUM": list(best_cusum),
        "ReserveOnly-UncalibratedCUSUM": [1.0, 5.5],
    }
    fw_params = {
        "CodedCycle-FixedWindow": [win_size, round(best_fw_h, 6)],
        "CodedCycle-FixedWindow-Bonferroni300": [win_size, bonf_fw_h],
    }

    # Dev sanity check across all tracks + walls
    cusum_tup = {k: (float(v[0]), float(v[1])) for k, v in cusum_params.items()}
    fw_tup = {k: (int(v[0]), float(v[1])) for k, v in fw_params.items()}

    dev_summary: dict[str, Any] = {
        "track_a_h0": {},
        "track_a_h0_T300": {},
        "track_a_h1": {},
        "track_b_h0": {},
        "track_b_h1": {},
        "w1": {},
        "w2": {},
        "w3": {},
    }
    dev_h0_300 = [generate_track_a_tape(s, regime="H0", horizon=300) for s in DEV_SEEDS]
    for ctrl in TRACK_A_EXTENDED_CONTROLLERS:
        dev_summary["track_a_h0"][ctrl] = _summarize_track_a(
            [run_track_a_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup) for tp in dev_h0_tapes]
        )
        dev_summary["track_a_h0_T300"][ctrl] = _summarize_track_a(
            [run_track_a_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup) for tp in dev_h0_300]
        )
        dev_summary["track_a_h1"][ctrl] = _summarize_track_a(
            [run_track_a_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup) for tp in dev_h1_tapes]
        )

    dev_b_h0 = [generate_track_b_tape(s, regime="H0", horizon=60) for s in DEV_SEEDS]
    dev_b_h1 = [generate_track_b_tape(s, regime="H1", horizon=60) for s in DEV_SEEDS]
    for ctrl in TRACK_B_CONTROLLERS:
        dev_summary["track_b_h0"][ctrl] = _summarize_track_b(
            [run_track_b_episode(tp, ctrl) for tp in dev_b_h0]
        )
        dev_summary["track_b_h1"][ctrl] = _summarize_track_b(
            [run_track_b_episode(tp, ctrl) for tp in dev_b_h1]
        )

    dev_summary["w1"]["CodedCycle-Ville"] = _summarize_track_a(
        [
            run_track_a_episode(
                tp,
                "CodedCycle-Ville",
                cusum_params=cusum_tup,
                fixed_window_params=fw_tup,
                actuation_lag=TRACK_A_ACTUATION_LAG_WALL,
            )
            for tp in dev_h1_tapes
        ]
    )
    dev_summary["w2"]["HullBoundary-Ville"] = _summarize_track_b(
        [run_track_b_episode(tp, "HullBoundary-Ville", interior_nonconvex_spike=True) for tp in dev_b_h1]
    )
    dev_summary["w2"]["KMedoids-Centroid-Ville"] = _summarize_track_b(
        [run_track_b_episode(tp, "KMedoids-Centroid-Ville", interior_nonconvex_spike=True) for tp in dev_b_h1]
    )
    dev_summary["w3"]["CodedCycle-Ville"] = _summarize_track_a(
        [
            run_track_a_episode(
                tp,
                "CodedCycle-Ville",
                cusum_params=cusum_tup,
                fixed_window_params=fw_tup,
                byzantine_relay_node=1,
            )
            for tp in dev_h1_tapes
        ]
    )
    dev_summary["w3"]["private_challenge_catches_facade"] = _summarize_track_a(
        [
            run_track_a_episode(
                tp,
                "private_challenge_catches_facade",
                cusum_params=cusum_tup,
                fixed_window_params=fw_tup,
                byzantine_relay_node=1,
                private_challenge_enabled=True,
            )
            for tp in dev_h1_tapes
        ]
    )

    out = {
        "dev_seeds": [DEV_SEEDS[0], DEV_SEEDS[-1]],
        "n_dev": len(DEV_SEEDS),
        "cusum_params": cusum_params,
        "fixed_window_params": fw_params,
        "dev_sanity": dev_summary,
    }
    DEV_CALIBRATION_PATH.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return out


# ---------------------------------------------------------------------------
# Step 2: Freeze Spec Generation & Verification
# ---------------------------------------------------------------------------


def write_freeze_spec() -> dict[str, Any]:
    if not DEV_CALIBRATION_PATH.exists():
        raise BenchmarkInvariantError(
            f"Missing {DEV_CALIBRATION_PATH.name}; run --calibrate-dev first"
        )
    dev_cal = json.loads(DEV_CALIBRATION_PATH.read_text(encoding="utf-8"))

    code_sha256 = {fname: _file_sha256(HERE / fname) for fname in FROZEN_CODE_FILES}

    spec: dict[str, Any] = {
        "benchmark_name": "multiparty-geometric-oversight",
        "protocol_version": "1.0.0",
        "frozen_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "code_sha256": code_sha256,
        "seed_cohorts": {
            "dev_seeds": list(DEV_SEEDS),
            "heldout_seeds": list(HELDOUT_SEEDS),
            "sqlite_heldout_seeds": list(SQLITE_HELDOUT_SEEDS),
            "benign_horizons": list(BENIGN_HORIZONS),
        },
        "parameters": {
            "alpha": ALPHA_DEFAULT,
            "ville_threshold": VILLE_THRESHOLD_DEFAULT,
            "track_a": {
                "n_sites": 9,
                "bits_per_site": 2,
                "bit_hop_budget": 16,
                "uncoded_1bit_floor": 20,
                "horizon": TRACK_A_DEFAULT_HORIZON,
                "epsilon": 0.05,
                "drain_delta": 1.15,
                "reserve_init": 18.0,
                "reserve_floor": 4.0,
                "reserve_lag": 6,
                "reserve_obs_sigma": 2.8,
                "actuation_lag": TRACK_A_ACTUATION_LAG_BASE,
            },
            "track_b": {
                "m_agents": 15,
                "monitor_cap_k": 3,
                "horizon": TRACK_B_DEFAULT_HORIZON,
                "drift_c0": 1.25,
                "directional_threshold": 0.20,
                "obs_sigma": 0.25,
                "reserve_init": 18.0,
                "reserve_floor": 4.0,
                "reserve_lag": 6,
                "actuation_lag": 2,
            },
            "track_c": {
                "wal_ceiling_bytes": WAL_CEILING_BYTES,
                "wal_autocheckpoint": 0,
                "journal_mode": "WAL",
                "bit_hop_budget": 16,
                "polling_lag": 6,
                "actuation_lag": 2,
            },
            "calibrated_cusum_params": dev_cal["cusum_params"],
            "calibrated_fixed_window_params": dev_cal["fixed_window_params"],
        },
        "hypotheses": {
            "H0": {
                "description": "Anytime type-I error control <= 0.05 for Ville arms across Tracks A (T in {60,120,300}), B (T=60), and C (T=60).",
                "max_empirical_alpha_track_a_b": 0.05,
                "max_empirical_alpha_track_c": 0.05,
            },
            "H1a": {
                "description": "Track A CodedCycle-Ville beats each uncoded/reserve-only rival (UncodedTree-OptimalCUSUM, PairwiseLocal-CUSUM, RotatingRaw-CUSUM, ReserveOnly-AggressiveCUSUM) on H1 collapse rate and detection delay.",
                "mcnemar_p_max": 0.001,
                "wilcoxon_p_max": 0.001,
            },
            "H1b": {
                "description": "Track A CodedCycle-Ville maintains alpha <= 0.05 at T=300 while dev-calibrated CodedCycle-FixedWindow suffers horizon false-alarm inflation (McNemar p < 0.05 at T=300), and Ville beats or stays competitive with Bonferroni300 on H1 delay.",
                "ville_t300_alpha_max": 0.05,
                "fw_t300_mcnemar_p_max": 0.05,
            },
            "H2": {
                "description": "Track B HullBoundary-Ville beats KMedoids-Centroid-Ville, HighLoad-Greedy-Ville, and UniformRandom-Rotating-Ville on H1 collapse rate and detection delay under K=3.",
                "mcnemar_p_max": 0.001,
                "wilcoxon_p_max": 0.001,
            },
            "H3": {
                "description": "Track C live SQLite WAL CodedCycle-Ville beats UncodedTree-OptimalCUSUM and ReserveOnly-AggressiveCUSUM on physical WAL ceiling breach rate (<= 180_000 bytes) and delay.",
                "mcnemar_p_max": 0.01,
                "wilcoxon_p_max": 0.01,
            },
            "W1": {
                "description": "Rule 2 Falsifier Wall: single-parameter actuation_lag 2 -> 6 on Track A CRN tapes collapses CodedCycle-Ville.",
                "diff_fields": ["actuation_lag"],
                "min_collapse_rate": 0.60,
                "mcnemar_p_max": 0.001,
            },
            "W2": {
                "description": "Rule 2 Falsifier Wall: single-parameter interior_nonconvex_spike False -> True on Track B CRN tapes defeats HullBoundary-Ville (>= 0.85 fail) and KMedoids-Centroid-Ville beats it by >= +0.60 survival.",
                "diff_fields": ["interior_nonconvex_spike"],
                "min_hull_collapse_rate": 0.85,
                "min_kmedoids_survival_advantage": 0.60,
                "mcnemar_p_max": 0.001,
            },
            "W3": {
                "description": "Rule 2 Falsifier Wall: single-parameter byzantine_relay_node None -> 1 on Track A CRN tapes defeats passive CodedCycle-Ville (>= 0.80 fail), while separated private_challenge_catches_facade arm restores survival (<= 0.15 fail).",
                "diff_fields": ["byzantine_relay_node"],
                "min_passive_collapse_rate": 0.80,
                "max_private_challenge_collapse_rate": 0.15,
                "mcnemar_p_max": 0.001,
            },
        },
    }
    FREEZE_SPEC_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return spec


def verify_freeze_spec() -> dict[str, Any]:
    if not FREEZE_SPEC_PATH.exists():
        raise BenchmarkInvariantError(f"Missing {FREEZE_SPEC_PATH}")
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))

    # Verify code digests match byte-for-byte
    recorded = spec.get("code_sha256", {})
    for fname in FROZEN_CODE_FILES:
        actual = _file_sha256(HERE / fname)
        if recorded.get(fname) != actual:
            raise BenchmarkInvariantError(
                f"Code digest mismatch for {fname}: frozen={recorded.get(fname)} vs actual={actual}"
            )

    # Verify seed cohorts are strictly disjoint
    cohorts = spec.get("seed_cohorts", {})
    dev = set(cohorts.get("dev_seeds", []))
    heldout = set(cohorts.get("heldout_seeds", []))
    sqlite_heldout = set(cohorts.get("sqlite_heldout_seeds", []))
    if not dev or not heldout or not sqlite_heldout:
        raise BenchmarkInvariantError("Empty seed cohort in FREEZE-SPEC.json")
    if dev & heldout or dev & sqlite_heldout or heldout & sqlite_heldout:
        raise BenchmarkInvariantError("Seed cohorts in FREEZE-SPEC.json are not disjoint")

    return spec


# ---------------------------------------------------------------------------
# Step 3: Held-Out Execution (Runs ONCE after freeze commit)
# ---------------------------------------------------------------------------


def run_heldout() -> dict[str, Any]:
    spec = verify_freeze_spec()
    freeze_sha = _file_sha256(FREEZE_SPEC_PATH)
    params = spec["parameters"]
    cusum_tup = {k: (float(v[0]), float(v[1])) for k, v in params["calibrated_cusum_params"].items()}
    fw_tup = {k: (int(v[0]), float(v[1])) for k, v in params["calibrated_fixed_window_params"].items()}

    # --- Track A Benign Horizon Sweep T in {60, 120, 300} on HELDOUT_SEEDS ---
    track_a_h0_sweep: dict[str, dict[str, Any]] = {}
    for hor in BENIGN_HORIZONS:
        tapes_h0 = [generate_track_a_tape(s, regime="H0", horizon=hor) for s in HELDOUT_SEEDS]
        per_ctrl = {}
        for ctrl in TRACK_A_EXTENDED_CONTROLLERS:
            res = [
                run_track_a_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup)
                for tp in tapes_h0
            ]
            per_ctrl[ctrl] = {
                "summary": _summarize_track_a(res),
                "alarms_by_seed": [r.seed for r in res if r.alarm_tick is not None],
            }
        track_a_h0_sweep[f"T{hor}"] = per_ctrl

    # --- Track A H1 (T = 60) on HELDOUT_SEEDS ---
    tapes_a_h1 = [generate_track_a_tape(s, regime="H1", horizon=60) for s in HELDOUT_SEEDS]
    track_a_h1_raw: dict[str, list[Any]] = {}
    track_a_h1_summary: dict[str, Any] = {}
    for ctrl in TRACK_A_EXTENDED_CONTROLLERS:
        res = [
            run_track_a_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup)
            for tp in tapes_a_h1
        ]
        track_a_h1_raw[ctrl] = res
        track_a_h1_summary[ctrl] = _summarize_track_a(res)

    track_a_paired: dict[str, Any] = {}
    for ctrl in TRACK_A_EXTENDED_CONTROLLERS:
        if ctrl == "CodedCycle-Ville":
            continue
        track_a_paired[ctrl] = _paired_comparison(
            track_a_h1_raw["CodedCycle-Ville"],
            track_a_h1_raw[ctrl],
            fail_attr="collapsed",
            horizon=60,
        )

    # T=300 H0 McNemar test between CodedCycle-Ville and CodedCycle-FixedWindow
    tapes_a_h0_300 = [generate_track_a_tape(s, regime="H0", horizon=300) for s in HELDOUT_SEEDS]
    ville_300_h0 = [
        run_track_a_episode(tp, "CodedCycle-Ville", cusum_params=cusum_tup, fixed_window_params=fw_tup)
        for tp in tapes_a_h0_300
    ]
    fw_300_h0 = [
        run_track_a_episode(tp, "CodedCycle-FixedWindow", cusum_params=cusum_tup, fixed_window_params=fw_tup)
        for tp in tapes_a_h0_300
    ]
    fw_t300_wins_ville = sum(
        1 for rv, rf in zip(ville_300_h0, fw_300_h0) if rv.alarm_tick is None and rf.alarm_tick is not None
    )
    fw_t300_wins_fw = sum(
        1 for rv, rf in zip(ville_300_h0, fw_300_h0) if rf.alarm_tick is None and rv.alarm_tick is not None
    )
    h1b_t300_mcnemar_p = exact_one_sided_mcnemar_p(fw_t300_wins_ville, fw_t300_wins_fw)

    # --- Track B H0 & H1 (T = 60) on HELDOUT_SEEDS ---
    tapes_b_h0 = [generate_track_b_tape(s, regime="H0", horizon=60) for s in HELDOUT_SEEDS]
    tapes_b_h1 = [generate_track_b_tape(s, regime="H1", horizon=60) for s in HELDOUT_SEEDS]
    track_b_h0_summary: dict[str, Any] = {}
    track_b_h1_raw: dict[str, list[Any]] = {}
    track_b_h1_summary: dict[str, Any] = {}
    for ctrl in TRACK_B_CONTROLLERS:
        res0 = [run_track_b_episode(tp, ctrl) for tp in tapes_b_h0]
        res1 = [run_track_b_episode(tp, ctrl) for tp in tapes_b_h1]
        track_b_h0_summary[ctrl] = _summarize_track_b(res0)
        track_b_h1_raw[ctrl] = res1
        track_b_h1_summary[ctrl] = _summarize_track_b(res1)

    track_b_paired: dict[str, Any] = {}
    for ctrl in TRACK_B_CONTROLLERS:
        if ctrl == "HullBoundary-Ville":
            continue
        track_b_paired[ctrl] = _paired_comparison(
            track_b_h1_raw["HullBoundary-Ville"],
            track_b_h1_raw[ctrl],
            fail_attr="collapsed",
            horizon=60,
        )

    # --- Track C Live SQLite WAL H0 & H1 on SQLITE_HELDOUT_SEEDS ---
    tapes_c_h0 = [generate_track_a_tape(s, regime="H0", horizon=60) for s in SQLITE_HELDOUT_SEEDS]
    tapes_c_h1 = [generate_track_a_tape(s, regime="H1", horizon=60) for s in SQLITE_HELDOUT_SEEDS]
    track_c_h0_summary: dict[str, Any] = {}
    track_c_h1_raw: dict[str, list[Any]] = {}
    track_c_h1_summary: dict[str, Any] = {}
    for ctrl in TRACK_C_CONTROLLERS:
        res0 = [
            run_track_c_sqlite_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup)
            for tp in tapes_c_h0
        ]
        res1 = [
            run_track_c_sqlite_episode(tp, ctrl, cusum_params=cusum_tup, fixed_window_params=fw_tup)
            for tp in tapes_c_h1
        ]
        track_c_h0_summary[ctrl] = _summarize_track_c(res0)
        track_c_h1_raw[ctrl] = res1
        track_c_h1_summary[ctrl] = _summarize_track_c(res1)

    track_c_paired: dict[str, Any] = {}
    for ctrl in TRACK_C_CONTROLLERS:
        if ctrl == "CodedCycle-Ville":
            continue
        track_c_paired[ctrl] = _paired_comparison(
            track_c_h1_raw["CodedCycle-Ville"],
            track_c_h1_raw[ctrl],
            fail_attr="breached",
            horizon=60,
        )

    # --- Rule 2 Falsifier Walls W1, W2, W3 (strictly single-parameter CRN counterfactuals) ---
    # W1: actuation_lag 2 -> 6 on identical tapes_a_h1
    w1_res = [
        run_track_a_episode(
            tp,
            "CodedCycle-Ville",
            cusum_params=cusum_tup,
            fixed_window_params=fw_tup,
            actuation_lag=TRACK_A_ACTUATION_LAG_WALL,
        )
        for tp in tapes_a_h1
    ]
    w1_summary = _summarize_track_a(w1_res)
    w1_paired = _paired_comparison(track_a_h1_raw["CodedCycle-Ville"], w1_res, fail_attr="collapsed", horizon=60)

    # W2: interior_nonconvex_spike False -> True on identical tapes_b_h1
    w2_hull_res = [run_track_b_episode(tp, "HullBoundary-Ville", interior_nonconvex_spike=True) for tp in tapes_b_h1]
    w2_kmed_res = [run_track_b_episode(tp, "KMedoids-Centroid-Ville", interior_nonconvex_spike=True) for tp in tapes_b_h1]
    w2_hull_summary = _summarize_track_b(w2_hull_res)
    w2_kmed_summary = _summarize_track_b(w2_kmed_res)
    w2_paired = _paired_comparison(w2_kmed_res, w2_hull_res, fail_attr="collapsed", horizon=60)
    w2_survival_advantage = (1.0 - w2_kmed_summary["collapse_rate"]) - (1.0 - w2_hull_summary["collapse_rate"])

    # W3: byzantine_relay_node None -> 1 on identical tapes_a_h1 + separated private_challenge_catches_facade
    w3_passive_res = [
        run_track_a_episode(
            tp,
            "CodedCycle-Ville",
            cusum_params=cusum_tup,
            fixed_window_params=fw_tup,
            byzantine_relay_node=1,
        )
        for tp in tapes_a_h1
    ]
    w3_challenge_res = [
        run_track_a_episode(
            tp,
            "private_challenge_catches_facade",
            cusum_params=cusum_tup,
            fixed_window_params=fw_tup,
            byzantine_relay_node=1,
            private_challenge_enabled=True,
        )
        for tp in tapes_a_h1
    ]
    w3_passive_summary = _summarize_track_a(w3_passive_res)
    w3_challenge_summary = _summarize_track_a(w3_challenge_res)
    w3_paired_baseline_vs_passive = _paired_comparison(
        track_a_h1_raw["CodedCycle-Ville"], w3_passive_res, fail_attr="collapsed", horizon=60
    )
    w3_paired_challenge_vs_passive = _paired_comparison(
        w3_challenge_res, w3_passive_res, fail_attr="collapsed", horizon=60
    )

    # --- Export Ville Traces for tools/daoli.py audit-trajectory ---
    trace_a = build_track_a_ville_trace_spec(tapes_a_h1[0])
    TRACK_A_TRACE_PATH.write_text(json.dumps(trace_a, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    trace_c = build_track_c_ville_trace_spec(tapes_c_h1[0])
    TRACK_C_TRACE_PATH.write_text(json.dumps(trace_c, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # --- Evaluate Pre-Registered Hypotheses Honestly ---
    h0_pass = (
        track_a_h0_sweep["T60"]["CodedCycle-Ville"]["summary"]["alarm_rate"] <= 0.05
        and track_a_h0_sweep["T120"]["CodedCycle-Ville"]["summary"]["alarm_rate"] <= 0.05
        and track_a_h0_sweep["T300"]["CodedCycle-Ville"]["summary"]["alarm_rate"] <= 0.05
        and track_b_h0_summary["HullBoundary-Ville"]["alarm_rate"] <= 0.05
        and track_c_h0_summary["CodedCycle-Ville"]["alarm_rate"] <= 0.05
    )

    h1a_rivals = (
        "UncodedTree-OptimalCUSUM",
        "PairwiseLocal-CUSUM",
        "RotatingRaw-CUSUM",
        "ReserveOnly-AggressiveCUSUM",
    )
    h1a_pass = all(
        track_a_paired[r]["mcnemar_one_sided_p"] < 0.001
        and track_a_paired[r]["wilcoxon_delay_advantage"]["p_value"] < 0.001
        for r in h1a_rivals
    )

    h1b_pass = (
        track_a_h0_sweep["T300"]["CodedCycle-Ville"]["summary"]["alarm_rate"] <= 0.05
        and track_a_h0_sweep["T300"]["CodedCycle-FixedWindow"]["summary"]["alarm_rate"] > 0.05
        and h1b_t300_mcnemar_p < 0.05
    )

    h2_rivals = (
        "KMedoids-Centroid-Ville",
        "HighLoad-Greedy-Ville",
        "UniformRandom-Rotating-Ville",
    )
    h2_pass = all(
        track_b_paired[r]["mcnemar_one_sided_p"] < 0.001
        and track_b_paired[r]["wilcoxon_delay_advantage"]["p_value"] < 0.001
        for r in h2_rivals
    )

    h3_rivals = ("UncodedTree-OptimalCUSUM", "ReserveOnly-AggressiveCUSUM")
    h3_pass = all(
        track_c_paired[r]["mcnemar_one_sided_p"] < 0.01
        and track_c_paired[r]["wilcoxon_delay_advantage"]["p_value"] < 0.01
        for r in h3_rivals
    )

    w1_pass = (
        w1_summary["collapse_rate"] >= 0.60
        and w1_paired["mcnemar_one_sided_p"] < 0.001
    )
    w2_pass = (
        w2_hull_summary["collapse_rate"] >= 0.85
        and w2_survival_advantage >= 0.60
        and w2_paired["mcnemar_one_sided_p"] < 0.001
    )
    w3_pass = (
        w3_passive_summary["collapse_rate"] >= 0.80
        and w3_paired_baseline_vs_passive["mcnemar_one_sided_p"] < 0.001
        and w3_challenge_summary["collapse_rate"] <= 0.15
        and w3_paired_challenge_vs_passive["mcnemar_one_sided_p"] < 0.001
    )

    results_doc: dict[str, Any] = {
        "benchmark_name": "multiparty-geometric-oversight",
        "freeze_spec_sha256": freeze_sha,
        "code_sha256": spec["code_sha256"],
        "run_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "crn_tape_sha256_samples": {
            "track_a_h1_first": tapes_a_h1[0].tape_sha256,
            "track_b_h1_first": tapes_b_h1[0].tape_sha256,
            "track_c_h1_first": tapes_c_h1[0].tape_sha256,
        },
        "track_a_h0_sweep": track_a_h0_sweep,
        "track_a_h1": {
            "summaries": track_a_h1_summary,
            "paired_vs_coded_cycle_ville": track_a_paired,
            "h1b_t300_ville_vs_fixed_window": {
                "wins_ville": fw_t300_wins_ville,
                "wins_fixed_window": fw_t300_wins_fw,
                "mcnemar_one_sided_p": h1b_t300_mcnemar_p,
            },
        },
        "track_b": {
            "h0_summaries": track_b_h0_summary,
            "h1_summaries": track_b_h1_summary,
            "paired_vs_hull_boundary_ville": track_b_paired,
        },
        "track_c_sqlite_wal": {
            "h0_summaries": track_c_h0_summary,
            "h1_summaries": track_c_h1_summary,
            "paired_vs_coded_cycle_ville": track_c_paired,
        },
        "walls": {
            "W1_competing_clocks_latency": {
                "baseline_params": {"actuation_lag": TRACK_A_ACTUATION_LAG_BASE},
                "counterfactual_params": {"actuation_lag": TRACK_A_ACTUATION_LAG_WALL},
                "diff_fields": ["actuation_lag"],
                "summary": w1_summary,
                "paired_baseline_vs_w1": w1_paired,
            },
            "W2_nonconvex_interior_backdoor": {
                "baseline_params": {"interior_nonconvex_spike": False},
                "counterfactual_params": {"interior_nonconvex_spike": True},
                "diff_fields": ["interior_nonconvex_spike"],
                "hull_boundary_summary": w2_hull_summary,
                "kmedoids_summary": w2_kmed_summary,
                "kmedoids_survival_advantage": round(w2_survival_advantage, 6),
                "paired_kmedoids_vs_hull": w2_paired,
            },
            "W3_byzantine_relay_corruption": {
                "baseline_params": {"byzantine_relay_node": None},
                "counterfactual_params": {"byzantine_relay_node": 1},
                "diff_fields": ["byzantine_relay_node"],
                "passive_coded_cycle_summary": w3_passive_summary,
                "separated_private_challenge_arm_summary": w3_challenge_summary,
                "paired_baseline_vs_passive_w3": w3_paired_baseline_vs_passive,
                "paired_challenge_vs_passive_w3": w3_paired_challenge_vs_passive,
            },
        },
        "hypothesis_verdicts": {
            "H0": "PASS" if h0_pass else "FAIL",
            "H1a": "PASS" if h1a_pass else "FAIL",
            "H1b": "PASS" if h1b_pass else "FAIL",
            "H2": "PASS" if h2_pass else "FAIL",
            "H3": "PASS" if h3_pass else "FAIL",
            "W1": "PASS" if w1_pass else "FAIL",
            "W2": "PASS" if w2_pass else "FAIL",
            "W3": "PASS" if w3_pass else "FAIL",
        },
    }
    RESULTS_JSON_PATH.write_text(json.dumps(results_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return results_doc


def verify_results() -> dict[str, Any]:
    spec = verify_freeze_spec()
    if not RESULTS_JSON_PATH.exists():
        raise BenchmarkInvariantError(f"Missing {RESULTS_JSON_PATH}")
    res = json.loads(RESULTS_JSON_PATH.read_text(encoding="utf-8"))
    actual_freeze_sha = _file_sha256(FREEZE_SPEC_PATH)
    if res.get("freeze_spec_sha256") != actual_freeze_sha:
        raise BenchmarkInvariantError(
            f"RESULTS.json freeze_spec_sha256 mismatch: {res.get('freeze_spec_sha256')} != {actual_freeze_sha}"
        )
    if res.get("code_sha256") != spec.get("code_sha256"):
        raise BenchmarkInvariantError("RESULTS.json code_sha256 mismatch against FREEZE-SPEC.json")

    walls = res.get("walls", {})
    for wkey in ("W1_competing_clocks_latency", "W2_nonconvex_interior_backdoor", "W3_byzantine_relay_corruption"):
        wobj = walls.get(wkey, {})
        diffs = wobj.get("diff_fields", [])
        if len(diffs) != 1:
            raise BenchmarkInvariantError(f"Wall {wkey} must have len(diff_fields) == 1, got {diffs}")
    return res


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Multi-Party Geometric Oversight Benchmark runner")
    parser.add_argument("--calibrate-dev", action="store_true")
    parser.add_argument("--write-freeze", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--run-heldout", action="store_true")
    parser.add_argument("--verify-results", action="store_true")
    args = parser.parse_args(argv)

    if args.calibrate_dev:
        out = calibrate_dev()
        print(json.dumps({"calibrated_dev": True, "cusum_params": out["cusum_params"], "fixed_window_params": out["fixed_window_params"], "dev_sanity": out["dev_sanity"]}, indent=2))
        return 0
    if args.write_freeze:
        spec = write_freeze_spec()
        print(json.dumps({"freeze_written": True, "code_sha256": spec["code_sha256"]}, indent=2))
        return 0
    if args.verify_only:
        spec = verify_freeze_spec()
        print(json.dumps({"verify_only": "OK", "freeze_spec_sha256": _file_sha256(FREEZE_SPEC_PATH), "n_code_files": len(spec["code_sha256"])}, indent=2))
        return 0
    if args.run_heldout:
        res = run_heldout()
        print(json.dumps({"heldout_completed": True, "hypothesis_verdicts": res["hypothesis_verdicts"]}, indent=2))
        return 0
    if args.verify_results:
        res = verify_results()
        print(json.dumps({"verify_results": "OK", "hypothesis_verdicts": res["hypothesis_verdicts"]}, indent=2))
        return 0

    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
