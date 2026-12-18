#!/usr/bin/env python3
"""Leg A scorer for Q4-COMPOUNDING-LOCKIN-V1 (`CompoundingLockIn.lean` Part I).

Tests `CompoundingLockIn.lean` deterministic threshold (`reinvest > counterStep`)
and `defectVisibleStillLocks` against Rival R1 (participant exit / mean reversion)
and Rival R2 (exogenous protocol/hardware/regulatory shocks) on real public weekly
Bitcoin mining pool hashrate shares fetched from `mempool.space` (`2013-01-07` to
`2026-12-14`, pre-split at the `2020-05-11` halving).

Pure Python stdlib; exact Fraction/Decimal/int arithmetic; zero floats; zero bare asserts.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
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
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
REPORT_PATH = HERE / "results" / "leg_a_public_lockin_report.json"

QUANT_4DP = Decimal("0.0001")
QUANT_6DP = Decimal("0.000001")
WEEK_SECONDS = 7 * 86400


@dataclass(frozen=True)
class WeekSnapshot:
    ts: int
    date_utc: str
    split: str
    top1_pool: str
    top1_share: Fraction
    top2_pool: str
    top2_share: Fraction
    top2_combined_share: Fraction
    lead_margin: Fraction
    hhi_identified: Fraction
    unknown_share: Fraction
    identified_shares: dict[str, Fraction]
    is_halving_window: bool
    is_diff_shock_window: bool
    is_exogenous_shock_window: bool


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
    manifest = json.loads(freeze_path.read_text(encoding="utf-8"), parse_float=Decimal)
    locked = manifest.get("locked_data_sha256", {})
    if not locked:
        raise ValueError("FREEZE-SPEC.json has empty locked_data_sha256")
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


def exact_two_sided_binomial_p(k_success: int, n_total: int) -> Fraction:
    """Exact two-sided binomial p-value under H0: p = 1/2."""
    if n_total <= 0:
        return Fraction(1, 1)
    k = min(k_success, n_total - k_success)
    tail = sum(math.comb(n_total, i) for i in range(k + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << n_total))


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value for discordant pairs (b, c)."""
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    return exact_two_sided_binomial_p(min(b, c), n)


def ts_to_date(ts: int) -> str:
    return datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%d")


def load_weekly_series(
    freeze_path: Path,
    manifest: dict[str, Any],
) -> list[WeekSnapshot]:
    rules = manifest["leg_a_rules"]
    start_ts = int(rules["start_ts"])
    split_ts = int(rules["split_ts"])
    end_ts = int(rules["end_ts"])
    halving_ts = [int(x) for x in rules["halving_timestamps"]]
    halving_win_sec = int(rules["halving_window_weeks"]) * WEEK_SECONDS
    diff_shock_lim = Fraction(rules["diff_shock_abs_ratio_ge"])
    diff_win_sec = int(rules["diff_shock_window_weeks"]) * WEEK_SECONDS

    raw_dir = freeze_path.parent / "data" / "raw"
    diff_raw = json.loads(
        (raw_dir / "difficulty_adjustments.json").read_text(encoding="utf-8"),
        parse_float=Decimal,
    )
    shock_diff_times: list[int] = []
    for row in diff_raw:
        d_ts = int(row[0])
        adj = Fraction(str(row[3]))
        if abs(adj - Fraction(1, 1)) >= diff_shock_lim:
            shock_diff_times.append(d_ts)

    by_ts: dict[int, dict[str, Fraction]] = {}
    for pool_file in sorted((raw_dir / "pools").glob("*.json")):
        slug = pool_file.stem
        rows = json.loads(pool_file.read_text(encoding="utf-8"), parse_float=Decimal)
        for item in rows:
            ts = int(item["timestamp"])
            if ts < start_ts or ts > end_ts:
                continue
            share = Fraction(str(item["share"]))
            if ts not in by_ts:
                by_ts[ts] = {}
            by_ts[ts][slug] = share

    snapshots: list[WeekSnapshot] = []
    for ts in sorted(by_ts.keys()):
        shares = by_ts[ts]
        unknown_share = shares.get("unknown", Fraction(0, 1))
        identified = {k: v for k, v in shares.items() if k != "unknown" and v > Fraction(0, 1)}
        ranked = sorted(identified.items(), key=lambda kv: (-kv[1], kv[0]))
        top1_pool, top1_share = ranked[0] if ranked else ("none", Fraction(0, 1))
        top2_pool, top2_share = ranked[1] if len(ranked) > 1 else ("none", Fraction(0, 1))
        hhi = sum((v * v for v in identified.values()), Fraction(0, 1))
        is_halving = any(abs(ts - h) <= halving_win_sec for h in halving_ts)
        is_diff = any(abs(ts - d) <= diff_win_sec for d in shock_diff_times)
        split = "calibration_2013_2020" if ts < split_ts else "held_out_2020_2026"
        snapshots.append(
            WeekSnapshot(
                ts=ts,
                date_utc=ts_to_date(ts),
                split=split,
                top1_pool=top1_pool,
                top1_share=top1_share,
                top2_pool=top2_pool,
                top2_share=top2_share,
                top2_combined_share=top1_share + top2_share,
                lead_margin=top1_share - top2_share,
                hhi_identified=hhi,
                unknown_share=unknown_share,
                identified_shares=identified,
                is_halving_window=is_halving,
                is_diff_shock_window=is_diff,
                is_exogenous_shock_window=(is_halving or is_diff),
            )
        )
    return snapshots


def evaluate_threshold_episodes(
    snapshots: Sequence[WeekSnapshot],
    theta_warn: Fraction,
    split_filter: str | None = None,
) -> dict[str, Any]:
    """Track every contiguous crossing of `top1_share >= theta_warn` and test permanent absorption."""
    n = len(snapshots)
    episodes: list[dict[str, Any]] = []
    idx = 0
    while idx < n:
        snap = snapshots[idx]
        if split_filter is not None and snap.split != split_filter:
            idx += 1
            continue
        if snap.top1_share < theta_warn:
            idx += 1
            continue
        # Start of a contiguous above-threshold episode for `pool`
        pool = snap.top1_pool
        start_idx = idx
        peak_share = snap.top1_share
        peak_date = snap.date_utc
        j = idx
        while j < n:
            cur = snapshots[j]
            if split_filter is not None and cur.split != split_filter:
                break
            if cur.top1_pool != pool or cur.top1_share < theta_warn:
                break
            if cur.top1_share > peak_share:
                peak_share = cur.top1_share
                peak_date = cur.date_utc
            j += 1
        end_idx = j - 1
        # Check if episode ended inside the observed window (exit below threshold or rank loss)
        reverted_within_window = j < n and (
            split_filter is None or snapshots[j].split == split_filter
        )
        # Compute 26w and 52w future share of the SAME pool from entry week `start_idx`
        share_26w = (
            snapshots[start_idx + 26].identified_shares.get(pool, Fraction(0, 1))
            if start_idx + 26 < n
            else None
        )
        share_52w = (
            snapshots[start_idx + 52].identified_shares.get(pool, Fraction(0, 1))
            if start_idx + 52 < n
            else None
        )
        episodes.append({
            "pool": pool,
            "start_date": snap.date_utc,
            "end_date": snapshots[end_idx].date_utc,
            "duration_weeks": end_idx - start_idx + 1,
            "entry_share": fmt_frac(snap.top1_share),
            "peak_share": fmt_frac(peak_share),
            "peak_date": peak_date,
            "reverted_below_threshold_or_lost_rank": reverted_within_window,
            "same_pool_share_at_26w": fmt_frac(share_26w) if share_26w is not None else None,
            "same_pool_share_at_52w": fmt_frac(share_52w) if share_52w is not None else None,
        })
        idx = j

    n_episodes = len(episodes)
    n_reverted = sum(1 for e in episodes if e["reverted_below_threshold_or_lost_rank"])
    max_streak_weeks = max((e["duration_weeks"] for e in episodes), default=0)
    return {
        "theta_warn_exact": frac_str(theta_warn),
        "theta_warn_decimal": fmt_frac(theta_warn),
        "n_episodes": n_episodes,
        "n_reverted_or_lost_rank": n_reverted,
        "n_persisted_to_split_end": n_episodes - n_reverted,
        "max_contiguous_weeks_above_threshold": max_streak_weeks,
        "episodes": episodes,
    }


def evaluate_rival_r1_blocks(
    snapshots: Sequence[WeekSnapshot],
    theta_warn: Fraction,
    horizon_weeks: int,
    block_step_weeks: int,
    split_filter: str | None = None,
) -> dict[str, Any]:
    """Compare Compounding Persistence (predict Δ >= 0) vs Rival R1 Exit/Mean-Reversion (predict Δ < 0)
    on non-overlapping `block_step_weeks`-spaced weeks where `top1_share >= theta_warn`."""
    n = len(snapshots)
    warning_indices = [
        i
        for i in range(n - horizon_weeks)
        if snapshots[i].top1_share >= theta_warn
        and (split_filter is None or snapshots[i].split == split_filter)
    ]
    # All warning weeks (descriptive)
    all_deltas: list[Fraction] = []
    all_reverted = 0
    for i in warning_indices:
        pool = snapshots[i].top1_pool
        cur_s = snapshots[i].top1_share
        fut_s = snapshots[i + horizon_weeks].identified_shares.get(pool, Fraction(0, 1))
        delta = fut_s - cur_s
        all_deltas.append(delta)
        if fut_s < theta_warn or snapshots[i + horizon_weeks].top1_pool != pool:
            all_reverted += 1

    # Non-overlapping block sample (independent spacing >= block_step_weeks)
    block_indices: list[int] = []
    last_taken = -block_step_weeks - 1
    for i in warning_indices:
        if i - last_taken >= block_step_weeks:
            block_indices.append(i)
            last_taken = i

    comp_correct = 0  # Compounding predicts fut_s >= cur_s (non-negative drift)
    r1_correct = 0    # Rival R1 predicts fut_s < cur_s (mean reversion / exit)
    block_deltas: list[Fraction] = []
    block_below_theta = 0
    for i in block_indices:
        pool = snapshots[i].top1_pool
        cur_s = snapshots[i].top1_share
        fut_s = snapshots[i + horizon_weeks].identified_shares.get(pool, Fraction(0, 1))
        delta = fut_s - cur_s
        block_deltas.append(delta)
        if delta >= Fraction(0, 1):
            comp_correct += 1
        else:
            r1_correct += 1
        if fut_s < theta_warn or snapshots[i + horizon_weeks].top1_pool != pool:
            block_below_theta += 1

    n_blocks = len(block_indices)
    mean_all_delta = (
        sum(all_deltas, Fraction(0, 1)) / Fraction(len(all_deltas), 1)
        if all_deltas
        else Fraction(0, 1)
    )
    mean_block_delta = (
        sum(block_deltas, Fraction(0, 1)) / Fraction(n_blocks, 1)
        if n_blocks
        else Fraction(0, 1)
    )
    # Paired exact McNemar comparing R1 vs Compounding (since complementary, b=r1_correct, c=comp_correct)
    mcnemar_p = exact_mcnemar_two_sided(r1_correct, comp_correct)
    return {
        "theta_warn_exact": frac_str(theta_warn),
        "horizon_weeks": horizon_weeks,
        "n_all_warning_weeks": len(warning_indices),
        "all_warning_mean_delta": fmt_frac(mean_all_delta, QUANT_6DP),
        "all_warning_reverted_below_theta_or_rank_loss": all_reverted,
        "n_non_overlapping_blocks": n_blocks,
        "block_compounding_correct_nonneg": comp_correct,
        "block_r1_correct_neg_drift": r1_correct,
        "block_reverted_below_theta_or_rank_loss": block_below_theta,
        "block_mean_delta": fmt_frac(mean_block_delta, QUANT_6DP),
        "mcnemar_r1_vs_compounding_p_exact": frac_str(mcnemar_p),
        "mcnemar_r1_vs_compounding_p": fmt_frac(mcnemar_p, QUANT_6DP),
    }


def evaluate_rival_r2_shocks(
    snapshots: Sequence[WeekSnapshot],
    split_filter: str | None = None,
) -> dict[str, Any]:
    """Test smooth additive compounding vs Rival R2 (exogenous shock concentration)."""
    step_abs_deltas: list[tuple[bool, Fraction, bool, bool]] = []
    # Tuple: (is_shock, abs_delta_same_leader, leader_flipped, leader_grew_strictly)
    for i in range(len(snapshots) - 1):
        cur = snapshots[i]
        nxt = snapshots[i + 1]
        if split_filter is not None and cur.split != split_filter:
            continue
        cur_leader = cur.top1_pool
        cur_share = cur.top1_share
        nxt_same_share = nxt.identified_shares.get(cur_leader, Fraction(0, 1))
        delta = nxt_same_share - cur_share
        flipped = nxt.top1_pool != cur_leader
        # A transition belongs to an exogenous shock window if either endpoint is in one
        in_shock = cur.is_exogenous_shock_window or nxt.is_exogenous_shock_window
        step_abs_deltas.append((in_shock, abs(delta), flipped, delta > Fraction(0, 1)))

    n_steps = len(step_abs_deltas)
    n_pos_steps = sum(1 for _, _, _, grew in step_abs_deltas if grew)
    n_flips_total = sum(1 for _, _, fl, _ in step_abs_deltas if fl)

    shock_steps = [x for x in step_abs_deltas if x[0]]
    calm_steps = [x for x in step_abs_deltas if not x[0]]

    mean_abs_shock = (
        sum((x[1] for x in shock_steps), Fraction(0, 1)) / Fraction(len(shock_steps), 1)
        if shock_steps
        else Fraction(0, 1)
    )
    mean_abs_calm = (
        sum((x[1] for x in calm_steps), Fraction(0, 1)) / Fraction(len(calm_steps), 1)
        if calm_steps
        else Fraction(0, 1)
    )
    flip_rate_shock = (
        Fraction(sum(1 for x in shock_steps if x[2]), len(shock_steps))
        if shock_steps
        else Fraction(0, 1)
    )
    flip_rate_calm = (
        Fraction(sum(1 for x in calm_steps if x[2]), len(calm_steps))
        if calm_steps
        else Fraction(0, 1)
    )

    # Top-5% largest single-week leader share moves
    sorted_deltas = sorted((x[1] for x in step_abs_deltas), reverse=True)
    top5_count = max(1, n_steps // 20)
    top5_cutoff = sorted_deltas[top5_count - 1] if sorted_deltas else Fraction(0, 1)
    top5_in_shock = sum(1 for x in step_abs_deltas if x[1] >= top5_cutoff and x[0])
    top5_total = sum(1 for x in step_abs_deltas if x[1] >= top5_cutoff)
    shock_base_rate = Fraction(len(shock_steps), n_steps) if n_steps else Fraction(0, 1)
    top5_shock_share = Fraction(top5_in_shock, top5_total) if top5_total else Fraction(0, 1)
    enrichment = (
        top5_shock_share / shock_base_rate
        if shock_base_rate > Fraction(0, 1)
        else Fraction(0, 1)
    )

    pos_frac = Fraction(n_pos_steps, n_steps) if n_steps else Fraction(0, 1)
    return {
        "n_weekly_transitions": n_steps,
        "n_strictly_positive_leader_steps": n_pos_steps,
        "positive_step_fraction_exact": frac_str(pos_frac),
        "positive_step_fraction": fmt_frac(pos_frac),
        "n_leader_rank_turnovers": n_flips_total,
        "n_shock_window_steps": len(shock_steps),
        "n_calm_window_steps": len(calm_steps),
        "shock_base_rate": fmt_frac(shock_base_rate),
        "mean_abs_delta_shock": fmt_frac(mean_abs_shock, QUANT_6DP),
        "mean_abs_delta_calm": fmt_frac(mean_abs_calm, QUANT_6DP),
        "rank_turnover_rate_shock": fmt_frac(flip_rate_shock),
        "rank_turnover_rate_calm": fmt_frac(flip_rate_calm),
        "top5pct_jump_cutoff": fmt_frac(top5_cutoff),
        "top5pct_jumps_total": top5_total,
        "top5pct_jumps_in_shock_window": top5_in_shock,
        "top5pct_shock_enrichment_exact": frac_str(enrichment),
        "top5pct_shock_enrichment": fmt_frac(enrichment),
    }


def run_evaluation(freeze_path: Path = FREEZE_PATH) -> dict[str, Any]:
    manifest = verify_freeze_manifest(freeze_path)
    rules = manifest["leg_a_rules"]
    snapshots = load_weekly_series(freeze_path, manifest)

    theta_primary = Fraction(rules["theta_warn_primary"])
    theta_sens = [Fraction(x) for x in rules["theta_warn_sensitivities"]]
    block_step = int(rules["block_step_weeks"])
    alpha_lt = Fraction(rules["mcnemar_alpha_lt"])
    min_pos_frac = Fraction(rules["min_positive_step_fraction"])
    r2_enrich_thresh = Fraction(rules["r2_shock_enrichment_threshold"])

    calib_snaps = [s for s in snapshots if s.split == "calibration_2013_2020"]
    held_snaps = [s for s in snapshots if s.split == "held_out_2020_2026"]

    # Episodes across full series & splits
    episodes_all_1_3 = evaluate_threshold_episodes(snapshots, theta_primary, split_filter=None)
    episodes_calib_1_3 = evaluate_threshold_episodes(snapshots, theta_primary, split_filter="calibration_2013_2020")
    episodes_held_1_3 = evaluate_threshold_episodes(snapshots, theta_primary, split_filter="held_out_2020_2026")
    episodes_all_1_4 = evaluate_threshold_episodes(snapshots, theta_sens[0], split_filter=None)
    episodes_held_1_4 = evaluate_threshold_episodes(snapshots, theta_sens[0], split_filter="held_out_2020_2026")
    episodes_all_2_5 = evaluate_threshold_episodes(snapshots, theta_sens[1], split_filter=None)

    # Rival R1 non-overlapping block tests (h = 26w)
    r1_calib_1_3 = evaluate_rival_r1_blocks(snapshots, theta_primary, 26, block_step, "calibration_2013_2020")
    r1_held_1_3 = evaluate_rival_r1_blocks(snapshots, theta_primary, 26, block_step, "held_out_2020_2026")
    r1_all_1_3 = evaluate_rival_r1_blocks(snapshots, theta_primary, 26, block_step, None)
    r1_calib_1_4 = evaluate_rival_r1_blocks(snapshots, theta_sens[0], 26, block_step, "calibration_2013_2020")
    r1_held_1_4 = evaluate_rival_r1_blocks(snapshots, theta_sens[0], 26, block_step, "held_out_2020_2026")
    r1_all_1_4 = evaluate_rival_r1_blocks(snapshots, theta_sens[0], 26, block_step, None)

    # Rival R2 shock concentration tests
    r2_calib = evaluate_rival_r2_shocks(snapshots, "calibration_2013_2020")
    r2_held = evaluate_rival_r2_shocks(snapshots, "held_out_2020_2026")
    r2_all = evaluate_rival_r2_shocks(snapshots, None)

    # Evaluate honest verdict flags per pre-registered rules
    premise_triggers: list[str] = []
    defeat_triggers: list[str] = []

    if episodes_all_1_3["n_reverted_or_lost_rank"] > 0:
        premise_triggers.append("primary_1_3_irreversible_absorption_violated")
    if episodes_held_1_4["n_reverted_or_lost_rank"] > 0:
        premise_triggers.append("held_out_1_4_irreversible_absorption_violated")
    if Fraction(r2_held["positive_step_fraction_exact"]) < min_pos_frac:
        premise_triggers.append("held_out_positive_step_fraction_below_2_3")

    # R1 defeat checks (out-of-time 1/4 high-N and full-series 1/3 or 1/4)
    if (
        r1_held_1_4["block_r1_correct_neg_drift"] > r1_held_1_4["block_compounding_correct_nonneg"]
        and Fraction(r1_held_1_4["mcnemar_r1_vs_compounding_p_exact"]) < alpha_lt
    ):
        defeat_triggers.append("r1_defeated_compounding_held_out_1_4")
    if (
        r1_all_1_3["block_r1_correct_neg_drift"] > r1_all_1_3["block_compounding_correct_nonneg"]
        and Fraction(r1_all_1_3["mcnemar_r1_vs_compounding_p_exact"]) < alpha_lt
    ):
        defeat_triggers.append("r1_defeated_compounding_full_1_3")
    if Fraction(r2_held["top5pct_shock_enrichment_exact"]) >= r2_enrich_thresh:
        defeat_triggers.append("r2_exogenous_shock_enrichment_held_out_ge_1_5x")

    if defeat_triggers and premise_triggers:
        verdict = "PREMISE_REJECTED_AND_DEFEATED"
    elif defeat_triggers:
        verdict = "DEFEATED"
    elif premise_triggers:
        verdict = "PREMISE_REJECTED"
    else:
        verdict = "PASS"

    # Key historical & out-of-time summary metrics
    def period_summary(snaps: Sequence[WeekSnapshot]) -> dict[str, Any]:
        top1_shares = [s.top1_share for s in snaps]
        top2_shares = [s.top2_combined_share for s in snaps]
        hhis = [s.hhi_identified for s in snaps]
        unk = [s.unknown_share for s in snaps]
        n_s = Fraction(len(snaps), 1)
        return {
            "n_weeks": len(snaps),
            "start_date": snaps[0].date_utc,
            "end_date": snaps[-1].date_utc,
            "mean_top1_share": fmt_frac(sum(top1_shares, Fraction(0, 1)) / n_s),
            "max_top1_share": fmt_frac(max(top1_shares)),
            "mean_top2_combined_share": fmt_frac(sum(top2_shares, Fraction(0, 1)) / n_s),
            "max_top2_combined_share": fmt_frac(max(top2_shares)),
            "mean_hhi_identified": fmt_frac(sum(hhis, Fraction(0, 1)) / n_s),
            "mean_unknown_share": fmt_frac(sum(unk, Fraction(0, 1)) / n_s),
            "weeks_top1_ge_1_3": sum(1 for x in top1_shares if x >= Fraction(1, 3)),
            "weeks_top1_ge_1_4": sum(1 for x in top1_shares if x >= Fraction(1, 4)),
            "weeks_top2_ge_1_2": sum(1 for x in top2_shares if x >= Fraction(1, 2)),
        }

    return {
        "schema": "Q4-COMPOUNDING-LOCKIN-V1-LEG-A-REPORT",
        "verdict": verdict,
        "premise_triggers": premise_triggers,
        "defeat_triggers": defeat_triggers,
        "freeze_manifest_sha256": sha256_file(freeze_path),
        "dataset_summary": {
            "calibration_2013_2020": period_summary(calib_snaps),
            "held_out_2020_2026": period_summary(held_snaps),
            "full_2013_2026": period_summary(snapshots),
        },
        "episodes": {
            "full_theta_1_3": episodes_all_1_3,
            "calibration_theta_1_3": episodes_calib_1_3,
            "held_out_theta_1_3": episodes_held_1_3,
            "full_theta_1_4": episodes_all_1_4,
            "held_out_theta_1_4": episodes_held_1_4,
            "full_theta_2_5": episodes_all_2_5,
        },
        "rival_r1_mean_reversion_26w": {
            "calibration_theta_1_3": r1_calib_1_3,
            "held_out_theta_1_3": r1_held_1_3,
            "full_theta_1_3": r1_all_1_3,
            "calibration_theta_1_4": r1_calib_1_4,
            "held_out_theta_1_4": r1_held_1_4,
            "full_theta_1_4": r1_all_1_4,
        },
        "rival_r2_exogenous_shocks": {
            "calibration_2013_2020": r2_calib,
            "held_out_2020_2026": r2_held,
            "full_2013_2026": r2_all,
        },
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Q4 Leg A public mining-pool lock-in test.")
    parser.add_argument("--write", action="store_true", help="Write results/leg_a_public_lockin_report.json.")
    parser.add_argument("--check", action="store_true", help="Verify frozen manifest and saved report match.")
    args = parser.parse_args(argv)

    report = run_evaluation()
    if args.write:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.check:
        if not REPORT_PATH.is_file():
            sys.stderr.write(f"Missing saved Leg A report: {REPORT_PATH}\n")
            return 1
        on_disk = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
        if on_disk != report:
            sys.stderr.write("Saved Leg A report differs from deterministic recomputation.\n")
            return 1

    summary = {
        "verdict": report["verdict"],
        "premise_triggers": report["premise_triggers"],
        "defeat_triggers": report["defeat_triggers"],
        "held_out_weeks": report["dataset_summary"]["held_out_2020_2026"]["n_weeks"],
        "held_out_r1_1_4": report["rival_r1_mean_reversion_26w"]["held_out_theta_1_4"],
        "held_out_r2": report["rival_r2_exogenous_shocks"]["held_out_2020_2026"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
