"""Prospective Real-Engine Test (Round 3 / Batch 4): Decoupled Backpressure vs Eviction SQLite WAL.

AI-written (Hardcore Empirical Closed Loop Round 3, 26 November 2026).
Pure Python 3.11 stdlib (``sqlite3``, ``hashlib``, ``json``, ``math``, ``random``, ``shutil``,
``subprocess``, ``tempfile``).

DOES NOT modify Round-1/Round-2 frozen runners or saved results.
Tests ``ville_decoupled_v4`` (separating Stage-1 reversible writer backpressure from Stage-2
reader eviction via deterministic 3-consecutive-stall persistence + 5-step emergency reserve)
against Batch 3 baselines on two disjoint unseen 40-seed cohorts:
1. ``batch4_stationary`` (seeds 4001..4040)
2. ``batch4_regime_shift`` (seeds 4101..4140, abrupt t=25 jump 8..14 -> 15..22, p_burst 0.25 -> 0.40)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import shutil
import sqlite3
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from computed_ledger import (  # noqa: E402
    PremiseEvidenceBundle,
    SequentialStreamEvidence,
    VilleEProcess,
    build_computed_ledger,
)

HORIZON_TICKS = 60
PAGE_SIZE_BYTES = 4096
PAYLOAD_BYTES = 1800
WAL_BUDGET_BYTES = 165_000
WAL_HIGH_WATERMARK_BYTES = 115_000
THROTTLED_QUOTA = 1
ACTUATION_LATENCY_TICKS = 3
CONSECUTIVE_STALL_EVICT_THRESHOLD = 3
EVICT_RESERVE_STEPS = ACTUATION_LATENCY_TICKS + 2
V2_FIXED_RATE_BYTES = 32_000
V2_RESERVE_BYTES = ACTUATION_LATENCY_TICKS * V2_FIXED_RATE_BYTES
REGIME_SHIFT_TICK = 25

PILOT_B4_SEEDS = list(range(21, 27))
BATCH4_STATIONARY_SEEDS = list(range(4001, 4041))
BATCH4_REGIME_SHIFT_SEEDS = list(range(4101, 4141))
PRIOR_EXCLUDED_SEEDS = (
    set(range(1, 21))
    | set(range(1001, 1041))
    | set(range(2001, 2041))
    | set(range(3001, 3041))
    | set(range(3101, 3141))
)

B4_CONTROLLERS: tuple[str, ...] = (
    "wal_size_only",
    "checkpoint_immediate",
    "ville_actuation_aware_v2",
    "ville_queue_headroom_v3b",
    "ville_decoupled_v4",
)
VALID_B4_MODES: tuple[str, ...] = ("pilot_b4", "batch4_stationary", "batch4_regime_shift")
EXPECTED_SQLITE_VERSION = "3.54.0"
CANONICAL_MANIFEST_REL = "experiments/empirical-closed-loop/freeze_manifest_batch4.json"
REQUIRED_FROZEN_SOURCES: tuple[str, ...] = (
    "experiments/empirical-closed-loop/PROTOCOL-BATCH4.md",
    "experiments/empirical-closed-loop/prospective_sqlite_wal_b4.py",
    "experiments/empirical-closed-loop/computed_ledger.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/__init__.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/diagnostics.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/double_kernel.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/examples.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/observational_fidelity.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/oplax_history.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py",
    "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
)


def exact_one_sided_sign_test_p(n_wins: int, n_losses: int) -> float:
    """Exact binomial one-sided p-value (dropping ties) for H1: wins > losses."""
    n = n_wins + n_losses
    if n == 0:
        return 1.0
    return sum(math.comb(n, i) for i in range(n_wins, n + 1)) / (2**n)


def generate_b4_schedule(seed: int, mode: str, horizon: int = HORIZON_TICKS) -> list[dict[str, Any]]:
    """Deterministic arrival + non-overlapping reader schedule matching Batch 1-3 distributions."""
    if mode not in VALID_B4_MODES:
        raise ValueError(f"Unsupported mode {mode!r}")
    if mode == "pilot_b4" and seed not in PILOT_B4_SEEDS:
        raise ValueError(f"pilot_b4 schedule requires seed in {PILOT_B4_SEEDS}; got {seed}")
    is_shift = mode == "batch4_regime_shift" or (mode == "pilot_b4" and seed % 2 == 0)
    prefix = "ecl_sqlite_wal_b3_shift" if is_shift else "ecl_sqlite_wal_v2"
    rng = random.Random(f"{prefix}/{seed}")
    schedule: list[dict[str, Any]] = []
    cooldown = 0
    for t in range(horizon):
        if is_shift and t >= REGIME_SHIFT_TICK:
            arrivals = rng.randint(15, 22) if rng.random() < 0.40 else rng.randint(2, 4)
        else:
            arrivals = rng.randint(8, 14) if rng.random() < 0.25 else rng.randint(1, 3)

        if cooldown > 0:
            reader_dur = 0
            reader_kind = "none"
            cooldown -= 1
        else:
            u = rng.random()
            if u < 0.18:
                reader_dur = rng.randint(6, 12)
                reader_kind = "long_pin"
            elif u < 0.42:
                reader_dur = rng.randint(2, 3)
                reader_kind = "short_transient"
            else:
                reader_dur = 0
                reader_kind = "none"
            if reader_dur > 0:
                cooldown = reader_dur + 1
        schedule.append(
            {
                "tick": t,
                "arrivals": arrivals,
                "reader_dur": reader_dur,
                "reader_kind": reader_kind,
            }
        )
    return schedule


def _decide_controller_b4(
    ctrl_name: str,
    *,
    wal_bytes: int,
    busy: int,
    log_frames: int,
    ckpt_frames: int,
    pending_queue: int,
    ville_observations: list[float],
    ville_engine: VilleEProcess,
    consecutive_stalls: int,
    est_bytes_per_row: float,
    max_throttled_step_bytes: int,
    max_seen_burst_rows: int,
) -> tuple[bool, bool, str, int]:
    """Causal per-tick decision returning ``(throttle, sig_yield, reason, next_consecutive_stalls)``."""
    is_stalled = (busy == 1) or (log_frames > 0 and ckpt_frames < log_frames)
    next_stalls = (consecutive_stalls + 1) if is_stalled else 0

    if ctrl_name == "wal_size_only":
        alarm = wal_bytes >= WAL_HIGH_WATERMARK_BYTES
        return alarm, alarm, ("wal_bytes>=high_wm" if alarm else "ok"), next_stalls

    if ctrl_name == "checkpoint_immediate":
        return is_stalled, is_stalled, ("checkpoint_stalled_immediate" if is_stalled else "ok"), next_stalls

    if ctrl_name == "ville_actuation_aware_v2":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear", 0
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        if is_stalled and wal_bytes >= (WAL_BUDGET_BYTES - V2_RESERVE_BYTES):
            return True, True, "v2_fixed_reserve_triggered", next_stalls
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}", next_stalls
        return False, False, "ville_and_headroom_ok", next_stalls

    if ctrl_name == "ville_queue_headroom_v3b":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear", 0
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        rows_now = max(pending_queue, max_seen_burst_rows)
        burst_reserve = int(math.ceil(rows_now * est_bytes_per_row))
        reserve = burst_reserve + ACTUATION_LATENCY_TICKS * max_throttled_step_bytes
        if is_stalled and wal_bytes + reserve >= WAL_BUDGET_BYTES:
            return True, True, f"v3b_queue_reserve_{reserve}", next_stalls
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}", next_stalls
        return False, False, "v3b_ok", next_stalls

    if ctrl_name == "ville_decoupled_v4":
        if not is_stalled:
            return False, False, "stall_clear", 0
        rows_now = max(pending_queue, max_seen_burst_rows)
        burst_reserve = int(math.ceil(rows_now * est_bytes_per_row))
        latency_reserve = ACTUATION_LATENCY_TICKS * max_throttled_step_bytes
        stage1_throttle = wal_bytes + burst_reserve + latency_reserve >= WAL_BUDGET_BYTES
        evict_reserve = EVICT_RESERVE_STEPS * max_throttled_step_bytes
        persist_evict = next_stalls >= CONSECUTIVE_STALL_EVICT_THRESHOLD
        emergency_evict = wal_bytes + evict_reserve >= WAL_BUDGET_BYTES
        stage2_yield = persist_evict or emergency_evict
        throttle_out = stage1_throttle or stage2_yield
        if persist_evict:
            reason = f"v4_consecutive_stalls_{next_stalls}"
        elif emergency_evict:
            reason = f"v4_evict_reserve_{evict_reserve}"
        elif stage1_throttle:
            reason = f"v4_stage1_throttle_{burst_reserve + latency_reserve}"
        else:
            reason = "v4_ok"
        return throttle_out, stage2_yield, reason, next_stalls

    raise ValueError(f"Unknown B4 controller {ctrl_name!r}")


_ISSUED_FREEZE_TOKENS_B4: dict[int, tuple[object, str, str, str]] = {}


def _issue_freeze_token_b4(mode: str, git_head_sha: str, freeze_sha: str) -> object:
    tok = object()
    _ISSUED_FREEZE_TOKENS_B4[id(tok)] = (tok, mode, git_head_sha, freeze_sha)
    return tok


def _check_freeze_token_b4(tok: object | None, mode: str) -> None:
    entry = _ISSUED_FREEZE_TOKENS_B4.get(id(tok)) if tok is not None else None
    if entry is None or entry[0] is not tok or entry[1] != mode:
        raise ValueError(f"Non-pilot mode {mode!r} requires a verifier-issued freeze token bound to {mode!r}")


def _run_single_trial_b4(
    seed: int,
    ctrl_name: str,
    mode: str,
    schedule: Sequence[dict[str, Any]],
    *,
    full_burst_cap: int,
    freeze_token: object | None = None,
) -> dict[str, Any]:
    """Execute one real SQLite WAL trial inside an isolated temporary directory."""
    if mode not in VALID_B4_MODES:
        raise ValueError(f"Unsupported mode {mode!r}")
    if mode == "pilot_b4":
        if seed not in PILOT_B4_SEEDS:
            raise ValueError(f"pilot_b4 only permits pilot seeds {PILOT_B4_SEEDS}; got {seed}")
        expected_cap = 22 if seed % 2 == 0 else 14
    else:
        expected_cohort = BATCH4_STATIONARY_SEEDS if mode == "batch4_stationary" else BATCH4_REGIME_SHIFT_SEEDS
        if seed not in expected_cohort:
            raise ValueError(f"Seed {seed} outside registered cohort for {mode!r}")
        _check_freeze_token_b4(freeze_token, mode)
        expected_cap = 22 if mode == "batch4_regime_shift" else 14
    if full_burst_cap != expected_cap:
        raise ValueError(f"full_burst_cap mismatch for seed={seed} mode={mode!r}: {full_burst_cap} != {expected_cap}")
    if len(schedule) != HORIZON_TICKS or list(schedule) != generate_b4_schedule(seed, mode, HORIZON_TICKS):
        raise ValueError(f"Schedule mismatch for seed={seed} mode={mode!r}")
    if sqlite3.sqlite_version != EXPECTED_SQLITE_VERSION:
        raise RuntimeError(
            f"Exact SQLite version {EXPECTED_SQLITE_VERSION!r} required by PROTOCOL-BATCH4, found {sqlite3.sqlite_version!r}"
        )

    tmpdir = tempfile.mkdtemp(prefix=f"ecl_b4_{ctrl_name}_{seed}_")
    db_path = Path(tmpdir) / "wal_trial.db"
    wal_path = Path(tmpdir) / "wal_trial.db-wal"
    payload_str = ("D" + str(seed % 10)) * (PAYLOAD_BYTES // 2)

    w_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    r_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    try:
        w_conn.execute("PRAGMA busy_timeout=0")
        r_conn.execute("PRAGMA busy_timeout=0")
        w_conn.execute(f"PRAGMA page_size={PAGE_SIZE_BYTES}")
        w_conn.execute("PRAGMA journal_mode=WAL")
        actual_page_size = int(w_conn.execute("PRAGMA page_size").fetchone()[0])
        if actual_page_size != PAGE_SIZE_BYTES:
            raise RuntimeError(f"Expected page_size={PAGE_SIZE_BYTES}, got {actual_page_size}")
        w_conn.execute("PRAGMA synchronous=OFF")
        w_conn.execute("PRAGMA wal_autocheckpoint=0")
        w_conn.execute(
            "CREATE TABLE events (id INTEGER PRIMARY KEY AUTOINCREMENT, tick INTEGER NOT NULL, payload TEXT NOT NULL)"
        )
        w_conn.execute("BEGIN")
        for _ in range(16):
            w_conn.execute("INSERT INTO events(tick, payload) VALUES (?, ?)", (-1, payload_str))
        w_conn.execute("COMMIT")
        w_conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
        baseline_row_count = int(w_conn.execute("SELECT count(*) FROM events").fetchone()[0])

        pending_queue = 0
        reader_active = False
        reader_remaining = 0
        reader_initial_dur = 0
        yield_release_tick: int | None = None
        last_busy = 0
        last_log_frames = 0
        last_ckpt_frames = 0
        consecutive_stalls = 0

        est_bytes_per_row = float(PAGE_SIZE_BYTES)
        max_throttled_step_bytes = 4 * PAGE_SIZE_BYTES
        max_seen_burst_rows = 14

        ville_engine = VilleEProcess(alpha=Fraction(1, 20))
        ville_obs: list[float] = []

        peak_wal_bytes = 0
        max_queue_backlog = 0
        throttled_ticks = 0
        readers_admitted = 0
        alarms_fired = 0
        forced_releases = 0
        false_alarms_on_short_readers = 0
        short_reader_throttles = 0
        actual_forced_short_evictions = 0

        ep_avail: int | None = None
        ep_alarm: int | None = None
        ep_effective: int | None = None
        ep_breach: int | None = None
        first_avail: int | None = None
        first_alarm: int | None = None
        first_effective: int | None = None
        breach_episode_id: int | None = None
        current_episode_id = 0
        episodes: dict[int, dict[str, int | None]] = {}
        trace: list[dict[str, Any]] = []

        for step in schedule:
            t = int(step["tick"])
            arrivals = int(step["arrivals"])
            pending_queue += arrivals
            if arrivals > max_seen_burst_rows:
                max_seen_burst_rows = arrivals

            started_reader_dur = int(step["reader_dur"])
            if started_reader_dur > 0:
                if reader_active:
                    raise RuntimeError(f"Schedule overlap at tick={t} seed={seed}")
                r_conn.execute("BEGIN")
                _ = r_conn.execute("SELECT count(*) FROM events").fetchone()
                reader_active = True
                reader_remaining = started_reader_dur
                reader_initial_dur = started_reader_dur
                yield_release_tick = None
                readers_admitted += 1

            wal_bytes_before = wal_path.stat().st_size if wal_path.exists() else 0
            reader_initial_dur_start = reader_initial_dur if reader_active else 0
            is_stalled_obs = (last_busy == 1) or (last_log_frames > 0 and last_ckpt_frames < last_log_frames)
            if is_stalled_obs and ep_avail is None:
                ep_avail = t
                if first_avail is None:
                    first_avail = t

            throttle, sig_yield, reason, consecutive_stalls = _decide_controller_b4(
                ctrl_name,
                wal_bytes=wal_bytes_before,
                busy=last_busy,
                log_frames=last_log_frames,
                ckpt_frames=last_ckpt_frames,
                pending_queue=pending_queue,
                ville_observations=ville_obs,
                ville_engine=ville_engine,
                consecutive_stalls=consecutive_stalls,
                est_bytes_per_row=est_bytes_per_row,
                max_throttled_step_bytes=max_throttled_step_bytes,
                max_seen_burst_rows=max_seen_burst_rows,
            )
            if throttle:
                throttled_ticks += 1
                if (not reader_active) or reader_initial_dur <= 3:
                    short_reader_throttles += 1

            alarm_this_tick = bool(sig_yield)
            if alarm_this_tick:
                alarms_fired += 1
                if (not reader_active) or reader_initial_dur <= 3:
                    false_alarms_on_short_readers += 1
                if ep_alarm is None:
                    ep_alarm = t
                if first_alarm is None:
                    first_alarm = t
                if reader_active and yield_release_tick is None:
                    yield_release_tick = t + ACTUATION_LATENCY_TICKS

            quota = THROTTLED_QUOTA if throttle else full_burst_cap
            to_write = min(pending_queue, quota)
            if to_write > 0:
                w_conn.execute("BEGIN")
                w_conn.executemany(
                    "INSERT INTO events(tick, payload) VALUES (?, ?)",
                    [(t, payload_str) for _ in range(to_write)],
                )
                w_conn.execute("COMMIT")
                pending_queue -= to_write

            wal_bytes_after_write = wal_path.stat().st_size if wal_path.exists() else 0
            wal_delta = max(0, wal_bytes_after_write - wal_bytes_before)

            if to_write >= 4:
                bpr = wal_delta / float(to_write)
                if bpr > est_bytes_per_row or est_bytes_per_row == float(PAGE_SIZE_BYTES):
                    est_bytes_per_row = max(bpr, 3300.0)
            elif throttle and to_write > 0 and wal_delta > max_throttled_step_bytes:
                max_throttled_step_bytes = wal_delta

            forced_release = False
            natural_release = False
            if reader_active:
                reader_remaining -= 1
                if yield_release_tick is not None and t >= yield_release_tick:
                    forced_release = True
                elif reader_remaining <= 0:
                    natural_release = True
                if forced_release or natural_release:
                    r_conn.execute("COMMIT")
                    if forced_release:
                        forced_releases += 1
                        if reader_initial_dur <= 3:
                            actual_forced_short_evictions += 1
                        if ep_alarm is not None and ep_effective is None:
                            ep_effective = t
                            if first_effective is None:
                                first_effective = t
                    reader_active = False
                    reader_remaining = 0
                    reader_initial_dur = 0
                    yield_release_tick = None

            if (
                alarm_this_tick
                and throttle
                and (not reader_active)
                and (not natural_release)
                and ep_effective is None
            ):
                ep_effective = t
                if first_effective is None:
                    first_effective = t

            ckpt_res = w_conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()
            last_busy, last_log_frames, last_ckpt_frames = (
                int(ckpt_res[0]),
                int(ckpt_res[1]),
                int(ckpt_res[2]),
            )
            wal_bytes_after_ckpt = wal_path.stat().st_size if wal_path.exists() else 0
            if wal_bytes_after_ckpt == 0 and not reader_active:
                last_busy = 0
                last_log_frames = 0
                last_ckpt_frames = 0

            wal_bytes_tick_peak = max(wal_bytes_before, wal_bytes_after_write, wal_bytes_after_ckpt)
            if wal_bytes_tick_peak > peak_wal_bytes:
                peak_wal_bytes = wal_bytes_tick_peak

            if wal_bytes_tick_peak > WAL_BUDGET_BYTES and ep_breach is None:
                ep_breach = t
                if breach_episode_id is None:
                    breach_episode_id = current_episode_id

            episodes[current_episode_id] = {
                "t_avail": ep_avail,
                "t_alarm": ep_alarm,
                "t_eff": ep_effective,
                "t_breach": ep_breach,
            }

            if (
                wal_bytes_after_ckpt == 0
                and not reader_active
                and (ep_avail is not None or ep_alarm is not None or ep_breach is not None)
            ):
                ep_avail = None
                ep_alarm = None
                ep_effective = None
                ep_breach = None
                current_episode_id += 1

            if pending_queue > max_queue_backlog:
                max_queue_backlog = pending_queue

            trace.append(
                {
                    "t": t,
                    "arrivals": arrivals,
                    "reader_started_dur": started_reader_dur,
                    "active_reader_initial_dur": reader_initial_dur_start,
                    "reader_kind": step["reader_kind"],
                    "reader_active_end": reader_active,
                    "writes": to_write,
                    "wal_bytes_before": wal_bytes_before,
                    "wal_bytes_after_write": wal_bytes_after_write,
                    "wal_bytes_after_ckpt": wal_bytes_after_ckpt,
                    "wal_bytes_tick_peak": wal_bytes_tick_peak,
                    "busy": last_busy,
                    "log_frames": last_log_frames,
                    "ckpt_frames": last_ckpt_frames,
                    "throttle": throttle,
                    "sig_yield": alarm_this_tick,
                    "forced_release": forced_release,
                    "natural_release": natural_release,
                    "queue_end": pending_queue,
                    "reason": reason,
                }
            )

        if reader_active:
            r_conn.execute("COMMIT")

        final_row_count = int(w_conn.execute("SELECT count(*) FROM events").fetchone()[0])
        completed_writes = final_row_count - baseline_row_count
        if breach_episode_id is not None:
            ep_info = episodes[breach_episode_id]
            t_ev, t_al, t_eff, t_br = (
                ep_info["t_avail"],
                ep_info["t_alarm"],
                ep_info["t_eff"],
                ep_info["t_breach"],
            )
        else:
            t_ev, t_al, t_eff, t_br = first_avail, first_alarm, first_effective, None

        return {
            "controller": ctrl_name,
            "seed": seed,
            "peak_wal_bytes": peak_wal_bytes,
            "budget_breached": peak_wal_bytes > WAL_BUDGET_BYTES,
            "completed_writes": completed_writes,
            "remaining_queue": pending_queue,
            "max_queue_backlog": max_queue_backlog,
            "throttled_ticks": throttled_ticks,
            "readers_admitted": readers_admitted,
            "alarms_fired": alarms_fired,
            "forced_releases": forced_releases,
            "false_alarms_on_short_readers": false_alarms_on_short_readers,
            "short_reader_throttles": short_reader_throttles,
            "actual_forced_short_evictions": actual_forced_short_evictions,
            "t_evidence_available": t_ev,
            "t_alarm_fired": t_al,
            "t_action_effective": t_eff,
            "t_budget_breached": t_br,
            "late_actuation": (t_br is not None and (t_eff is None or t_eff >= t_br)),
            "trace": trace,
        }
    finally:
        for conn in (r_conn, w_conn):
            try:
                conn.close()
            except Exception:
                pass
        shutil.rmtree(tmpdir, ignore_errors=True)


def _assert_regular_committed_at_head(rel_path: str, expected_bytes: bytes) -> None:
    fpath = REPO_ROOT / rel_path
    if fpath.is_symlink() or not fpath.is_file():
        raise ValueError(f"Frozen path must be a regular non-symlink file: {rel_path}")
    obj_type = subprocess.run(
        ["git", "cat-file", "-t", f"HEAD:{rel_path}"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
    )
    if obj_type.returncode != 0 or obj_type.stdout.strip() != "blob":
        raise ValueError(f"Frozen path must be committed as a regular git blob at HEAD: {rel_path}")
    blob = subprocess.run(
        ["git", "show", f"HEAD:{rel_path}"],
        cwd=REPO_ROOT,
        capture_output=True,
        check=True,
    )
    if blob.stdout != expected_bytes:
        raise ValueError(f"Working-tree bytes differ from HEAD blob for frozen file: {rel_path}")


def _verify_freeze_and_git_b4(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str],
    freeze_manifest_path: Path | None,
    freeze_sha: str | None,
) -> tuple[str, object]:
    expected_cohort = BATCH4_STATIONARY_SEEDS if mode == "batch4_stationary" else BATCH4_REGIME_SHIFT_SEEDS
    if list(seeds) != expected_cohort:
        raise ValueError(f"Batch 4 mode {mode!r} requires exact registered cohort; got {list(seeds)[:5]}...")
    if list(controllers) != list(B4_CONTROLLERS):
        raise ValueError(f"Batch 4 requires exact canonical controllers {B4_CONTROLLERS!r}, got {controllers!r}")
    canonical_path = (REPO_ROOT / CANONICAL_MANIFEST_REL).resolve()
    if freeze_manifest_path is None or freeze_manifest_path.is_symlink() or freeze_manifest_path.resolve() != canonical_path:
        raise ValueError(f"Mode {mode!r} requires canonical non-symlink manifest {CANONICAL_MANIFEST_REL!r}")
    if not canonical_path.is_file():
        raise ValueError(f"Canonical freeze manifest missing: {CANONICAL_MANIFEST_REL}")

    manifest_bytes = canonical_path.read_bytes()
    _assert_regular_committed_at_head(CANONICAL_MANIFEST_REL, manifest_bytes)
    actual_sha = hashlib.sha256(manifest_bytes).hexdigest()
    if not freeze_sha or actual_sha != freeze_sha:
        raise ValueError(f"Freeze SHA mismatch for {mode}: expected {freeze_sha!r}, actual {actual_sha!r}")
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    cohorts = manifest.get("cohorts", {})
    if list(cohorts.get(mode, [])) != expected_cohort:
        raise ValueError(f"Manifest cohort {mode!r} seeds do not match canonical registered seeds")
    if list(manifest.get("controllers", [])) != list(B4_CONTROLLERS):
        raise ValueError("Manifest controllers do not match canonical controllers verbatim")
    if not PRIOR_EXCLUDED_SEEDS.isdisjoint(set(seeds)):
        raise ValueError("Batch 4 seeds overlap Round-1/2 cohorts")

    sources = manifest.get("sources")
    if not isinstance(sources, dict) or not sources:
        raise ValueError("Manifest `sources` must be a non-empty dict of relpath -> sha256")
    missing = sorted(set(REQUIRED_FROZEN_SOURCES) - set(sources.keys()))
    if missing:
        raise ValueError(f"Batch 4 freeze manifest missing required files: {missing}")

    for rel_path, exp_sha in sources.items():
        fpath = REPO_ROOT / rel_path
        if not fpath.exists():
            raise ValueError(f"Frozen file missing: {rel_path}")
        fbytes = fpath.read_bytes()
        _assert_regular_committed_at_head(rel_path, fbytes)
        got_sha = hashlib.sha256(fbytes).hexdigest()
        if got_sha != exp_sha:
            raise ValueError(f"Frozen file modified after freeze ({rel_path}): expected {exp_sha}, got {got_sha}")

    dirty = subprocess.run(
        ["git", "status", "--porcelain", "--", *list(sources.keys()), CANONICAL_MANIFEST_REL],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    if dirty.stdout.strip():
        raise ValueError("Prospective freeze requires all frozen files committed cleanly in git:\n" + dirty.stdout.strip())
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, capture_output=True, text=True, check=True)
    git_head_sha = head.stdout.strip()
    return git_head_sha, _issue_freeze_token_b4(mode, git_head_sha, actual_sha)


def _paired_b4_stats(trials: Sequence[dict[str, Any]], cand: str, comp: str) -> dict[str, Any]:
    bw, bl, bt = 0, 0, 0
    pw, pl, pt = 0, 0, 0
    fw, fl, ft = 0, 0, 0
    cand_writes = 0
    comp_writes = 0
    cand_max_peak = 0
    comp_max_peak = 0
    for tr in trials:
        c = tr["results"][cand]
        o = tr["results"][comp]
        cand_writes += int(c["completed_writes"])
        comp_writes += int(o["completed_writes"])
        cand_max_peak = max(cand_max_peak, int(c["peak_wal_bytes"]))
        comp_max_peak = max(comp_max_peak, int(o["peak_wal_bytes"]))
        cb, ob = bool(c["budget_breached"]), bool(o["budget_breached"])
        if ob and not cb:
            bw += 1
        elif cb and not ob:
            bl += 1
        else:
            bt += 1
        cp, op = int(c["peak_wal_bytes"]), int(o["peak_wal_bytes"])
        if cp < op:
            pw += 1
        elif cp > op:
            pl += 1
        else:
            pt += 1
        cf, of = int(c["false_alarms_on_short_readers"]), int(o["false_alarms_on_short_readers"])
        if cf < of:
            fw += 1
        elif cf > of:
            fl += 1
        else:
            ft += 1
    return {
        "candidate": cand,
        "comparator": comp,
        "breach_wins": bw,
        "breach_losses": bl,
        "breach_ties": bt,
        "breach_one_sided_p": exact_one_sided_sign_test_p(bw, bl),
        "peak_wal_wins": pw,
        "peak_wal_losses": pl,
        "peak_wal_ties": pt,
        "peak_wal_one_sided_p": exact_one_sided_sign_test_p(pw, pl),
        "short_fa_wins": fw,
        "short_fa_losses": fl,
        "short_fa_ties": ft,
        "short_fa_one_sided_p": exact_one_sided_sign_test_p(fw, fl),
        "cand_max_peak_wal_bytes": cand_max_peak,
        "comp_max_peak_wal_bytes": comp_max_peak,
        "write_ratio_vs_comp": (cand_writes / comp_writes) if comp_writes > 0 else 0.0,
    }


def _compute_b4_verdicts(mode: str, trials: Sequence[dict[str, Any]]) -> dict[str, Any]:
    stats: dict[str, Any] = {}
    for comp in ("wal_size_only", "checkpoint_immediate", "ville_actuation_aware_v2", "ville_queue_headroom_v3b"):
        stats[f"v4_vs_{comp}"] = _paired_b4_stats(trials, "ville_decoupled_v4", comp)

    def _agg(c: str) -> dict[str, int]:
        return {
            "breaches": sum(1 for tr in trials if tr["results"][c]["budget_breached"]),
            "max_peak": max(int(tr["results"][c]["peak_wal_bytes"]) for tr in trials),
            "short_fa": sum(int(tr["results"][c]["false_alarms_on_short_readers"]) for tr in trials),
            "short_throttles": sum(int(tr["results"][c]["short_reader_throttles"]) for tr in trials),
            "actual_short_evictions": sum(int(tr["results"][c]["actual_forced_short_evictions"]) for tr in trials),
            "writes": sum(int(tr["results"][c]["completed_writes"]) for tr in trials),
            "remaining_queue_sum": sum(int(tr["results"][c]["remaining_queue"]) for tr in trials),
            "throttled_ticks": sum(int(tr["results"][c]["throttled_ticks"]) for tr in trials),
        }

    s_base = _agg("wal_size_only")
    s_imm = _agg("checkpoint_immediate")
    s_v2 = _agg("ville_actuation_aware_v2")
    s_v3b = _agg("ville_queue_headroom_v3b")
    s_v4 = _agg("ville_decoupled_v4")
    tp_ratio_v4 = s_v4["writes"] / s_base["writes"] if s_base["writes"] > 0 else 0.0
    v_v3b = stats["v4_vs_ville_queue_headroom_v3b"]
    v_v2 = stats["v4_vs_ville_actuation_aware_v2"]
    aggs_map = {
        "wal_size_only": s_base,
        "checkpoint_immediate": s_imm,
        "v2": s_v2,
        "v3b": s_v3b,
        "v4": s_v4,
    }

    if mode == "batch4_stationary":
        peak_ok = (s_v4["max_peak"] < WAL_BUDGET_BYTES) and (
            (s_v4["max_peak"] < s_v2["max_peak"]) or (s_v4["max_peak"] <= max(s_v3b["max_peak"], 160_000))
        )
        if (
            s_v4["breaches"] == 0
            and s_v4["short_fa"] <= 20
            and v_v3b["short_fa_wins"] > v_v3b["short_fa_losses"]
            and v_v3b["short_fa_one_sided_p"] < 0.05
            and peak_ok
            and tp_ratio_v4 >= 0.96
        ):
            verdict = "SUPPORTED"
        elif (
            s_v4["breaches"] >= 1
            or s_v4["short_fa"] > 20
            or tp_ratio_v4 < 0.96
            or v_v3b["short_fa_losses"] > v_v3b["short_fa_wins"]
            or not peak_ok
        ):
            verdict = "DEFEATED"
        else:
            verdict = "INCONCLUSIVE"
        return {
            "primary_hypothesis": "batch4_stationary_v4_resolves_short_fa_while_keeping_zero_breach",
            "verdict": verdict,
            "throughput_ratio_v4_vs_wal_size_only": tp_ratio_v4,
            "controller_aggregates": aggs_map,
            "paired": stats,
        }

    if mode == "batch4_regime_shift":
        half_fa_ok = s_v4["short_fa"] <= (0.5 * s_v3b["short_fa"])
        if (
            s_v4["breaches"] < 3
            and s_v4["breaches"] <= s_v3b["breaches"]
            and tp_ratio_v4 >= 0.96
            and half_fa_ok
            and v_v3b["short_fa_wins"] > v_v3b["short_fa_losses"]
            and v_v3b["short_fa_one_sided_p"] < 0.01
            and v_v2["peak_wal_wins"] > v_v2["peak_wal_losses"]
            and v_v2["peak_wal_one_sided_p"] < 0.05
        ):
            verdict = "SUPPORTED"
        elif (
            s_v4["breaches"] >= 3
            or s_v4["breaches"] > s_v3b["breaches"]
            or tp_ratio_v4 < 0.96
            or not half_fa_ok
            or v_v3b["short_fa_losses"] > v_v3b["short_fa_wins"]
            or v_v2["peak_wal_losses"] > v_v2["peak_wal_wins"]
        ):
            verdict = "DEFEATED"
        else:
            verdict = "INCONCLUSIVE"
        return {
            "primary_hypothesis": "batch4_regime_shift_v4_cuts_short_fa_by_half_vs_v3b_and_beats_v2_peak",
            "verdict": verdict,
            "throughput_ratio_v4_vs_wal_size_only": tp_ratio_v4,
            "controller_aggregates": aggs_map,
            "paired": stats,
        }

    return {
        "primary_hypothesis": "pilot_b4_sanity",
        "verdict": "PILOT_ONLY",
        "throughput_ratio_v4_vs_wal_size_only": tp_ratio_v4,
        "controller_aggregates": aggs_map,
        "paired": stats,
    }


def run_b4_batch(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str] = B4_CONTROLLERS,
    freeze_manifest_path: Path | None = None,
    freeze_sha: str | None = None,
) -> dict[str, Any]:
    if mode not in VALID_B4_MODES:
        raise ValueError(f"Unsupported mode {mode!r}; expected one of {VALID_B4_MODES}")

    git_head_sha: str | None = None
    freeze_token: object | None = None
    if mode == "pilot_b4":
        if not seeds or not set(seeds).issubset(set(PILOT_B4_SEEDS)):
            raise ValueError(f"pilot_b4 only permits subset of {PILOT_B4_SEEDS}, got {list(seeds)}")
    else:
        git_head_sha, freeze_token = _verify_freeze_and_git_b4(
            mode=mode,
            seeds=seeds,
            controllers=controllers,
            freeze_manifest_path=freeze_manifest_path,
            freeze_sha=freeze_sha,
        )

    burst_cap = 22 if mode == "batch4_regime_shift" else 14
    trials: list[dict[str, Any]] = []
    for seed in seeds:
        sched = generate_b4_schedule(seed, mode, HORIZON_TICKS)
        res_by_ctrl: dict[str, Any] = {}
        cap = 22 if (mode == "pilot_b4" and seed % 2 == 0) else burst_cap
        for ctrl in controllers:
            res_by_ctrl[ctrl] = _run_single_trial_b4(
                seed,
                ctrl,
                mode,
                sched,
                full_burst_cap=cap,
                freeze_token=freeze_token,
            )
        trials.append({"seed": seed, "results": res_by_ctrl})

    bundles: list[PremiseEvidenceBundle] = []
    base_ctrl = controllers[0]
    base_writes = sum(tr["results"][base_ctrl]["completed_writes"] for tr in trials)
    for ctrl in controllers:
        breach_flags = tuple(1.0 if tr["results"][ctrl]["budget_breached"] else 0.0 for tr in trials)
        late_flags = [tr["results"][ctrl]["late_actuation"] for tr in trials]
        n_breaches = sum(1 for tr in trials if tr["results"][ctrl]["budget_breached"])
        ctrl_writes = sum(tr["results"][ctrl]["completed_writes"] for tr in trials)
        short_fa = sum(tr["results"][ctrl]["false_alarms_on_short_readers"] for tr in trials)
        short_th = sum(tr["results"][ctrl]["short_reader_throttles"] for tr in trials)
        ctrl_throttled = sum(tr["results"][ctrl]["throttled_ticks"] for tr in trials)
        ctrl_max_q = max(tr["results"][ctrl]["max_queue_backlog"] for tr in trials)
        max_peak = max(tr["results"][ctrl]["peak_wal_bytes"] for tr in trials)
        ratio = ctrl_writes / base_writes if base_writes > 0 else 0.0
        bundles.append(
            PremiseEvidenceBundle(
                premise_id=f"sqlite_wal_{mode}_{ctrl}_breach_rate_le_010",
                statement=f"Controller {ctrl} keeps {mode} SQLite WAL breach rate <= 0.10 across {len(trials)} schedules.",
                lean_ref="EmpiricalLoopCracks.deferred_burst_plus_throttled_window_le",
                observer_grain="os_wal_and_checkpoint" if ctrl != "wal_size_only" else "os_wal_size_only",
                evidence_basis=(
                    f"{n_breaches}/{len(trials)} breaches, max_peak={max_peak}B, writes={ctrl_writes} "
                    f"(ratio={ratio:.3f}), short_reader_false_alarms={short_fa}, short_throttles={short_th}, throttled={ctrl_throttled}"
                ),
                stream=SequentialStreamEvidence(
                    method="betting_kt",
                    alpha=Fraction(1, 20),
                    null_bound=0.10,
                    observations=breach_flags,
                    collapsed_flags=tuple(bool(x) for x in breach_flags),
                ),
                extra_metrics={
                    "breaches": n_breaches,
                    "max_peak_wal_bytes": max_peak,
                    "total_writes": ctrl_writes,
                    "throughput_ratio": ratio,
                    "late_actuations": sum(late_flags),
                    "false_alarms_on_short_readers": short_fa,
                    "short_reader_throttles": short_th,
                    "throttled_ticks": ctrl_throttled,
                    "max_queue_backlog": ctrl_max_q,
                },
            )
        )

    ledger = build_computed_ledger(
        f"prospective_sqlite_wal_{mode}",
        bundles,
        study_standing="PROSPECTIVE_PRE_REGISTERED" if mode != "pilot_b4" else "RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "mode": mode,
            "seeds": list(seeds),
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "regime_shift_tick": REGIME_SHIFT_TICK if mode == "batch4_regime_shift" else None,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot_b4" else None,
        },
    )

    return {
        "bridge": "prospective_sqlite_wal_b4",
        "mode": mode,
        "config": {
            "horizon_ticks": HORIZON_TICKS,
            "page_size_bytes": PAGE_SIZE_BYTES,
            "payload_bytes": PAYLOAD_BYTES,
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "wal_high_watermark_bytes": WAL_HIGH_WATERMARK_BYTES,
            "throttled_quota": THROTTLED_QUOTA,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "consecutive_stall_evict_threshold": CONSECUTIVE_STALL_EVICT_THRESHOLD,
            "evict_reserve_steps": EVICT_RESERVE_STEPS,
            "regime_shift_tick": REGIME_SHIFT_TICK if mode == "batch4_regime_shift" else None,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot_b4" else None,
            "controllers": list(controllers),
            "seeds": list(seeds),
        },
        "trials": trials,
        "paired_verdicts": _compute_b4_verdicts(mode, trials),
        "ledger": ledger,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Prospective SQLite WAL Batch 4 (decoupled backpressure vs eviction).")
    parser.add_argument("--mode", choices=VALID_B4_MODES, required=True)
    parser.add_argument("--freeze-manifest", type=Path, default=None)
    parser.add_argument("--freeze-sha", type=str, default=None)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    if args.out is not None and args.out.exists():
        raise FileExistsError(f"Refusing to overwrite existing prospective output file: {args.out}")

    seeds = (
        PILOT_B4_SEEDS
        if args.mode == "pilot_b4"
        else (BATCH4_STATIONARY_SEEDS if args.mode == "batch4_stationary" else BATCH4_REGIME_SHIFT_SEEDS)
    )
    res = run_b4_batch(
        mode=args.mode,
        seeds=seeds,
        controllers=B4_CONTROLLERS,
        freeze_manifest_path=args.freeze_manifest,
        freeze_sha=args.freeze_sha,
    )
    text = json.dumps(res, indent=2, sort_keys=True)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
