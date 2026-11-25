"""Prospective Real-Engine Test (Round 2 / Batch 3): Dynamic Headroom & Regime-Shift SQLite WAL.

AI-written (Hardcore Empirical Closed Loop Round 2, 25 November 2026).
Pure Python 3.11 stdlib (``sqlite3``, ``hashlib``, ``json``, ``math``, ``random``, ``shutil``,
``subprocess``, ``tempfile``).

DOES NOT modify Round-1 frozen ``prospective_sqlite_wal.py`` or ``results/batch{1,2}_sqlite_wal.json``.
Compares two new causal dynamic-headroom controllers against Round-1 baselines on two disjoint
unseen 40-seed cohorts:
1. ``batch3_stationary`` (seeds 3001..3040): exact same stationary burst/reader distribution
   used in Batches 1-2, testing whether dynamic headroom fixes Batch 2's ``seed 2037`` tie.
2. ``batch3_regime_shift`` (seeds 3101..3140): abrupt step-jump at tick t=25 (burst arrivals jump
   from 8..14 to 15..22 rows and cap=22, p_burst 0.25->0.40), explicitly stress-testing EWMA lag
   vs queue-aware worst-case headroom.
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
V2_FIXED_RATE_BYTES = 32_000
V2_RESERVE_BYTES = ACTUATION_LATENCY_TICKS * V2_FIXED_RATE_BYTES
REGIME_SHIFT_TICK = 25

PILOT_B3_SEEDS = list(range(11, 17))
BATCH3_STATIONARY_SEEDS = list(range(3001, 3041))
BATCH3_REGIME_SHIFT_SEEDS = list(range(3101, 3141))
PRIOR_EXCLUDED_SEEDS = set(range(1, 11)) | set(range(1001, 1041)) | set(range(2001, 2041))

B3_CONTROLLERS: tuple[str, ...] = (
    "wal_size_only",
    "checkpoint_immediate",
    "ville_checkpoint_v1",
    "ville_actuation_aware_v2",
    "ville_ewma_headroom_v3a",
    "ville_queue_headroom_v3b",
)
VALID_B3_MODES: tuple[str, ...] = ("pilot_b3", "batch3_stationary", "batch3_regime_shift")
EXPECTED_SQLITE_VERSION = "3.54.0"
CANONICAL_MANIFEST_REL = "experiments/empirical-closed-loop/freeze_manifest_batch3.json"


def exact_one_sided_sign_test_p(n_wins: int, n_losses: int) -> float:
    """Exact binomial one-sided p-value (dropping ties) for H1: wins > losses."""
    n = n_wins + n_losses
    if n == 0:
        return 1.0
    return sum(math.comb(n, i) for i in range(n_wins, n + 1)) / (2**n)


def generate_b3_schedule(seed: int, mode: str, horizon: int = HORIZON_TICKS) -> list[dict[str, Any]]:
    """Deterministic arrival + non-overlapping reader schedule for stationary vs regime-shift."""
    is_shift = mode == "batch3_regime_shift" or (mode == "pilot_b3" and seed % 2 == 0)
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


def _decide_controller_b3(
    ctrl_name: str,
    *,
    wal_bytes: int,
    busy: int,
    log_frames: int,
    ckpt_frames: int,
    pending_queue: int,
    ville_observations: list[float],
    ville_engine: VilleEProcess,
    ewma_growth_bytes: float,
    est_bytes_per_row: float,
    max_throttled_step_bytes: int,
    max_seen_burst_rows: int,
) -> tuple[bool, bool, str]:
    """Causal per-tick controller decision returning ``(throttle, sig_yield, reason)``."""
    is_stalled = (busy == 1) or (log_frames > 0 and ckpt_frames < log_frames)

    if ctrl_name == "wal_size_only":
        alarm = wal_bytes >= WAL_HIGH_WATERMARK_BYTES
        return alarm, alarm, "wal_bytes>=high_wm" if alarm else "ok"

    if ctrl_name == "checkpoint_immediate":
        return is_stalled, is_stalled, "checkpoint_stalled_immediate" if is_stalled else "ok"

    if ctrl_name == "ville_checkpoint_v1":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "ville_under_threshold"

    if ctrl_name == "ville_actuation_aware_v2":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        if is_stalled and wal_bytes >= (WAL_BUDGET_BYTES - V2_RESERVE_BYTES):
            return True, True, "v2_fixed_reserve_triggered"
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "ville_and_headroom_ok"

    if ctrl_name == "ville_ewma_headroom_v3a":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        # Reserves 1 unthrottled EWMA step + 3 throttled latency steps (initialized from v2 assumption)
        reserve = int(math.ceil(ewma_growth_bytes)) + ACTUATION_LATENCY_TICKS * max_throttled_step_bytes
        if is_stalled and wal_bytes + reserve >= WAL_BUDGET_BYTES:
            return True, True, f"v3a_ewma_reserve_{reserve}"
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "v3a_ok"

    if ctrl_name == "ville_queue_headroom_v3b":
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        # Immediate burst cost implied by live queued rows + worst-case latency-window throttled steps
        rows_now = max(pending_queue, max_seen_burst_rows)
        burst_reserve = int(math.ceil(rows_now * est_bytes_per_row))
        reserve = burst_reserve + ACTUATION_LATENCY_TICKS * max_throttled_step_bytes
        if is_stalled and wal_bytes + reserve >= WAL_BUDGET_BYTES:
            return True, True, f"v3b_queue_reserve_{reserve}"
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "v3b_ok"

    raise ValueError(f"Unknown B3 controller {ctrl_name!r}")


def run_single_trial_b3(
    seed: int,
    ctrl_name: str,
    schedule: Sequence[dict[str, Any]],
    *,
    full_burst_cap: int = 22,
    _allow_non_pilot: bool = False,
) -> dict[str, Any]:
    """Execute one real SQLite WAL trial cleanly inside an isolated temporary directory."""
    if not _allow_non_pilot and seed not in PILOT_B3_SEEDS:
        raise ValueError(
            f"Direct run_single_trial_b3 only permits pilot seeds {PILOT_B3_SEEDS}; use frozen run_b3_batch for {seed}"
        )
    if sqlite3.sqlite_version != EXPECTED_SQLITE_VERSION:
        raise RuntimeError(
            f"Exact SQLite version {EXPECTED_SQLITE_VERSION!r} required by PROTOCOL-BATCH3, found {sqlite3.sqlite_version!r}"
        )

    tmpdir = tempfile.mkdtemp(prefix=f"ecl_b3_{ctrl_name}_{seed}_")
    db_path = Path(tmpdir) / "wal_trial.db"
    wal_path = Path(tmpdir) / "wal_trial.db-wal"
    payload_str = ("B" + str(seed % 10)) * (PAYLOAD_BYTES // 2)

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

        # Online causal estimators (never peek ahead)
        ewma_growth_bytes = float(V2_FIXED_RATE_BYTES)
        est_bytes_per_row = float(PAGE_SIZE_BYTES)  # 4096B/row initial prior before multi-row burst observed
        max_throttled_step_bytes = 4 * PAGE_SIZE_BYTES  # 16,384B/tick initial bound for 1 throttled row+B-tree split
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

            throttle, sig_yield, reason = _decide_controller_b3(
                ctrl_name,
                wal_bytes=wal_bytes_before,
                busy=last_busy,
                log_frames=last_log_frames,
                ckpt_frames=last_ckpt_frames,
                pending_queue=pending_queue,
                ville_observations=ville_obs,
                ville_engine=ville_engine,
                ewma_growth_bytes=ewma_growth_bytes,
                est_bytes_per_row=est_bytes_per_row,
                max_throttled_step_bytes=max_throttled_step_bytes,
                max_seen_burst_rows=max_seen_burst_rows,
            )
            if throttle:
                throttled_ticks += 1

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

            # Strictly post-write causal estimator updates for future ticks
            if to_write >= 4:
                bpr = wal_delta / float(to_write)
                if bpr > est_bytes_per_row or est_bytes_per_row == float(PAGE_SIZE_BYTES):
                    est_bytes_per_row = max(bpr, 3300.0)
                if not throttle:
                    ewma_growth_bytes = 0.35 * float(wal_delta) + 0.65 * ewma_growth_bytes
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
                    reader_active = False
                    reader_remaining = 0
                    reader_initial_dur = 0
                    yield_release_tick = None
                    if forced_release:
                        forced_releases += 1
                        if ep_alarm is not None and ep_effective is None:
                            ep_effective = t
                            if first_effective is None:
                                first_effective = t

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


def _verify_freeze_and_git_b3(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str],
    freeze_manifest_path: Path | None,
    freeze_sha: str | None,
) -> str:
    """Enforce canonical manifest, HEAD blob parity, cohort/controller locking, and SHA-256."""
    expected_cohort = BATCH3_STATIONARY_SEEDS if mode == "batch3_stationary" else BATCH3_REGIME_SHIFT_SEEDS
    if list(seeds) != expected_cohort:
        raise ValueError(f"Batch 3 mode {mode!r} requires exact registered cohort; got {list(seeds)[:5]}...")
    if list(controllers) != list(B3_CONTROLLERS):
        raise ValueError(f"Batch 3 requires exact canonical controllers {B3_CONTROLLERS!r}, got {controllers!r}")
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
    if list(manifest.get("controllers", [])) != list(B3_CONTROLLERS):
        raise ValueError("Manifest controllers do not match canonical controllers verbatim")
    if not PRIOR_EXCLUDED_SEEDS.isdisjoint(set(seeds)):
        raise ValueError("Batch 3 seeds overlap Round-1 pilot/batch1/batch2 cohorts")

    sources = manifest.get("sources")
    if not isinstance(sources, dict) or not sources:
        raise ValueError("Manifest `sources` must be a non-empty dict of relpath -> sha256")
    required = {
        "experiments/empirical-closed-loop/PROTOCOL-BATCH3.md",
        "experiments/empirical-closed-loop/prospective_sqlite_wal_b3.py",
        "experiments/empirical-closed-loop/computed_ledger.py",
        "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
    }
    missing = sorted(required - set(sources.keys()))
    if missing:
        raise ValueError(f"Batch 3 freeze manifest missing required files: {missing}")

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
    return head.stdout.strip()


def _paired_b3_stats(trials: Sequence[dict[str, Any]], cand: str, comp: str) -> dict[str, Any]:
    bw, bl, bt = 0, 0, 0
    pw, pl, pt = 0, 0, 0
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
        "cand_max_peak_wal_bytes": cand_max_peak,
        "comp_max_peak_wal_bytes": comp_max_peak,
        "write_ratio_vs_comp": (cand_writes / comp_writes) if comp_writes > 0 else 0.0,
    }


def _compute_b3_verdicts(mode: str, trials: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Evaluate exact pre-registered 3-way verdicts (Supported / Defeated / Inconclusive)."""
    stats: dict[str, Any] = {}
    for comp in ("wal_size_only", "checkpoint_immediate", "ville_checkpoint_v1", "ville_actuation_aware_v2", "ville_ewma_headroom_v3a"):
        stats[f"v3b_vs_{comp}"] = _paired_b3_stats(trials, "ville_queue_headroom_v3b", comp)
    stats["v3a_vs_v2"] = _paired_b3_stats(trials, "ville_ewma_headroom_v3a", "ville_actuation_aware_v2")

    def _agg(c: str) -> dict[str, int]:
        return {
            "breaches": sum(1 for tr in trials if tr["results"][c]["budget_breached"]),
            "max_peak": max(int(tr["results"][c]["peak_wal_bytes"]) for tr in trials),
            "short_fa": sum(int(tr["results"][c]["false_alarms_on_short_readers"]) for tr in trials),
            "writes": sum(int(tr["results"][c]["completed_writes"]) for tr in trials),
        }

    s_v1 = _agg("ville_checkpoint_v1")
    s_v2 = _agg("ville_actuation_aware_v2")
    s_v3a = _agg("ville_ewma_headroom_v3a")
    s_v3b = _agg("ville_queue_headroom_v3b")
    s_base = _agg("wal_size_only")
    tp_ratio_v3b = s_v3b["writes"] / s_base["writes"] if s_base["writes"] > 0 else 0.0

    if mode == "batch3_stationary":
        v_vs_v2 = stats["v3b_vs_ville_actuation_aware_v2"]
        if (
            s_v3b["breaches"] == 0
            and s_v3b["short_fa"] <= 20
            and s_v3b["max_peak"] < min(s_v1["max_peak"], s_v2["max_peak"])
            and v_vs_v2["peak_wal_wins"] > v_vs_v2["peak_wal_losses"]
            and v_vs_v2["peak_wal_one_sided_p"] < 0.05
        ):
            verdict = "SUPPORTED"
        elif (
            s_v3b["breaches"] >= 1
            or s_v3b["short_fa"] > 20
            or s_v3b["max_peak"] >= s_v1["max_peak"]
            or s_v3b["max_peak"] >= s_v2["max_peak"]
            or v_vs_v2["peak_wal_losses"] > v_vs_v2["peak_wal_wins"]
        ):
            verdict = "DEFEATED"
        else:
            verdict = "INCONCLUSIVE"
        return {
            "primary_hypothesis": "batch3_stationary_v3b_fixes_v2_peak",
            "verdict": verdict,
            "throughput_ratio_v3b_vs_wal_size_only": tp_ratio_v3b,
            "controller_aggregates": {"v1": s_v1, "v2": s_v2, "v3a": s_v3a, "v3b": s_v3b, "wal_size_only": s_base},
            "paired": stats,
        }

    v_v1 = stats["v3b_vs_ville_checkpoint_v1"]
    v_v2 = stats["v3b_vs_ville_actuation_aware_v2"]
    ewma_lag_crack = s_v3a["breaches"] >= s_v2["breaches"] or s_v3a["breaches"] > s_v3b["breaches"]
    v3b_better_than_v3a = (s_v3b["breaches"] < s_v3a["breaches"]) or (
        s_v3b["breaches"] == s_v3a["breaches"] and s_v3b["max_peak"] < s_v3a["max_peak"]
    )
    if mode == "batch3_regime_shift":
        if (
            s_v3b["breaches"] < 3
            and tp_ratio_v3b >= 0.96
            and v_v1["breach_one_sided_p"] < 0.05
            and v_v2["breach_one_sided_p"] < 0.05
            and v3b_better_than_v3a
        ):
            verdict = "SUPPORTED"
        elif (
            tp_ratio_v3b < 0.96
            or s_v3b["breaches"] >= 3
            or (not v3b_better_than_v3a)
            or v_v1["breach_losses"] >= v_v1["breach_wins"]
            or v_v2["breach_losses"] >= v_v2["breach_wins"]
        ):
            verdict = "DEFEATED"
        else:
            verdict = "INCONCLUSIVE"
        return {
            "primary_hypothesis": "batch3_regime_shift_v3b_beats_v1_v2_and_ewma",
            "verdict": verdict,
            "ewma_lag_crack_observed": ewma_lag_crack,
            "throughput_ratio_v3b_vs_wal_size_only": tp_ratio_v3b,
            "controller_aggregates": {"v1": s_v1, "v2": s_v2, "v3a": s_v3a, "v3b": s_v3b, "wal_size_only": s_base},
            "paired": stats,
        }

    return {
        "primary_hypothesis": "pilot_b3_sanity",
        "verdict": "PILOT_ONLY",
        "ewma_lag_crack_observed": ewma_lag_crack,
        "throughput_ratio_v3b_vs_wal_size_only": tp_ratio_v3b,
        "controller_aggregates": {"v1": s_v1, "v2": s_v2, "v3a": s_v3a, "v3b": s_v3b, "wal_size_only": s_base},
        "paired": stats,
    }


def run_b3_batch(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str] = B3_CONTROLLERS,
    freeze_manifest_path: Path | None = None,
    freeze_sha: str | None = None,
) -> dict[str, Any]:
    """Run paired Batch 3 controllers across ``seeds`` and assemble the computed Ville breach ledger."""
    if mode not in VALID_B3_MODES:
        raise ValueError(f"Unsupported mode {mode!r}; expected one of {VALID_B3_MODES}")

    git_head_sha: str | None = None
    if mode == "pilot_b3":
        if not seeds or not set(seeds).issubset(set(PILOT_B3_SEEDS)):
            raise ValueError(f"pilot_b3 only permits subset of {PILOT_B3_SEEDS}, got {list(seeds)}")
    else:
        git_head_sha = _verify_freeze_and_git_b3(
            mode=mode,
            seeds=seeds,
            controllers=controllers,
            freeze_manifest_path=freeze_manifest_path,
            freeze_sha=freeze_sha,
        )

    burst_cap = 22 if mode == "batch3_regime_shift" else (22 if mode == "pilot_b3" else 14)
    trials: list[dict[str, Any]] = []
    for seed in seeds:
        sched = generate_b3_schedule(seed, mode, HORIZON_TICKS)
        res_by_ctrl: dict[str, Any] = {}
        for ctrl in controllers:
            cap = 22 if (mode == "pilot_b3" and seed % 2 == 0) else (14 if mode == "pilot_b3" else burst_cap)
            res_by_ctrl[ctrl] = run_single_trial_b3(
                seed, ctrl, sched, full_burst_cap=cap, _allow_non_pilot=(mode != "pilot_b3")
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
        ctrl_throttled = sum(tr["results"][ctrl]["throttled_ticks"] for tr in trials)
        ctrl_max_q = max(tr["results"][ctrl]["max_queue_backlog"] for tr in trials)
        max_peak = max(tr["results"][ctrl]["peak_wal_bytes"] for tr in trials)
        ratio = ctrl_writes / base_writes if base_writes > 0 else 0.0
        bundles.append(
            PremiseEvidenceBundle(
                premise_id=f"sqlite_wal_{mode}_{ctrl}_breach_rate_le_010",
                statement=f"Controller {ctrl} keeps {mode} SQLite WAL breach rate <= 0.10 across {len(trials)} schedules.",
                lean_ref="EmpiricalLoopCracks.headroom_reserve_prevents_breach_during_latency",
                observer_grain="os_wal_and_checkpoint" if ctrl != "wal_size_only" else "os_wal_size_only",
                evidence_basis=(
                    f"{n_breaches}/{len(trials)} breaches, max_peak={max_peak}B, writes={ctrl_writes} "
                    f"(ratio={ratio:.3f}), short_reader_false_alarms={short_fa}, throttled={ctrl_throttled}"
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
                    "throttled_ticks": ctrl_throttled,
                    "max_queue_backlog": ctrl_max_q,
                },
            )
        )

    ledger = build_computed_ledger(
        f"prospective_sqlite_wal_{mode}",
        bundles,
        study_standing="PROSPECTIVE_PRE_REGISTERED" if mode != "pilot_b3" else "RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "mode": mode,
            "seeds": list(seeds),
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "regime_shift_tick": REGIME_SHIFT_TICK if mode == "batch3_regime_shift" else None,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot_b3" else None,
        },
    )

    return {
        "bridge": "prospective_sqlite_wal_b3",
        "mode": mode,
        "config": {
            "horizon_ticks": HORIZON_TICKS,
            "page_size_bytes": PAGE_SIZE_BYTES,
            "payload_bytes": PAYLOAD_BYTES,
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "wal_high_watermark_bytes": WAL_HIGH_WATERMARK_BYTES,
            "throttled_quota": THROTTLED_QUOTA,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "regime_shift_tick": REGIME_SHIFT_TICK if mode == "batch3_regime_shift" else None,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot_b3" else None,
            "controllers": list(controllers),
            "seeds": list(seeds),
        },
        "trials": trials,
        "paired_verdicts": _compute_b3_verdicts(mode, trials),
        "ledger": ledger,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Prospective SQLite WAL Batch 3 (stationary & regime-shift).")
    parser.add_argument("--mode", choices=VALID_B3_MODES, required=True)
    parser.add_argument("--freeze-manifest", type=Path, default=None)
    parser.add_argument("--freeze-sha", type=str, default=None)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()
    if args.out is not None and args.out.exists():
        raise FileExistsError(f"Refusing to overwrite existing prospective output file: {args.out}")

    seeds = (
        PILOT_B3_SEEDS
        if args.mode == "pilot_b3"
        else (BATCH3_STATIONARY_SEEDS if args.mode == "batch3_stationary" else BATCH3_REGIME_SHIFT_SEEDS)
    )
    res = run_b3_batch(
        mode=args.mode,
        seeds=seeds,
        controllers=B3_CONTROLLERS,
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
