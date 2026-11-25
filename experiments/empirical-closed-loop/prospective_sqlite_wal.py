"""Prospective Real-Engine Test (Bridge 4): SQLite WAL contention under pinned readers.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026).
Pure Python 3.11 stdlib (``sqlite3``, ``os``, ``subprocess``, ``tempfile``, ``hashlib``, ``json``, ``random``).

Runs real disposable SQLite databases in WAL mode (``PRAGMA page_size=4096`` set BEFORE
``PRAGMA journal_mode=WAL``, ``PRAGMA wal_autocheckpoint=0``, ``PRAGMA synchronous=OFF``) with:
- Real writer transactions inserting variable-burst payload rows;
- Non-overlapping deterministic schedule of short transient readers (2..3 ticks) and long
  pinning readers (6..12 ticks), guaranteeing identical ``readers_admitted`` across all paired arms;
- Real ``PRAGMA wal_checkpoint(TRUNCATE)`` calls returning OS-enforced ``(busy, log, ckpt)``;
- Pre-TRUNCATE and post-TRUNCATE OS ``os.path.getsize(db + '-wal')`` measurements capturing
  mid-tick over-budget bursts before checkpoint truncation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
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

# Frozen experimental constants
HORIZON_TICKS = 60
PAGE_SIZE_BYTES = 4096
PAYLOAD_BYTES = 1800
WAL_BUDGET_BYTES = 165_000           # ~40 pages hard WAL ceiling
WAL_HIGH_WATERMARK_BYTES = 115_000   # ~70% budget for proxy-only wal_size_only controller
WAL_LOW_WATERMARK_BYTES = 55_000     # lower byte threshold sensitivity comparator
FULL_BURST_CAP = 14
THROTTLED_QUOTA = 1
ACTUATION_LATENCY_TICKS = 3          # cooperative reader drain latency once yield is signalled
ACTUATION_RESERVE_BYTES = ACTUATION_LATENCY_TICKS * 32_000  # 96,000B reserve (trigger at 69,000B while stalled)

PILOT_SEEDS = list(range(1, 7))
BATCH1_SEEDS = list(range(1001, 1041))
BATCH2_SEEDS = list(range(2001, 2041))
BATCH1_CONTROLLERS: tuple[str, ...] = (
    "wal_size_only",
    "wal_size_low_wm",
    "checkpoint_immediate",
    "ville_checkpoint_v1",
)
BATCH2_CONTROLLERS: tuple[str, ...] = (
    "wal_size_only",
    "wal_size_low_wm",
    "checkpoint_immediate",
    "ville_checkpoint_v1",
    "ville_actuation_aware_v2",
)
VALID_MODES: tuple[str, ...] = ("pilot", "batch1", "batch2")
MIN_SQLITE_VERSION = (3, 35, 0)


def generate_schedule(seed: int, horizon: int = HORIZON_TICKS) -> list[dict[str, Any]]:
    """Generate a deterministic bursty-writer + non-overlapping reader schedule from ``seed``."""
    rng = random.Random(f"ecl_sqlite_wal_v2/{seed}")
    schedule: list[dict[str, Any]] = []
    cooldown = 0
    for t in range(horizon):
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


def _decide_controller(
    ctrl_name: str,
    *,
    wal_bytes: int,
    busy: int,
    log_frames: int,
    ckpt_frames: int,
    ville_observations: list[float],
    ville_engine: VilleEProcess,
) -> tuple[bool, bool, str]:
    """Return ``(throttle_writes, signal_reader_yield, reason)`` for controller ``ctrl_name``."""
    is_stalled = (busy == 1) or (log_frames > 0 and ckpt_frames < log_frames)

    if ctrl_name == "wal_size_only":
        alarm = wal_bytes >= WAL_HIGH_WATERMARK_BYTES
        return alarm, alarm, "wal_bytes>=high_wm" if alarm else "ok"

    if ctrl_name == "wal_size_low_wm":
        alarm = wal_bytes >= WAL_LOW_WATERMARK_BYTES
        return alarm, alarm, "wal_bytes>=low_wm" if alarm else "ok"

    if ctrl_name == "checkpoint_immediate":
        return is_stalled, is_stalled, "checkpoint_stalled_immediate" if is_stalled else "ok"

    if ctrl_name == "ville_checkpoint_v1":
        # v1 guarded controller: monitors binary checkpoint-stall signal via KT VilleEProcess
        # (p0=0.18, alpha=0.05) across both back-to-back and fresh pinned readers.
        # Intentionally does NOT reserve actuation latency (delta_act) ahead of high-water bursts.
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "ville_under_threshold"

    if ctrl_name == "ville_actuation_aware_v2":
        # v2 loop-back controller: preserves Ville stall filtering against short transient readers
        # while reserving ACTUATION_RESERVE_BYTES (delta_act * 32KB) when checkpoint-stalled.
        if (not is_stalled) and wal_bytes == 0:
            ville_observations.clear()
            return False, False, "wal_clear"
        ville_observations.append(1.0 if is_stalled else 0.0)
        res = ville_engine.run_betting_kt(ville_observations, 0.18)
        if is_stalled and wal_bytes >= (WAL_BUDGET_BYTES - ACTUATION_RESERVE_BYTES):
            return True, True, "stalled_latency_headroom_reserved"
        if res.refuted:
            return True, True, f"ville_kt_refuted_at_{len(ville_observations)}"
        return False, False, "ville_and_headroom_ok"

    raise ValueError(f"Unknown controller {ctrl_name!r}")


def run_single_trial(seed: int, ctrl_name: str, schedule: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Execute one real SQLite WAL trial in a private temporary directory and clean up."""
    if sqlite3.sqlite_version_info < MIN_SQLITE_VERSION:
        raise RuntimeError(
            f"SQLite >= {MIN_SQLITE_VERSION} required, found {sqlite3.sqlite_version}"
        )

    tmpdir = tempfile.mkdtemp(prefix=f"ecl_wal_{ctrl_name}_{seed}_")
    db_path = Path(tmpdir) / "wal_trial.db"
    wal_path = Path(tmpdir) / "wal_trial.db-wal"
    payload_str = ("S" + str(seed % 10)) * (PAYLOAD_BYTES // 2)

    w_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    r_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    try:
        w_conn.execute("PRAGMA busy_timeout=0")
        r_conn.execute("PRAGMA busy_timeout=0")
        # Set page_size BEFORE switching to WAL mode and creating tables.
        w_conn.execute(f"PRAGMA page_size={PAGE_SIZE_BYTES}")
        w_conn.execute("PRAGMA journal_mode=WAL")
        actual_page_size = int(w_conn.execute("PRAGMA page_size").fetchone()[0])
        if actual_page_size != PAGE_SIZE_BYTES:
            raise RuntimeError(f"Expected PRAGMA page_size={PAGE_SIZE_BYTES}, got {actual_page_size}")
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

        ville_engine = VilleEProcess(alpha=Fraction(1, 20))
        ville_obs: list[float] = []

        peak_wal_bytes = 0
        max_queue_backlog = 0
        throttled_ticks = 0
        readers_admitted = 0
        alarms_fired = 0
        forced_releases = 0
        false_alarms_on_short_readers = 0

        # Episode-scoped timestamps preserved across post-breach ticks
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

            started_reader_dur = int(step["reader_dur"])
            if started_reader_dur > 0:
                if reader_active:
                    raise RuntimeError(
                        f"Schedule overlap at tick={t} seed={seed}: active reader cannot overlap"
                    )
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

            throttle, sig_yield, reason = _decide_controller(
                ctrl_name,
                wal_bytes=wal_bytes_before,
                busy=last_busy,
                log_frames=last_log_frames,
                ckpt_frames=last_ckpt_frames,
                ville_observations=ville_obs,
                ville_engine=ville_engine,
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

            quota = THROTTLED_QUOTA if throttle else FULL_BURST_CAP
            to_write = min(pending_queue, quota)
            if to_write > 0:
                w_conn.execute("BEGIN")
                w_conn.executemany(
                    "INSERT INTO events(tick, payload) VALUES (?, ?)",
                    [(t, payload_str) for _ in range(to_write)],
                )
                w_conn.execute("COMMIT")
                pending_queue -= to_write

            # Sample OS WAL size immediately after write COMMIT, BEFORE checkpoint truncation.
            wal_bytes_after_write = wal_path.stat().st_size if wal_path.exists() else 0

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

            # Immediate write-throttle actuation when NO reader is pinning or releasing naturally this tick.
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
        try:
            r_conn.close()
        except Exception:
            pass
        try:
            w_conn.close()
        except Exception:
            pass
        shutil.rmtree(tmpdir, ignore_errors=True)


def _verify_freeze_and_git(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str],
    freeze_manifest_path: Path | None,
    freeze_sha: str | None,
) -> str:
    """Enforce unbypassable SHA-256 + git clean-working-tree anchoring for frozen prospective batches."""
    if freeze_manifest_path is None or not freeze_manifest_path.exists():
        raise ValueError(f"Mode {mode!r} requires existing --freeze-manifest path")
    manifest_bytes = freeze_manifest_path.read_bytes()
    actual_sha = hashlib.sha256(manifest_bytes).hexdigest()
    if not freeze_sha or actual_sha != freeze_sha:
        raise ValueError(
            f"Freeze SHA mismatch for {mode}: expected {freeze_sha!r}, actual {actual_sha!r}"
        )
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    if manifest.get("mode") != mode:
        raise ValueError(f"Manifest mode {manifest.get('mode')!r} != requested {mode!r}")
    if list(manifest.get("seeds", [])) != list(seeds):
        raise ValueError("Manifest seeds do not match requested run seeds verbatim")
    if list(manifest.get("controllers", [])) != list(controllers):
        raise ValueError("Manifest controllers do not match requested controllers verbatim")
    if not set(manifest.get("pilot_seeds_excluded", [])).isdisjoint(set(seeds)):
        raise ValueError("Prospective batch seeds overlap pilot_seeds_excluded")
    if mode == "batch2" and not set(manifest.get("batch1_seeds_excluded", [])).isdisjoint(set(seeds)):
        raise ValueError("Batch 2 seeds overlap batch1_seeds_excluded")

    file_hashes = manifest.get("file_sha256")
    if not isinstance(file_hashes, dict) or not file_hashes:
        raise ValueError("Manifest file_sha256 must be a non-empty dictionary")

    protocol_rel = (
        "experiments/empirical-closed-loop/PROTOCOL.md"
        if mode == "batch1"
        else "experiments/empirical-closed-loop/PROTOCOL-BATCH2.md"
    )
    required_files = {
        protocol_rel,
        "experiments/empirical-closed-loop/prospective_sqlite_wal.py",
        "experiments/empirical-closed-loop/computed_ledger.py",
        "experiments/empirical-closed-loop/independent_checks.py",
        "experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py",
    }
    missing_req = sorted(required_files - set(file_hashes.keys()))
    if missing_req:
        raise ValueError(f"Freeze manifest omits required dependency files: {missing_req}")

    for rel_path, expected_file_sha in file_hashes.items():
        fpath = REPO_ROOT / rel_path
        if not fpath.exists():
            raise ValueError(f"Frozen file missing: {rel_path}")
        f_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if f_sha != expected_file_sha:
            raise ValueError(
                f"Frozen file modified after freeze ({rel_path}): expected {expected_file_sha}, got {f_sha}"
            )

    try:
        manifest_rel = str(freeze_manifest_path.resolve().relative_to(REPO_ROOT.resolve()))
    except ValueError:
        manifest_rel = str(freeze_manifest_path)

    paths_to_check = list(file_hashes.keys()) + [manifest_rel]
    dirty = subprocess.run(
        ["git", "status", "--porcelain", "--", *paths_to_check],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    if dirty.stdout.strip():
        raise ValueError(
            "Prospective freeze requires all frozen files and manifest committed cleanly in git:\n"
            + dirty.stdout.strip()
        )
    head = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return head.stdout.strip()


def run_batch(
    *,
    mode: str,
    seeds: Sequence[int],
    controllers: Sequence[str],
    freeze_manifest_path: Path | None = None,
    freeze_sha: str | None = None,
) -> dict[str, Any]:
    """Run paired controllers across ``seeds`` and assemble the computed Ville breach ledger."""
    if mode not in VALID_MODES:
        raise ValueError(f"Unsupported mode {mode!r}; expected one of {VALID_MODES}")

    git_head_sha: str | None = None
    if mode in ("batch1", "batch2"):
        git_head_sha = _verify_freeze_and_git(
            mode=mode,
            seeds=seeds,
            controllers=controllers,
            freeze_manifest_path=freeze_manifest_path,
            freeze_sha=freeze_sha,
        )

    trials: list[dict[str, Any]] = []
    for seed in seeds:
        sched = generate_schedule(seed, HORIZON_TICKS)
        res_by_ctrl: dict[str, Any] = {}
        for ctrl in controllers:
            res_by_ctrl[ctrl] = run_single_trial(seed, ctrl, sched)
        trials.append({"seed": seed, "results": res_by_ctrl})

    bundles: list[PremiseEvidenceBundle] = []
    base_ctrl = controllers[0]
    base_writes = sum(tr["results"][base_ctrl]["completed_writes"] for tr in trials)
    for ctrl in controllers:
        breach_flags = tuple(1.0 if tr["results"][ctrl]["budget_breached"] else 0.0 for tr in trials)
        late_flags = [tr["results"][ctrl]["late_actuation"] for tr in trials]
        n_breaches = sum(1 for tr in trials if tr["results"][ctrl]["budget_breached"])
        ctrl_writes = sum(tr["results"][ctrl]["completed_writes"] for tr in trials)
        short_false_alarms = sum(tr["results"][ctrl]["false_alarms_on_short_readers"] for tr in trials)
        ctrl_throttled = sum(tr["results"][ctrl]["throttled_ticks"] for tr in trials)
        ctrl_max_q = max(tr["results"][ctrl]["max_queue_backlog"] for tr in trials)
        throughput_ratio = ctrl_writes / base_writes if base_writes > 0 else 0.0
        bundles.append(
            PremiseEvidenceBundle(
                premise_id=f"sqlite_wal_{ctrl}_breach_rate_le_010",
                statement=(
                    f"Controller {ctrl} keeps SQLite WAL budget breach rate <= 0.10 across {len(trials)} schedules."
                ),
                lean_ref="Becoming.SeamLoop.recognition_backedge_early_saves_vs_late_collapses",
                observer_grain=(
                    "os_wal_and_checkpoint"
                    if ctrl not in ("wal_size_only", "wal_size_low_wm")
                    else "os_wal_size_only"
                ),
                evidence_basis=(
                    f"{n_breaches}/{len(trials)} breaches, writes={ctrl_writes} "
                    f"(ratio={throughput_ratio:.3f} vs {base_ctrl}), "
                    f"late_actuations={sum(late_flags)}, short_reader_false_alarms={short_false_alarms}, "
                    f"throttled_ticks={ctrl_throttled}"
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
                    "total_writes": ctrl_writes,
                    "throughput_ratio": throughput_ratio,
                    "late_actuations": sum(late_flags),
                    "false_alarms_on_short_readers": short_false_alarms,
                    "throttled_ticks": ctrl_throttled,
                    "max_queue_backlog": ctrl_max_q,
                },
            )
        )

    ledger = build_computed_ledger(
        f"prospective_sqlite_wal_{mode}",
        bundles,
        study_standing="PROSPECTIVE_PRE_REGISTERED" if mode != "pilot" else "RETROSPECTIVE_CRACK_FINDER",
        metadata={
            "mode": mode,
            "seeds": list(seeds),
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot" else None,
        },
    )

    return {
        "bridge": "prospective_sqlite_wal",
        "mode": mode,
        "config": {
            "horizon_ticks": HORIZON_TICKS,
            "page_size_bytes": PAGE_SIZE_BYTES,
            "payload_bytes": PAYLOAD_BYTES,
            "wal_budget_bytes": WAL_BUDGET_BYTES,
            "wal_high_watermark_bytes": WAL_HIGH_WATERMARK_BYTES,
            "wal_low_watermark_bytes": WAL_LOW_WATERMARK_BYTES,
            "full_burst_cap": FULL_BURST_CAP,
            "throttled_quota": THROTTLED_QUOTA,
            "actuation_latency_ticks": ACTUATION_LATENCY_TICKS,
            "sqlite_version": sqlite3.sqlite_version,
            "git_head_sha": git_head_sha,
            "freeze_sha": freeze_sha if mode != "pilot" else None,
            "controllers": list(controllers),
            "seeds": list(seeds),
        },
        "trials": trials,
        "ledger": ledger,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Prospective SQLite WAL contention test.")
    parser.add_argument("--mode", choices=("pilot", "batch1", "batch2"), required=True)
    parser.add_argument("--freeze-manifest", type=Path, default=None)
    parser.add_argument("--freeze-sha", type=str, default=None)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    if args.mode == "pilot":
        seeds = PILOT_SEEDS
        controllers = BATCH2_CONTROLLERS
    elif args.mode == "batch1":
        seeds = BATCH1_SEEDS
        controllers = BATCH1_CONTROLLERS
    else:
        seeds = BATCH2_SEEDS
        controllers = BATCH2_CONTROLLERS

    res = run_batch(
        mode=args.mode,
        seeds=seeds,
        controllers=controllers,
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
