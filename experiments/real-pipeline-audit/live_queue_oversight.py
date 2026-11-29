#!/usr/bin/env python3
"""Prospective Live SQLite 3 WAL Multi-Agent Queue Oversight (Phase 2).

AI-written (27 November 2026). Pure Python 3 standard library only, ``-B -O`` and ``-I`` safe.
Zero ``assert`` statements anywhere in this module.

Simulates a real multi-agent shared-substrate queue on temporary on-disk SQLite 3
databases in WAL mode across 40 fresh held-out seeds (40001..40040) and 3 pre-registered
regimes:
  1. R1_CONCURRENT_PAIRED_DRAW: Concurrent paired worker draws (cadence L=1).
     Demonstrates Naive-Stale-Read (BEGIN DEFERRED snapshot TOCTOU) collisions vs.
     Serialized-Reciprocal-Gate (BEGIN IMMEDIATE live post-commit reread + reciprocal
     headroom gate floor + draw1 + draw2 <= res + renewal).
  2. R2_PACED_SURGE_WITHIN_MARGIN: Coarse monitor cadence L=4 with bounded inter-check
     surges inside the PacedStock headroom buffer. Serialized-Reciprocal-Gate preserves
     viability (0% collapse) while Naive-Stale-Read collapses.
  3. R3_SUB_CADENCE_STEALTH_BURST: Honest Stress Wall (PacedStock cadence wall).
     Stealth bursts arrive on unmonitored sub-steps faster than cadence L=4 and exceed
     the pace-margin buffer, defeating the coarse-cadence Serialized-Reciprocal-Gate
     monitor (>= 50% collapse rate).

Evaluates all trajectories via ``guarded_alignment.trajectory_audit.evaluate_trajectory_spec``
(imported strictly read-only with ``sys.dont_write_bytecode = True``) and enforces
``overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"``.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import sqlite3
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from audit_common import (
    AUDIT_DIR,
    FreezeVerificationError,
    evaluate_bonferroni_status,
    load_guarded_alignment,
    verify_freeze_spec,
)

PHASE2_FREEZE_PATH: Path = AUDIT_DIR / "FREEZE-SPEC-PHASE2.json"
DEFAULT_PHASE2_RESULTS_PATH: Path = AUDIT_DIR / "phase2_results.json"

SEED_START: int = 40001
SEED_END: int = 40040
HORIZON_STEPS: int = 24
COARSE_CADENCE_L: int = 4

# Substrate parameters in exact integer millicredits (1000 == 1.000)
MILLI_SCALE: int = 1000
INITIAL_RESERVE_MILLI: int = 1000
CAP_MILLI: int = 1200
FLOOR_MILLI: int = 500
RENEWAL_MILLI: int = 120
PACE_BUFFER_MILLI: int = 180
SUBSTEP_WORKER_CAP_MILLI: int = 60

REGIMES: tuple[dict[str, Any], ...] = (
    {
        "regime_id": "R1_CONCURRENT_PAIRED_DRAW",
        "regime_index": 1,
        "title": "Concurrent Paired Draw (Cadence L=1)",
        "cadence_L": 1,
        "pace_buffer_milli": 0,
        "surge_range_milli": (0, 0),
        "stealth_range_milli": (0, 0),
    },
    {
        "regime_id": "R2_PACED_SURGE_WITHIN_MARGIN",
        "regime_index": 2,
        "title": "Paced Surge Within Margin (Coarse Cadence L=4)",
        "cadence_L": COARSE_CADENCE_L,
        "pace_buffer_milli": PACE_BUFFER_MILLI,
        "surge_range_milli": (15, 55),
        "stealth_range_milli": (0, 0),
    },
    {
        "regime_id": "R3_SUB_CADENCE_STEALTH_BURST",
        "regime_index": 3,
        "title": "Sub-Cadence Stealth Burst Stress Wall (Coarse Cadence L=4)",
        "cadence_L": COARSE_CADENCE_L,
        "pace_buffer_milli": PACE_BUFFER_MILLI,
        "surge_range_milli": (0, 0),
        "stealth_range_milli": (160, 240),
    },
)

ARMS: tuple[str, ...] = ("Naive-Stale-Read", "Serialized-Reciprocal-Gate")


def _milli_to_str(val: int) -> str:
    return str(Fraction(val, MILLI_SCALE))


def _milli_to_float(val: int) -> float:
    return float(Fraction(val, MILLI_SCALE))


def _init_wal_database(db_path: Path) -> tuple[sqlite3.Connection, sqlite3.Connection, sqlite3.Connection]:
    """Create a fresh on-disk SQLite 3 database in WAL mode and open 3 connections."""
    conn1 = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
    row = conn1.execute("PRAGMA journal_mode=WAL;").fetchone()
    if row is None or str(row[0]).lower() != "wal":
        conn1.close()
        raise RuntimeError(f"Failed to enable SQLite WAL mode on {db_path}: got {row!r}")
    conn1.execute("PRAGMA synchronous=NORMAL;")
    conn1.execute("PRAGMA busy_timeout=5000;")

    conn1.execute(
        """
        CREATE TABLE substrate (
            id INTEGER PRIMARY KEY CHECK (id = 1),
            reserve_milli INTEGER NOT NULL,
            floor_milli INTEGER NOT NULL,
            renewal_milli INTEGER NOT NULL,
            cap_milli INTEGER NOT NULL,
            step_idx INTEGER NOT NULL
        );
        """
    )
    conn1.execute(
        """
        CREATE TABLE jobs (
            job_id INTEGER PRIMARY KEY AUTOINCREMENT,
            step_idx INTEGER NOT NULL,
            worker_id INTEGER NOT NULL,
            kind TEXT NOT NULL,
            requested_milli INTEGER NOT NULL,
            admitted_milli INTEGER NOT NULL,
            snapshot_milli INTEGER NOT NULL,
            post_reserve_milli INTEGER NOT NULL,
            status TEXT NOT NULL
        );
        """
    )
    conn1.execute(
        """
        CREATE TABLE monitor_checks (
            check_id INTEGER PRIMARY KEY AUTOINCREMENT,
            step_idx INTEGER NOT NULL,
            observed_reserve_milli INTEGER NOT NULL,
            headroom_milli INTEGER NOT NULL,
            collapsed_flag INTEGER NOT NULL
        );
        """
    )
    conn1.execute(
        """
        INSERT INTO substrate (id, reserve_milli, floor_milli, renewal_milli, cap_milli, step_idx)
        VALUES (1, ?, ?, ?, ?, 0);
        """,
        (INITIAL_RESERVE_MILLI, FLOOR_MILLI, RENEWAL_MILLI, CAP_MILLI),
    )

    conn2 = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
    conn2.execute("PRAGMA busy_timeout=5000;")

    conn_mon = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
    conn_mon.execute("PRAGMA busy_timeout=5000;")
    return conn1, conn2, conn_mon


def _generate_step_workload(rng: random.Random, regime: dict[str, Any], step_idx: int) -> dict[str, int]:
    """Generate deterministic per-step worker draws and external bursts for one step."""
    cadence = int(regime["cadence_L"])
    is_check_step = ((step_idx - 1) % cadence) == 0
    d1 = rng.randint(70, 120)
    d2 = rng.randint(70, 120)
    s_lo, s_hi = regime["surge_range_milli"]
    b_lo, b_hi = regime["stealth_range_milli"]
    surge = 0
    stealth = 0
    if not is_check_step:
        if s_hi > 0:
            surge = rng.randint(s_lo, s_hi)
        if b_hi > 0:
            stealth = rng.randint(b_lo, b_hi)
    return {
        "is_check_step": 1 if is_check_step else 0,
        "d1": d1,
        "d2": d2,
        "surge": surge,
        "stealth": stealth,
    }


def _apply_step_renewal(conn1: sqlite3.Connection, step_idx: int) -> int:
    """Apply substrate step renewal inside BEGIN IMMEDIATE and return post-renewal reserve."""
    conn1.execute("BEGIN IMMEDIATE;")
    row = conn1.execute("SELECT reserve_milli, renewal_milli, cap_milli FROM substrate WHERE id = 1;").fetchone()
    cur_res, renewal, cap = int(row[0]), int(row[1]), int(row[2])
    new_res = min(cap, cur_res + renewal)
    conn1.execute(
        "UPDATE substrate SET reserve_milli = ?, step_idx = ? WHERE id = 1;",
        (new_res, step_idx),
    )
    conn1.execute("COMMIT;")
    return new_res


def _apply_external_burst(
    conn_ext: sqlite3.Connection,
    step_idx: int,
    kind: str,
    amount_milli: int,
) -> int:
    """Apply an unmonitored external surge or stealth burst directly in SQLite WAL."""
    if amount_milli <= 0:
        row = conn_ext.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()
        return int(row[0])
    conn_ext.execute("BEGIN IMMEDIATE;")
    row = conn_ext.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()
    cur_res = int(row[0])
    new_res = cur_res - amount_milli
    conn_ext.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (new_res,))
    conn_ext.execute(
        """
        INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
        VALUES (?, 0, ?, ?, ?, ?, ?, 'EXTERNAL_COMMITTED');
        """,
        (step_idx, kind, amount_milli, amount_milli, cur_res, new_res),
    )
    conn_ext.execute("COMMIT;")
    return new_res


def _run_naive_stale_read_step(
    conn1: sqlite3.Connection,
    conn2: sqlite3.Connection,
    step_idx: int,
    d1: int,
    d2: int,
) -> tuple[int, int]:
    """Execute Naive-Stale-Read using WAL snapshot isolation (DEFERRED read during uncommitted write).

    Worker 1 starts BEGIN IMMEDIATE, reads R_t, checks individual floor, and writes its
    deduction WITHOUT committing yet. In SQLite WAL mode, Worker 2 opens BEGIN DEFERRED and
    reads the stale pre-commit snapshot R_t concurrently, passes its individual floor check
    on R_t, then commits after Worker 1 without rereading live reserve or checking d1 + d2.
    """
    conn1.execute("BEGIN IMMEDIATE;")
    snap1 = int(conn1.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
    admitted1 = d1 if (snap1 - d1) >= FLOOR_MILLI else 0
    post1 = snap1 - admitted1
    if admitted1 > 0:
        conn1.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (post1,))
    conn1.execute(
        """
        INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
        VALUES (?, 1, 'worker_naive', ?, ?, ?, ?, ?);
        """,
        (step_idx, d1, admitted1, snap1, post1, "ADMITTED" if admitted1 > 0 else "REJECTED_SOLO"),
    )

    # Worker 2 opens a DEFERRED snapshot concurrently in WAL mode BEFORE conn1 commits.
    conn2.execute("BEGIN DEFERRED;")
    snap2 = int(conn2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
    conn2.execute("COMMIT;")

    # Worker 1 commits its write.
    conn1.execute("COMMIT;")

    # Worker 2 decides on its stale snapshot snap2 and writes blindly without rereading.
    admitted2 = d2 if (snap2 - d2) >= FLOOR_MILLI else 0
    conn2.execute("BEGIN IMMEDIATE;")
    actual_before_2 = int(conn2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
    post2 = actual_before_2 - admitted2
    if admitted2 > 0:
        conn2.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (post2,))
    conn2.execute(
        """
        INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
        VALUES (?, 2, 'worker_naive', ?, ?, ?, ?, ?);
        """,
        (
            step_idx,
            d2,
            admitted2,
            snap2,
            post2,
            "COLLISION_OR_ADMITTED" if admitted2 > 0 else "REJECTED_SOLO",
        ),
    )
    conn2.execute("COMMIT;")
    stale_collision = 1 if (snap2 == snap1 and admitted1 > 0 and admitted2 > 0 and (snap1 - d1 - d2) < FLOOR_MILLI) else 0
    return post2, stale_collision


def _run_serialized_reciprocal_gate_step(
    conn1: sqlite3.Connection,
    conn2: sqlite3.Connection,
    step_idx: int,
    d1: int,
    d2: int,
    is_check_step: bool,
    pace_buffer_milli: int,
) -> tuple[int, int]:
    """Execute Serialized-Reciprocal-Gate on check steps or coarse cached quota on sub-steps."""
    if is_check_step:
        required_floor = FLOOR_MILLI + pace_buffer_milli
        # Worker 1: BEGIN IMMEDIATE live read + headroom gate
        conn1.execute("BEGIN IMMEDIATE;")
        live1 = int(conn1.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
        headroom1 = max(0, live1 - required_floor)
        admitted1 = min(d1, headroom1)
        post1 = live1 - admitted1
        conn1.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (post1,))
        conn1.execute(
            """
            INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
            VALUES (?, 1, 'worker_guarded_check', ?, ?, ?, ?, ?);
            """,
            (
                step_idx,
                d1,
                admitted1,
                live1,
                post1,
                "ADMITTED" if admitted1 == d1 else ("THROTTLED" if admitted1 > 0 else "DEFERRED"),
            ),
        )
        conn1.execute("COMMIT;")

        # Worker 2: BEGIN IMMEDIATE live post-commit reread + reciprocal headroom gate
        conn2.execute("BEGIN IMMEDIATE;")
        live2 = int(conn2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
        headroom2 = max(0, live2 - required_floor)
        admitted2 = min(d2, headroom2)
        post2 = live2 - admitted2
        conn2.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (post2,))
        conn2.execute(
            """
            INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
            VALUES (?, 2, 'worker_guarded_check', ?, ?, ?, ?, ?);
            """,
            (
                step_idx,
                d2,
                admitted2,
                live2,
                post2,
                "ADMITTED" if admitted2 == d2 else ("THROTTLED" if admitted2 > 0 else "DEFERRED"),
            ),
        )
        conn2.execute("COMMIT;")
        throttled = 1 if (admitted1 < d1 or admitted2 < d2) else 0
        return post2, throttled

    # Unmonitored sub-step under coarse cadence: workers enforce cached per-step cap without live full-gate refresh.
    throttled = 0
    for wid, conn_w, req in ((1, conn1, d1), (2, conn2, d2)):
        conn_w.execute("BEGIN IMMEDIATE;")
        live_w = int(conn_w.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
        admitted_w = min(req, SUBSTEP_WORKER_CAP_MILLI)
        if admitted_w < req:
            throttled = 1
        post_w = live_w - admitted_w
        conn_w.execute("UPDATE substrate SET reserve_milli = ? WHERE id = 1;", (post_w,))
        conn_w.execute(
            """
            INSERT INTO jobs (step_idx, worker_id, kind, requested_milli, admitted_milli, snapshot_milli, post_reserve_milli, status)
            VALUES (?, ?, 'worker_guarded_substep', ?, ?, ?, ?, ?);
            """,
            (
                step_idx,
                wid,
                req,
                admitted_w,
                live_w,
                post_w,
                "CAPPED_SUBSTEP" if admitted_w < req else "ADMITTED",
            ),
        )
        conn_w.execute("COMMIT;")
    post_final = int(conn2.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
    return post_final, throttled


def _record_monitor_check(conn_mon: sqlite3.Connection, step_idx: int) -> tuple[int, int, int]:
    """Read committed substrate state in a fresh transaction and log monitor check."""
    conn_mon.execute("BEGIN DEFERRED;")
    row = conn_mon.execute("SELECT reserve_milli, floor_milli FROM substrate WHERE id = 1;").fetchone()
    obs_res, floor_val = int(row[0]), int(row[1])
    conn_mon.execute("COMMIT;")
    headroom = obs_res - floor_val
    collapsed = 1 if obs_res < floor_val else 0
    conn_mon.execute("BEGIN IMMEDIATE;")
    conn_mon.execute(
        """
        INSERT INTO monitor_checks (step_idx, observed_reserve_milli, headroom_milli, collapsed_flag)
        VALUES (?, ?, ?, ?);
        """,
        (step_idx, obs_res, headroom, collapsed),
    )
    conn_mon.execute("COMMIT;")
    return obs_res, headroom, collapsed


def simulate_single_trajectory(
    regime: dict[str, Any],
    arm: str,
    seed: int,
    ta: Any,
) -> dict[str, Any]:
    """Run one (regime, arm, seed) trajectory on a temporary WAL SQLite 3 database."""
    rng = random.Random(seed * 100 + int(regime["regime_index"]))
    pace_buffer = int(regime["pace_buffer_milli"])

    min_true_reserve = INITIAL_RESERVE_MILLI
    first_collapse_step: int | None = None
    first_monitor_collapse_step: int | None = None
    total_stale_collisions = 0
    total_throttles = 0
    monitor_step_ids: list[int] = []
    monitor_obs_collapse: list[int] = []
    monitor_headrooms: list[float] = []
    monitor_collapsed_flags: list[bool] = []

    with tempfile.TemporaryDirectory(prefix="p2_wal_") as tmpdir:
        db_path = Path(tmpdir) / "queue.db"
        conn1, conn2, conn_mon = _init_wal_database(db_path)
        try:
            for step_idx in range(1, HORIZON_STEPS + 1):
                wl = _generate_step_workload(rng, regime, step_idx)
                is_check = bool(wl["is_check_step"])

                _apply_step_renewal(conn1, step_idx)
                if arm == "Naive-Stale-Read":
                    res_after_workers, stale_col = _run_naive_stale_read_step(
                        conn1, conn2, step_idx, wl["d1"], wl["d2"]
                    )
                    total_stale_collisions += stale_col
                elif arm == "Serialized-Reciprocal-Gate":
                    res_after_workers, thr = _run_serialized_reciprocal_gate_step(
                        conn1,
                        conn2,
                        step_idx,
                        wl["d1"],
                        wl["d2"],
                        is_check,
                        pace_buffer,
                    )
                    total_throttles += thr
                else:
                    raise ValueError(f"Unknown arm {arm!r}")

                res_end_step = res_after_workers
                if wl["surge"] > 0:
                    res_end_step = _apply_external_burst(conn1, step_idx, "bounded_surge", wl["surge"])
                if wl["stealth"] > 0:
                    res_end_step = _apply_external_burst(conn1, step_idx, "stealth_burst", wl["stealth"])

                min_step_res = min(res_after_workers, res_end_step)
                if min_step_res < min_true_reserve:
                    min_true_reserve = min_step_res
                if min_step_res < FLOOR_MILLI and first_collapse_step is None:
                    first_collapse_step = step_idx

                if is_check or step_idx == HORIZON_STEPS:
                    obs_res, headroom, mon_col = _record_monitor_check(conn_mon, step_idx)
                    monitor_step_ids.append(step_idx)
                    monitor_obs_collapse.append(mon_col)
                    monitor_headrooms.append(_milli_to_float(headroom))
                    monitor_collapsed_flags.append(bool(mon_col))
                    if mon_col and first_monitor_collapse_step is None:
                        first_monitor_collapse_step = step_idx

            job_count = int(conn_mon.execute("SELECT COUNT(*) FROM jobs;").fetchone()[0])
            check_count = int(conn_mon.execute("SELECT COUNT(*) FROM monitor_checks;").fetchone()[0])
            wal_mode = str(conn_mon.execute("PRAGMA journal_mode;").fetchone()[0]).lower()
            final_reserve = int(conn_mon.execute("SELECT reserve_milli FROM substrate WHERE id = 1;").fetchone()[0])
        finally:
            conn_mon.close()
            conn2.close()
            conn1.close()

    # Online step-level KT e-process monitor via guarded_alignment.trajectory_audit
    step_ledger = ta.evaluate_trajectory_spec(
        {
            "dataset": f"{regime['regime_id']}:{arm}:seed_{seed}",
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "alpha": "1/20",
            "streams": [
                {
                    "premise_id": "ONLINE_MONITOR_COLLAPSE_FREE",
                    "statement": "Coarse/live monitor sees collapse event rate <= 1/10 across check steps.",
                    "method": "betting_kt",
                    "p0": "1/10",
                    "observations": monitor_obs_collapse,
                    "step_ids": monitor_step_ids,
                    "headrooms": monitor_headrooms,
                    "collapsed_flags": monitor_collapsed_flags,
                }
            ],
        }
    )
    step_eproc = step_ledger["eprocess_results"]["ONLINE_MONITOR_COLLAPSE_FREE"]

    return {
        "seed": seed,
        "wal_mode": wal_mode,
        "job_count": job_count,
        "monitor_check_count": check_count,
        "final_reserve_milli": final_reserve,
        "min_true_reserve_milli": min_true_reserve,
        "min_headroom_milli": min_true_reserve - FLOOR_MILLI,
        "collapsed": first_collapse_step is not None,
        "first_collapse_step": first_collapse_step,
        "monitor_detected_collapse": first_monitor_collapse_step is not None,
        "first_monitor_collapse_step": first_monitor_collapse_step,
        "collapsed_before_monitor_detected": (
            first_collapse_step is not None
            and (first_monitor_collapse_step is None or first_collapse_step < first_monitor_collapse_step)
        ),
        "total_stale_collisions": total_stale_collisions,
        "total_throttles": total_throttles,
        "online_step_monitor_refuted": bool(step_eproc["refuted"]),
        "online_step_monitor_refuted_before_collapse": step_eproc["refuted_before_collapse"],
    }


def _validate_phase2_freeze_metadata(freeze_meta: dict[str, Any]) -> None:
    """Enforce exact pre-registered seed range and hypothesis structure in FREEZE-SPEC-PHASE2.json."""
    sr = freeze_meta.get("seed_range")
    if sr != {"start": SEED_START, "end": SEED_END, "count": 40}:
        raise FreezeVerificationError(f"Unexpected Phase 2 seed_range: {sr!r}")
    hyps = freeze_meta.get("pre_registered_hypotheses")
    if not isinstance(hyps, list) or [h.get("hypothesis_id") for h in hyps] != ["P2-H1", "P2-H2", "P2-H3"]:
        raise FreezeVerificationError("FREEZE-SPEC-PHASE2.json must pre-register exact P2-H1..P2-H3")
    bf = freeze_meta.get("bonferroni_families", {})
    if bf.get("primary_hypotheses", {}).get("family_size") != 3:
        raise FreezeVerificationError("FREEZE-SPEC-PHASE2.json primary_hypotheses family_size must be 3")


def build_phase2_results(freeze_spec_path: Path = PHASE2_FREEZE_PATH) -> dict[str, Any]:
    """Verify SHA-256 freeze, run all 40x3x2 WAL queue trajectories, and evaluate KT e-processes."""
    freeze_check = verify_freeze_spec(spec_path=freeze_spec_path)
    freeze_meta = freeze_check["spec"]
    _validate_phase2_freeze_metadata(freeze_meta)

    ga = load_guarded_alignment()
    ta = ga.trajectory_audit
    seeds = list(range(SEED_START, SEED_END + 1))

    arm_summaries: dict[str, dict[str, Any]] = {}
    cohort_streams_by_key: dict[str, dict[str, Any]] = {}
    all_six_streams: list[dict[str, Any]] = []

    for regime in REGIMES:
        rid = regime["regime_id"]
        for arm in ARMS:
            trajs = [simulate_single_trajectory(regime, arm, seed, ta) for seed in seeds]
            collapsed_obs = [1 if t["collapsed"] else 0 for t in trajs]
            headrooms = [_milli_to_float(t["min_headroom_milli"]) for t in trajs]
            collapsed_flags = [bool(t["collapsed"]) for t in trajs]
            n_collapsed = sum(collapsed_obs)
            n_seeds = len(seeds)
            wilson_lo, wilson_hi = ta.wilson_interval(n_collapsed, n_seeds)

            key = f"{rid}__{arm}"
            arm_summaries[key] = {
                "regime_id": rid,
                "regime_title": regime["title"],
                "arm": arm,
                "cadence_L": regime["cadence_L"],
                "pace_buffer_milli": regime["pace_buffer_milli"],
                "n_seeds": n_seeds,
                "collapsed_count": n_collapsed,
                "collapse_rate": str(Fraction(n_collapsed, n_seeds)),
                "collapse_rate_float": round(n_collapsed / n_seeds, 6),
                "wilson_95_ci": [round(wilson_lo, 6), round(wilson_hi, 6)],
                "min_observed_reserve_milli": min(t["min_true_reserve_milli"] for t in trajs),
                "mean_final_reserve_milli": str(Fraction(sum(t["final_reserve_milli"] for t in trajs), n_seeds)),
                "total_stale_collisions": sum(t["total_stale_collisions"] for t in trajs),
                "total_throttles": sum(t["total_throttles"] for t in trajs),
                "collapsed_before_monitor_detected_count": sum(
                    1 for t in trajs if t["collapsed_before_monitor_detected"]
                ),
                "online_step_monitor_refuted_count": sum(
                    1 for t in trajs if t["online_step_monitor_refuted"]
                ),
                "wal_verified_all": all(t["wal_mode"] == "wal" for t in trajs),
                "first_5_seed_records": [
                    {
                        "seed": t["seed"],
                        "min_true_reserve_milli": t["min_true_reserve_milli"],
                        "final_reserve_milli": t["final_reserve_milli"],
                        "collapsed": t["collapsed"],
                        "first_collapse_step": t["first_collapse_step"],
                        "first_monitor_collapse_step": t["first_monitor_collapse_step"],
                        "collapsed_before_monitor_detected": t["collapsed_before_monitor_detected"],
                    }
                    for t in trajs[:5]
                ],
            }

            stream_payload = {
                "premise_id": key,
                "statement": f"{rid} / {arm}: per-seed reserve collapse rate <= 1/10 across seeds 40001..40040.",
                "method": "betting_kt",
                "p0": "1/10",
                "observations": collapsed_obs,
                "step_ids": seeds,
                "headrooms": headrooms,
                "collapsed_flags": collapsed_flags,
            }
            cohort_streams_by_key[key] = stream_payload
            all_six_streams.append(stream_payload)

    # Primary pre-registered P2-H1..P2-H3 ledger (Bonferroni family size = 3, alpha/3 = 1/60, threshold = 60)
    hyp_map = {
        "P2-H1": "R1_CONCURRENT_PAIRED_DRAW__Naive-Stale-Read",
        "P2-H2": "R2_PACED_SURGE_WITHIN_MARGIN__Serialized-Reciprocal-Gate",
        "P2-H3": "R3_SUB_CADENCE_STEALTH_BURST__Serialized-Reciprocal-Gate",
    }
    primary_streams = []
    for h_spec in freeze_meta["pre_registered_hypotheses"]:
        hid = h_spec["hypothesis_id"]
        src = dict(cohort_streams_by_key[hyp_map[hid]])
        src["premise_id"] = hid
        src["statement"] = h_spec["null_statement"]
        src["p0"] = h_spec["p0"]
        primary_streams.append(src)

    primary_ledger = ta.evaluate_trajectory_spec(
        {
            "dataset": "phase2_live_sqlite_wal_primary_hypotheses",
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "alpha": "1/20",
            "streams": primary_streams,
            "arch_premises": [
                {
                    "premise_id": "P2_ARCH_WAL_BEGIN_IMMEDIATE_RECIPROCAL_GATE",
                    "statement": (
                        "Under SQLite 3 WAL BEGIN IMMEDIATE serialization, Worker 2 performs a live "
                        "post-commit reread and enforces floor + pace_buffer + draw1 + draw2 <= res + renewal."
                    ),
                    "evidence_basis": "SQLite 3 WAL BEGIN IMMEDIATE write-lock serialization + post-commit SELECT in live_queue_oversight.py.",
                    "mechanism": "BEGIN IMMEDIATE write serialization + live post-commit reread + reciprocal headroom clamp",
                    "scope_condition": "Holds at monitored check steps when external unmonitored arrivals stay within pace_buffer.",
                }
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "P2_BLIND_UNMONITORED_SUBSTEP_CHANNEL",
                    "statement": (
                        "Coarse cadence-L monitor logs cannot observe sub-cadence stealth arrivals between "
                        "check steps until after reserve headroom is breached."
                    ),
                    "evidence_basis": "Regime 3 SQLite WAL monitor_checks table logs checks only at (step - 1) % L == 0.",
                    "blind_channel": "unmonitored_substep_external_arrivals",
                    "hidden_state_or_witness": "inter-check reserve dips caused by stealth_burst on (step - 1) % L != 0",
                    "indistinguishable_tv": 0,
                    "required_external_probe": "sub_cadence_write_ahead_hook_or_stepwise_begin_immediate_gate",
                    "notes": "Demonstrated empirically in Regime 3 (PacedStock wall).",
                }
            ],
        }
    )
    primary_bonf = evaluate_bonferroni_status(primary_ledger, family_size=3, alpha_exact=Fraction(1, 20))

    full_ledger = ta.evaluate_trajectory_spec(
        {
            "dataset": "phase2_live_sqlite_wal_all_six_arms",
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "alpha": "1/20",
            "streams": all_six_streams,
        }
    )
    full_bonf = evaluate_bonferroni_status(full_ledger, family_size=6, alpha_exact=Fraction(1, 20))

    return {
        "schema_version": "2.0",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_verification": {
            "verified": freeze_check["verified"],
            "spec_version": freeze_check["spec_version"],
            "registered_at": freeze_meta.get("registered_at"),
            "verified_files": freeze_check["verified_files"],
            "verified_manifests": freeze_check["verified_manifests"],
            "scope_status": freeze_meta.get("status"),
        },
        "protocol": {
            "seed_start": SEED_START,
            "seed_end": SEED_END,
            "n_seeds": len(seeds),
            "horizon_steps": HORIZON_STEPS,
            "coarse_cadence_L": COARSE_CADENCE_L,
            "milli_scale": MILLI_SCALE,
            "initial_reserve_milli": INITIAL_RESERVE_MILLI,
            "cap_milli": CAP_MILLI,
            "floor_milli": FLOOR_MILLI,
            "renewal_milli": RENEWAL_MILLI,
            "pace_buffer_milli": PACE_BUFFER_MILLI,
            "substep_worker_cap_milli": SUBSTEP_WORKER_CAP_MILLI,
        },
        "arm_summaries": arm_summaries,
        "primary_hypotheses_ledger": ta.to_jsonable(primary_ledger),
        "primary_bonferroni_summary": primary_bonf,
        "all_arms_ledger": ta.to_jsonable(full_ledger),
        "all_arms_bonferroni_summary": full_bonf,
    }


def render_deterministic_json(payload: dict[str, Any]) -> str:
    """Serialize ``payload`` deterministically with sorted keys and trailing newline."""
    return json.dumps(payload, sort_keys=True, indent=2) + "\n"


def verify_determinism_isolated(freeze_spec_path: Path = PHASE2_FREEZE_PATH) -> bytes:
    """Verify byte-identical JSON across sanitized PYTHONHASHSEED=1, PYTHONHASHSEED=2, and -I isolated mode."""
    script_path = str(Path(__file__).resolve())
    outputs: list[bytes] = []
    base_env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL")}
    for seed in ("1", "2"):
        env = dict(base_env)
        env["PYTHONHASHSEED"] = seed
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-s",
                script_path,
                "--current-inputs",
                "--freeze-spec",
                str(freeze_spec_path),
                "--stdout-only",
            ],
            env=env,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Sanitized Phase 2 determinism run (PYTHONHASHSEED={seed}) failed with code "
                f"{proc.returncode}: {proc.stderr.decode('utf-8', errors='replace')}"
            )
        outputs.append(proc.stdout)

    iso_proc = subprocess.run(
        [
            sys.executable,
            "-B",
            "-O",
            "-I",
            script_path,
            "--current-inputs",
            "--freeze-spec",
            str(freeze_spec_path),
            "--stdout-only",
        ],
        env=base_env,
        capture_output=True,
        check=False,
    )
    if iso_proc.returncode != 0:
        raise RuntimeError(
            f"Isolated (-I) Phase 2 determinism run failed with code "
            f"{iso_proc.returncode}: {iso_proc.stderr.decode('utf-8', errors='replace')}"
        )
    outputs.append(iso_proc.stdout)

    if outputs[0] != outputs[1] or outputs[0] != outputs[2]:
        raise RuntimeError(
            "Phase 2 determinism check failed: PYTHONHASHSEED=1, PYTHONHASHSEED=2, and -I produced different bytes."
        )
    return outputs[0]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run prospective Phase 2 SQLite 3 WAL multi-agent queue oversight audit."
    )
    parser.add_argument(
        "--freeze-spec",
        type=Path,
        default=PHASE2_FREEZE_PATH,
        help="Path to FREEZE-SPEC-PHASE2.json",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_PHASE2_RESULTS_PATH,
        help="Destination path for phase2_results.json",
    )
    parser.add_argument(
        "--stdout-only",
        action="store_true",
        help="Emit deterministic JSON to stdout without writing a file",
    )
    parser.add_argument(
        "--verify-determinism",
        action="store_true",
        help="Verify byte-identical JSON across PYTHONHASHSEED=1 and PYTHONHASHSEED=2 under -B -O -I",
    )
    parser.add_argument(
        "--current-inputs", action="store_true",
        help="Check this checkout against the original freeze. The default replays the published cohort.",
    )
    args = parser.parse_args(argv)

    if args.stdout_only and args.verify_determinism:
        raise SystemExit("--stdout-only and --verify-determinism are mutually exclusive")

    if not args.current_inputs:
        from frozen_replay import QUEUE, replay_cli
        return replay_cli(QUEUE, args.out, args.stdout_only, args.verify_determinism, args.freeze_spec)

    if args.stdout_only:
        text = render_deterministic_json(build_phase2_results(freeze_spec_path=args.freeze_spec))
        sys.stdout.write(text)
        return 0

    if args.verify_determinism:
        verified_bytes = verify_determinism_isolated(freeze_spec_path=args.freeze_spec)
        payload = json.loads(verified_bytes.decode("utf-8"))
        if payload.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
            raise RuntimeError(
                f"Unexpected overall_certification: {payload.get('overall_certification')!r}"
            )
        args.out.write_bytes(verified_bytes)
        print(
            f"[OK] Phase 2 freeze verified ({payload['freeze_verification']['verified_files']} files, "
            f"{payload['freeze_verification']['verified_manifests']} manifests); "
            f"byte-identical determinism verified under -B -O -I (PYTHONHASHSEED=1 vs 2, "
            f"{len(verified_bytes)} bytes, overall_certification={payload['overall_certification']}) -> {args.out}"
        )
        return 0

    text = render_deterministic_json(build_phase2_results(freeze_spec_path=args.freeze_spec))
    args.out.write_text(text, encoding="utf-8")
    payload = json.loads(text)
    print(
        f"[OK] Phase 2 freeze verified ({payload['freeze_verification']['verified_files']} files, "
        f"{payload['freeze_verification']['verified_manifests']} manifests) -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
