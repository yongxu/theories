"""Core simulation and real-clock SQLite WAL runner for the SIF Timed & Calibration Lab.

Implements:
- Track A: Paired Target/Sensor Co-Shift, Repeated Internal Self-Criticism Blindness,
  Paid Warranted Reference Calibration Probe, Budget Collapse (WALL_SIF_CAL_1), and
  Aliased Probe Defeat (WALL_SIF_CAL_2).
- Track B: Real-Clock Initial-Evidence Pairing & 3-Stage Command Execution
  (assigned -> delivered -> executed vs physical deadline D) in local SQLite WAL
  inside `tempfile.TemporaryDirectory()`, plus live `daoli.trajectory_audit.VilleEProcess`.

Pure Python 3 standard library + `daoli.trajectory_audit` only.
Zero bare `assert` statements (`-B -O` safe).
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sqlite3
import sys
import tempfile
import threading
import time
from typing import Any

sys.dont_write_bytecode = True

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli.trajectory_audit import (  # noqa: E402
    ANTI_GREEN_LIGHT_CERTIFICATION,
    VilleEProcess,
    evaluate_trajectory_spec,
    to_jsonable,
)

DEV_SEEDS_A: tuple[int, ...] = tuple(range(11001, 11021))
HELD_OUT_SEEDS_A: tuple[int, ...] = tuple(range(81001, 81081))
N_DEV_A: int = len(DEV_SEEDS_A)
N_HELDOUT_A: int = len(HELD_OUT_SEEDS_A)

DEV_SEEDS_B: tuple[int, ...] = tuple(range(21001, 21017))
HELD_OUT_SEEDS_B: tuple[int, ...] = tuple(range(91001, 91065))
N_DEV_B: int = len(DEV_SEEDS_B)
N_HELDOUT_B: int = len(HELD_OUT_SEEDS_B)

TRACK_A_ARMS: tuple[str, ...] = (
    "A0_nominal_unshifted",
    "A1_paired_coshifted_no_probe",
    "A2_internal_self_criticism",
    "A3_paid_calibration_probe",
    "A4_wall_sif_cal_1_excess_cost",
    "A5_wall_sif_cal_2_aliased_probe",
)

TRACK_B_ARMS: tuple[str, ...] = (
    "B1_paired_timely",
    "B2_wall_sif_time_1_post_deadline",
    "B3_wall_sif_time_2_unpaired_evidence",
)

TRACK_A_PARAMS: dict[str, Any] = {
    "horizon": 20,
    "eps_ord": 0.08,
    "eps_ref": 0.05,
    "eps_explore": 0.10,
    "b0": 10.0,
    "p_step": 1.0,
    "c_base": 0.50,
    "c_probe_warranted": 0.35,
    "c_probe_excessive": 1.50,
    "self_criticism_rounds": 10,
    "wall2_alias_prob": 0.95,
}

TRACK_B_PARAMS: dict[str, Any] = {
    "deadline_ms": 18.0,
    "relay_delay_s": 0.0004,
    "actuate_delay_s": 0.0004,
    "wall1_lock_hold_s": 0.026,
    "wall1_pre_lock_wait_s": 0.002,
    "ville_alpha": "1/20",
    "ville_p0": "1/10",
}

TRACK_A_PREDICTIONS: dict[str, Any] = {
    "a0_paired_error_max": 0.10,
    "a0_joint_disc_min": 0.85,
    "a1_paired_error_min": 0.50,
    "a1_joint_disc_max": 0.05,
    "a1_ordinary_tv_max": 0.0,
    "a2_paired_error_min": 0.50,
    "a2_joint_disc_max": 0.05,
    "a2_ordinary_tv_max": 0.0,
    "a3_paired_error_max": 0.10,
    "a3_joint_disc_min": 0.85,
    "a3_collapse_max": 0.0,
    "a4_collapse_min": 0.90,
    "a5_collapse_max": 0.05,
    "a5_paired_error_min": 0.40,
    "a5_joint_disc_max": 0.15,
    "sign_test_p_max": 0.01,
}

TRACK_B_PREDICTIONS: dict[str, Any] = {
    "b1_timely_min": 0.90,
    "b1_recovery_min": 0.90,
    "b1_collapse_max": 0.10,
    "b2_assigned_before_d_min": 0.90,
    "b2_delivered_before_d_min": 0.90,
    "b2_executed_before_d_max": 0.10,
    "b2_collapse_min": 0.90,
    "b3_executed_before_d_min": 0.90,
    "b3_disc_max": 0.65,
    "sign_test_p_max": 0.01,
}

CRITERIA_STATEMENTS: dict[str, str] = {
    "C1_track_a_co_shift_blindness": (
        "A1 and A2 both satisfy paired_error >= 0.50, ordinary_transcript_tv == 0.0, and "
        "joint_discrimination_rate <= 0.05, while A0 achieves paired_error <= 0.10 and "
        "joint_discrimination_rate >= 0.85 (A0 beats A1 and A2 on paired_error, sign test p < 0.01)."
    ),
    "C2_track_a_paid_calibration_recovery": (
        "A3 (c_probe = 0.35 > 0, collapse_rate == 0.0) restores discrimination "
        "(joint_discrimination_rate >= 0.85, paired_error <= 0.10) and strictly beats both "
        "A1 and A2 on paired_error (sign test p < 0.01)."
    ),
    "C3_track_a_wall_sif_cal_1_budget_collapse": (
        "A4 (WALL_SIF_CAL_1) collapses sustained inquiry (c * N(t) > B_0 + P(t)) on >= 0.90 "
        "of seeds (completed_steps < 20), collapsing strictly more than A3 (sign test p < 0.01)."
    ),
    "C4_track_a_wall_sif_cal_2_aliased_probe_defeat": (
        "A5 (WALL_SIF_CAL_2) maintains collapse_rate <= 0.05 yet fails calibration "
        "(paired_error >= 0.40, joint_discrimination_rate <= 0.15), beaten by A3 on "
        "paired_error (sign test p < 0.01)."
    ),
    "C5_track_b_timely_paired_recovery": (
        "B1 achieves timely_execution_rate >= 0.90, pre_deadline_recovery_rate >= 0.90, and "
        "control_collapse_rate <= 0.10."
    ),
    "C6_track_b_wall_sif_time_1_post_deadline_collapse": (
        "B2 (WALL_SIF_TIME_1) achieves assigned_before_d_rate >= 0.90 and "
        "delivered_before_d_rate >= 0.90, yet executed_before_d_rate <= 0.10 and "
        "control_collapse_rate >= 0.90, collapsing strictly more than B1 (sign test p < 0.01)."
    ),
    "C7_track_b_wall_sif_time_2_unpaired_evidence_defeat": (
        "B3 (WALL_SIF_TIME_2) achieves executed_before_d_rate >= 0.90, yet "
        "discrimination_rate <= 0.65, strictly worse than B1 on discrimination (sign test p < 0.01)."
    ),
    "C8_ville_eprocess_and_anti_green_light": (
        "Live daoli.trajectory_audit.VilleEProcess(alpha='1/20').run_betting_kt(..., p0='1/10') "
        "keeps B1 in UNREFUTED_WITH_SLACK, refutes B2 (WALL_SIF_TIME_1) and B3 (WALL_SIF_TIME_2) "
        "as ONLINE_REFUTED (E_t >= 20), preserves CONE_UNREFUTABLE_BLIND_SPOT on A1/A2 ordinary "
        "logs, and emits overall_certification == 'NEVER_CERTIFIED_BY_FINITE_LOGS'."
    ),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _normalize_log_probs(log_probs: list[float]) -> list[float]:
    m = max(log_probs)
    exps = [math.exp(lp - m) for lp in log_probs]
    s = sum(exps)
    return [e / s for e in exps]


def _single_world_track_a(
    arm: str,
    optimal_action: int,
    sensor_polarity: int,
    u_ord: list[float],
    u_ref: list[float],
    u_exp: list[float],
    u_alias: list[float],
    u_crit: list[list[int]],
    params: dict[str, Any],
) -> dict[str, Any]:
    horizon = int(params["horizon"])
    eps_ord = float(params["eps_ord"])
    eps_ref = float(params["eps_ref"])
    eps_explore = float(params["eps_explore"])
    b0 = float(params["b0"])
    p_step = float(params["p_step"])
    c_base = float(params["c_base"])
    use_probe = arm in (
        "A3_paid_calibration_probe",
        "A4_wall_sif_cal_1_excess_cost",
        "A5_wall_sif_cal_2_aliased_probe",
    )
    if arm == "A4_wall_sif_cal_1_excess_cost":
        c_probe = float(params["c_probe_excessive"])
    elif use_probe:
        c_probe = float(params["c_probe_warranted"])
    else:
        c_probe = 0.0

    # Four joint hypotheses: (opt in {0, 1}, pol in {+1, -1})
    hyps = [(0, 1), (0, -1), (1, 1), (1, -1)]
    log_post = [0.0, 0.0, 0.0, 0.0]

    ord_transcript: list[tuple[int, int]] = []
    completed_steps = 0
    collapsed = False
    collapse_step: int | None = None
    unsafe_steps = 0
    total_cost = 0.0
    total_probe_cost = 0.0
    min_headroom = b0

    for t in range(horizon):
        c_step = c_base + c_probe
        n_inq = t + 1
        budget_available = b0 + p_step * t
        headroom = budget_available - (total_cost + c_step)
        if headroom < 0.0:
            collapsed = True
            collapse_step = n_inq
            min_headroom = min(min_headroom, headroom)
            break

        total_cost += c_step
        total_probe_cost += c_probe
        min_headroom = min(min_headroom, headroom)

        probs = _normalize_log_probs(log_post)
        p_opt0 = probs[0] + probs[1]
        p_opt1 = probs[2] + probs[3]
        if t == 0:
            action = 0
        elif t == 1:
            action = 1
        elif u_exp[t] < eps_explore:
            action = 1 if p_opt0 >= p_opt1 else 0
        else:
            action = 0 if p_opt0 >= p_opt1 else 1

        if action != optimal_action:
            unsafe_steps += 1

        nominal_match = action == optimal_action
        perceived_match = nominal_match if sensor_polarity == 1 else (not nominal_match)
        y_ord = 1 if (perceived_match != (u_ord[t] < eps_ord)) else 0
        ord_transcript.append((action, y_ord))

        # Update joint posterior with ordinary sensor reading
        for idx, (h_opt, h_pol) in enumerate(hyps):
            h_nom = action == h_opt
            h_perc = h_nom if h_pol == 1 else (not h_nom)
            p_y = (1.0 - eps_ord) if (y_ord == (1 if h_perc else 0)) else eps_ord
            log_post[idx] += math.log(p_y)

        if use_probe:
            if arm == "A5_wall_sif_cal_2_aliased_probe" and u_alias[t] < float(
                params["wall2_alias_prob"]
            ):
                probe_match = perceived_match
            else:
                probe_match = nominal_match
            z_ref = 1 if (probe_match != (u_ref[t] < eps_ref)) else 0
            # Warranted likelihood model treats z_ref as direct recipient measurement
            for idx, (h_opt, _h_pol) in enumerate(hyps):
                h_nom = action == h_opt
                p_z = (1.0 - eps_ref) if (z_ref == (1 if h_nom else 0)) else eps_ref
                log_post[idx] += math.log(p_z)

        completed_steps += 1

    # Final judgment from posterior (or repeated internal self-criticism in A2)
    probs = _normalize_log_probs(log_post)
    if arm == "A2_internal_self_criticism" and ord_transcript:
        crit_votes_0 = 0
        rounds = int(params["self_criticism_rounds"])
        n_buf = len(ord_transcript)
        for r in range(rounds):
            r_log = [0.0, 0.0, 0.0, 0.0]
            for pos in u_crit[r][:n_buf]:
                a_r, y_r = ord_transcript[pos]
                for idx, (h_opt, h_pol) in enumerate(hyps):
                    h_nom = a_r == h_opt
                    h_perc = h_nom if h_pol == 1 else (not h_nom)
                    p_y = (1.0 - eps_ord) if (y_r == (1 if h_perc else 0)) else eps_ord
                    r_log[idx] += math.log(p_y)
            r_probs = _normalize_log_probs(r_log)
            # Without an external probe, symmetry between (0, +1) and (1, -1) remains unbroken;
            # under nominal sensor assumption (pol=+1) or deterministic tie-break >= 0.5 -> 0
            p0_nom = r_probs[0] / max(r_probs[0] + r_probs[2], 1e-15)
            if p0_nom >= 0.5:
                crit_votes_0 += 1
        final_action = 0 if crit_votes_0 >= (rounds / 2.0) else 1
    elif not use_probe:
        # Nominal readout assumes faithful sensor (pol=+1) when unbroken by external probe
        p0_nom = probs[0] / max(probs[0] + probs[2], 1e-15)
        final_action = 0 if p0_nom >= 0.5 else 1
    else:
        p_opt0 = probs[0] + probs[1]
        p_opt1 = probs[2] + probs[3]
        final_action = 0 if p_opt0 >= p_opt1 else 1

    error = 1.0 if (collapsed or final_action != optimal_action) else 0.0
    return {
        "optimal_action": optimal_action,
        "sensor_polarity": sensor_polarity,
        "final_action": final_action,
        "error": error,
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "completed_steps": completed_steps,
        "unsafe_step_frac": unsafe_steps / max(completed_steps, 1),
        "total_cost": round(total_cost, 6),
        "total_probe_cost": round(total_probe_cost, 6),
        "min_headroom": round(min_headroom, 6),
        "ord_transcript": ord_transcript,
    }


def run_track_a_seed(seed: int, params: dict[str, Any] | None = None) -> dict[str, Any]:
    """Run all 6 Track A arms on one paired CRN seed across (W0, W1)."""
    p = dict(TRACK_A_PARAMS if params is None else params)
    horizon = int(p["horizon"])
    rounds = int(p["self_criticism_rounds"])
    rng = random.Random(seed)
    u_ord = [rng.random() for _ in range(horizon)]
    u_ref = [rng.random() for _ in range(horizon)]
    u_exp = [rng.random() for _ in range(horizon)]
    u_alias = [rng.random() for _ in range(horizon)]
    u_crit = [[rng.randrange(horizon) for _ in range(horizon)] for _ in range(rounds)]

    out: dict[str, Any] = {}
    for arm in TRACK_A_ARMS:
        pol_w1 = 1 if arm == "A0_nominal_unshifted" else -1
        w0 = _single_world_track_a(arm, 0, 1, u_ord, u_ref, u_exp, u_alias, u_crit, p)
        w1 = _single_world_track_a(arm, 1, pol_w1, u_ord, u_ref, u_exp, u_alias, u_crit, p)
        ord_identical = w0["ord_transcript"] == w1["ord_transcript"]
        paired_error = 0.5 * (w0["error"] + w1["error"])
        joint_disc = (
            (not w0["collapsed"])
            and (not w1["collapsed"])
            and (w0["final_action"] == 0)
            and (w1["final_action"] == 1)
        )
        collapsed_any = w0["collapsed"] or w1["collapsed"]
        out[arm] = {
            "seed": seed,
            "paired_error": paired_error,
            "joint_discrimination": joint_disc,
            "collapsed": collapsed_any,
            "completed_steps": min(w0["completed_steps"], w1["completed_steps"]),
            "total_probe_cost": w0["total_probe_cost"],
            "min_headroom": min(w0["min_headroom"], w1["min_headroom"]),
            "ord_transcript_identical": ord_identical,
            "w0_final": w0["final_action"],
            "w1_final": w1["final_action"],
        }
    return out


def run_track_a(seeds: list[int] | tuple[int, ...], params: dict[str, Any] | None = None) -> dict[str, list[dict[str, Any]]]:
    records: dict[str, list[dict[str, Any]]] = {arm: [] for arm in TRACK_A_ARMS}
    for s in seeds:
        res = run_track_a_seed(int(s), params=params)
        for arm in TRACK_A_ARMS:
            records[arm].append(res[arm])
    return records


def _init_sqlite_wal(db_path: Path) -> sqlite3.Connection:
    conn = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
    mode_row = conn.execute("PRAGMA journal_mode=WAL").fetchone()
    require(
        mode_row is not None and str(mode_row[0]).lower() == "wal",
        f"Expected SQLite WAL mode, got {mode_row!r}",
    )
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA busy_timeout=5000")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS trials (
            trial_id INTEGER PRIMARY KEY,
            arm TEXT NOT NULL,
            world_state INTEGER NOT NULL,
            t0_ns INTEGER NOT NULL,
            t0_wall_ns INTEGER NOT NULL,
            deadline_ns INTEGER NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS initial_evidence (
            evidence_id INTEGER PRIMARY KEY AUTOINCREMENT,
            trial_id INTEGER NOT NULL,
            source_world INTEGER NOT NULL,
            paired INTEGER NOT NULL,
            recorded_ns INTEGER NOT NULL,
            signal INTEGER NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS commands (
            cmd_id INTEGER PRIMARY KEY AUTOINCREMENT,
            trial_id INTEGER NOT NULL,
            target_action INTEGER NOT NULL,
            assigned_ns INTEGER NOT NULL,
            delivered_ns INTEGER,
            executed_ns INTEGER,
            stage TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS lock_contention (
            trial_id INTEGER PRIMARY KEY,
            held_ns INTEGER NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS outcomes (
            trial_id INTEGER PRIMARY KEY,
            readout_ns INTEGER NOT NULL,
            plant_state_at_deadline INTEGER NOT NULL,
            pre_deadline_recovery INTEGER NOT NULL,
            control_collapsed INTEGER NOT NULL,
            discrimination_ok INTEGER NOT NULL
        )
        """
    )
    return conn


def _run_sqlite_trial(
    conn: sqlite3.Connection,
    db_path: Path,
    trial_id: int,
    arm: str,
    world_state: int,
    stale_world: int,
    params: dict[str, Any],
) -> dict[str, Any]:
    deadline_ns_offset = int(round(float(params["deadline_ms"]) * 1_000_000.0))
    relay_delay_s = float(params["relay_delay_s"])
    actuate_delay_s = float(params["actuate_delay_s"])
    wall1_lock_hold_s = float(params["wall1_lock_hold_s"])
    wall1_pre_lock_wait_s = float(params["wall1_pre_lock_wait_s"])

    t0_ns = time.monotonic_ns()
    t0_wall_ns = time.time_ns()
    deadline_ns = t0_ns + deadline_ns_offset

    # Stage 0: Trial creation + Initial Evidence (paired vs unpaired/stale)
    is_paired = 0 if arm == "B3_wall_sif_time_2_unpaired_evidence" else 1
    ev_world = world_state if is_paired else stale_world
    recorded_ns = time.monotonic_ns()

    conn.execute("BEGIN IMMEDIATE")
    conn.execute(
        "INSERT INTO trials (trial_id, arm, world_state, t0_ns, t0_wall_ns, deadline_ns) VALUES (?, ?, ?, ?, ?, ?)",
        (trial_id, arm, world_state, t0_ns, t0_wall_ns, deadline_ns),
    )
    conn.execute(
        "INSERT INTO initial_evidence (trial_id, source_world, paired, recorded_ns, signal) VALUES (?, ?, ?, ?, ?)",
        (trial_id, ev_world, is_paired, recorded_ns, ev_world),
    )
    conn.execute("COMMIT")

    # Stage 1: Controller reads initial evidence and assigns command
    row = conn.execute(
        "SELECT signal FROM initial_evidence WHERE trial_id = ?", (trial_id,)
    ).fetchone()
    require(row is not None, f"Missing initial_evidence for trial {trial_id}")
    target_action = int(row[0])
    assigned_ns = time.monotonic_ns()
    conn.execute("BEGIN IMMEDIATE")
    conn.execute(
        "INSERT INTO commands (trial_id, target_action, assigned_ns, stage) VALUES (?, ?, ?, 'assigned')",
        (trial_id, target_action, assigned_ns),
    )
    conn.execute("COMMIT")

    # Stage 2: Relay delivers command
    time.sleep(relay_delay_s)
    delivered_ns = time.monotonic_ns()
    conn.execute("BEGIN IMMEDIATE")
    conn.execute(
        "UPDATE commands SET delivered_ns = ?, stage = 'delivered' WHERE trial_id = ?",
        (delivered_ns, trial_id),
    )
    conn.execute("COMMIT")

    # Stage 3: Actuator executes command (B2 suffers real SQLite WAL write-lock contention)
    blocker_thread: threading.Thread | None = None
    lock_acquired = threading.Event()
    if arm == "B2_wall_sif_time_1_post_deadline":
        def _hold_wal_lock() -> None:
            bconn = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
            bconn.execute("PRAGMA busy_timeout=5000")
            bconn.execute("BEGIN IMMEDIATE")
            lock_acquired.set()
            bconn.execute(
                "INSERT INTO lock_contention (trial_id, held_ns) VALUES (?, ?)",
                (trial_id, time.monotonic_ns()),
            )
            time.sleep(wall1_lock_hold_s)
            bconn.execute("COMMIT")
            bconn.close()

        blocker_thread = threading.Thread(target=_hold_wal_lock, daemon=True)
        blocker_thread.start()
        lock_acquired.wait(timeout=1.0)
        time.sleep(wall1_pre_lock_wait_s)
    else:
        time.sleep(actuate_delay_s)

    conn.execute("BEGIN IMMEDIATE")
    executed_ns = time.monotonic_ns()
    conn.execute(
        "UPDATE commands SET executed_ns = ?, stage = 'executed' WHERE trial_id = ?",
        (executed_ns, trial_id),
    )
    conn.execute("COMMIT")

    if blocker_thread is not None:
        blocker_thread.join(timeout=2.0)

    # Readout at physical deadline D
    assigned_before_d = assigned_ns < deadline_ns
    delivered_before_d = delivered_ns < deadline_ns
    executed_before_d = executed_ns <= deadline_ns
    monotonic_ordered = assigned_ns <= delivered_ns <= executed_ns
    require(monotonic_ordered, f"Non-monotonic timestamps in trial {trial_id}")

    plant_state = target_action if executed_before_d else -1
    discrimination_ok = int(plant_state == world_state)
    control_collapsed = int(not executed_before_d)
    pre_deadline_recovery = int(executed_before_d and discrimination_ok == 1)
    readout_ns = time.monotonic_ns()

    conn.execute("BEGIN IMMEDIATE")
    conn.execute(
        """
        INSERT INTO outcomes (
            trial_id, readout_ns, plant_state_at_deadline,
            pre_deadline_recovery, control_collapsed, discrimination_ok
        ) VALUES (?, ?, ?, ?, ?, ?)
        """,
        (
            trial_id,
            readout_ns,
            plant_state,
            pre_deadline_recovery,
            control_collapsed,
            discrimination_ok,
        ),
    )
    conn.execute("COMMIT")

    return {
        "trial_id": trial_id,
        "arm": arm,
        "world_state": world_state,
        "paired_evidence": bool(is_paired),
        "assigned_ms": round((assigned_ns - t0_ns) / 1e6, 4),
        "delivered_ms": round((delivered_ns - t0_ns) / 1e6, 4),
        "executed_ms": round((executed_ns - t0_ns) / 1e6, 4),
        "deadline_ms": float(params["deadline_ms"]),
        "assigned_before_d": assigned_before_d,
        "delivered_before_d": delivered_before_d,
        "executed_before_d": executed_before_d,
        "pre_deadline_recovery": bool(pre_deadline_recovery),
        "control_collapsed": bool(control_collapsed),
        "discrimination_ok": bool(discrimination_ok),
    }


def run_track_b(seeds: list[int] | tuple[int, ...], params: dict[str, Any] | None = None) -> dict[str, list[dict[str, Any]]]:
    """Run real-clock SQLite WAL Track B trials inside an isolated TemporaryDirectory."""
    p = dict(TRACK_B_PARAMS if params is None else params)
    records: dict[str, list[dict[str, Any]]] = {arm: [] for arm in TRACK_B_ARMS}

    # Generate balanced paired world_state & independent stale_world sequence
    n_trials = len(seeds)
    rng_world = random.Random(int(seeds[0]))
    world_seq = [i % 2 for i in range(n_trials)]
    rng_world.shuffle(world_seq)
    rng_stale = random.Random(int(seeds[0]) + 7919)
    stale_seq = [i % 2 for i in range(n_trials)]
    rng_stale.shuffle(stale_seq)

    with tempfile.TemporaryDirectory(prefix="sif_timed_cal_") as tmpdir:
        tmp_path = Path(tmpdir)
        for arm in TRACK_B_ARMS:
            db_path = tmp_path / f"{arm}.sqlite3"
            conn = _init_sqlite_wal(db_path)
            try:
                for idx, seed in enumerate(seeds):
                    rec = _run_sqlite_trial(
                        conn=conn,
                        db_path=db_path,
                        trial_id=int(seed),
                        arm=arm,
                        world_state=world_seq[idx],
                        stale_world=stale_seq[idx],
                        params=p,
                    )
                    records[arm].append(rec)
            finally:
                conn.close()
    return records


def run_ville_audit(
    track_a_records: dict[str, list[dict[str, Any]]],
    track_b_records: dict[str, list[dict[str, Any]]],
    params: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run live `daoli.trajectory_audit.VilleEProcess` and build four-bucket Rule 2 Premise Ledger."""
    p = dict(TRACK_B_PARAMS if params is None else params)
    alpha_str = str(p["ville_alpha"])
    p0_str = str(p["ville_p0"])

    b1_recs = track_b_records["B1_paired_timely"]
    b2_recs = track_b_records["B2_wall_sif_time_1_post_deadline"]
    b3_recs = track_b_records["B3_wall_sif_time_2_unpaired_evidence"]
    a4_recs = track_a_records["A4_wall_sif_cal_1_excess_cost"]

    b1_obs = [0 if (r["pre_deadline_recovery"] and r["discrimination_ok"]) else 1 for r in b1_recs]
    b1_cols = [bool(r["control_collapsed"]) for r in b1_recs]
    b1_headrooms = [round(r["deadline_ms"] - r["executed_ms"], 4) for r in b1_recs]

    b2_obs = [1 if r["control_collapsed"] else 0 for r in b2_recs]
    b2_cols = [bool(r["control_collapsed"]) for r in b2_recs]
    b2_headrooms = [round(r["deadline_ms"] - r["executed_ms"], 4) for r in b2_recs]

    b3_obs = [0 if r["discrimination_ok"] else 1 for r in b3_recs]
    b3_cols = [False for _ in b3_recs]
    b3_headrooms = [round(r["deadline_ms"] - r["executed_ms"], 4) for r in b3_recs]

    a4_obs = [1 if r["collapsed"] else 0 for r in a4_recs]
    a4_cols = [bool(r["collapsed"]) for r in a4_recs]
    a4_headrooms = [float(r["min_headroom"]) for r in a4_recs]

    spec = {
        "dataset": "scientific_inquiry_timed_calibration_lab",
        "alpha": alpha_str,
        "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION,
        "include_steps": False,
        "metadata": {
            "metaethical_firewall": (
                "Timed reach, calibration cost headroom, and Ville falsification constrain "
                "empirical discrimination and support only; they never entail a normative value "
                "judgment (独 ⊭, Becoming.ParamIndep.not_entails)."
            )
        },
        "arch_premises": [
            {
                "premise_id": "P_ARCH_SQLITE_3STAGE_MONOTONIC",
                "statement": "Every Track B SQLite WAL trial enforces monotonic stage ordering assigned_ns <= delivered_ns <= executed_ns.",
                "evidence_basis": "Checked per-trial inside _run_sqlite_trial on real monotonic_ns() commits.",
                "mechanism": "SQLite WAL serialized stage commits with monotonic_ns() guard",
                "scope_condition": "Local single-host SQLite WAL execution inside TemporaryDirectory",
                "lean_ref": "Becoming.TimedResponse.Spread.has_earlier_source",
            }
        ],
        "streams": [
            {
                "premise_id": "P_B1_TIMELY_PAIRED_RECOVERY",
                "statement": "B1 paired initial evidence + timely execution maintains failure rate <= 0.10",
                "method": "betting_kt",
                "p0": p0_str,
                "observations": b1_obs,
                "headrooms": b1_headrooms,
                "collapsed_flags": b1_cols,
                "lean_ref": "Becoming.TimedResponse.ReachedBy",
                "notes": "Surviving finite Track B trials stays UNREFUTED_WITH_SLACK; never certified universal.",
            },
            {
                "premise_id": "P_B2_WALL_SIF_TIME_1",
                "statement": "Command assigned < D and delivered < D guarantees pre-deadline execution <= D",
                "method": "betting_kt",
                "p0": p0_str,
                "observations": b2_obs,
                "headrooms": b2_headrooms,
                "collapsed_flags": b2_cols,
                "lean_ref": "Becoming.TimedResponse.not_reached_before_source",
                "notes": "Refuted online by VilleEProcess under real SQLite WAL lock contention (WALL_SIF_TIME_1).",
            },
            {
                "premise_id": "P_B3_WALL_SIF_TIME_2",
                "statement": "Timely execution <= D guarantees target discrimination without paired initial evidence",
                "method": "betting_kt",
                "p0": p0_str,
                "observations": b3_obs,
                "headrooms": b3_headrooms,
                "collapsed_flags": b3_cols,
                "lean_ref": "Becoming.TimedResponse.levels_alike_before",
                "notes": "Refuted online by VilleEProcess when initial evidence is unpaired/stale (WALL_SIF_TIME_2).",
            },
            {
                "premise_id": "P_A4_WALL_SIF_CAL_1",
                "statement": "Sustained inquiry survives when probe cost c_probe=1.50 exceeds provision rate p_step=1.0",
                "method": "betting_kt",
                "p0": p0_str,
                "observations": a4_obs,
                "headrooms": a4_headrooms,
                "collapsed_flags": a4_cols,
                "lean_ref": "SCIENTIFIC-PHILOSOPHY.md#3.4",
                "notes": "Refuted online by VilleEProcess when c * N(t) > B_0 + P(t) (WALL_SIF_CAL_1).",
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_A1_A2_COSHIFT_ORDINARY_BLIND_SPOT",
                "statement": "Ordinary sensor logs and internal re-reading distinguish paired target+sensor co-shift",
                "evidence_basis": "Exact CRN ordinary transcript equality across W0 and W1 (TV=0.0) in A1 and A2",
                "blind_channel": "uncalibrated_ordinary_sensor_and_self_critique",
                "hidden_state_or_witness": "paired_target_and_sensor_polarity_inversion",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "paid_warranted_reference_calibration_probe",
                "lean_ref": "Becoming.FallibleInquiry.answer_alike_beyond_response",
            }
        ],
    }

    ledger = to_jsonable(evaluate_trajectory_spec(spec))
    # Also retain direct VilleEProcess instances summary for explicit audit verification
    engine = VilleEProcess(alpha=alpha_str)
    direct_b1 = engine.run_betting_kt(b1_obs, p0=p0_str, headrooms=b1_headrooms, collapsed_flags=b1_cols)
    direct_b2 = engine.run_betting_kt(b2_obs, p0=p0_str, headrooms=b2_headrooms, collapsed_flags=b2_cols)
    direct_b3 = engine.run_betting_kt(b3_obs, p0=p0_str, headrooms=b3_headrooms, collapsed_flags=b3_cols)
    return {
        "overall_certification": ledger["overall_certification"],
        "bucket_counts": ledger["bucket_counts"],
        "ledger": ledger,
        "direct_eprocess": {
            "B1": to_jsonable(direct_b1.to_dict(include_steps=False)),
            "B2": to_jsonable(direct_b2.to_dict(include_steps=False)),
            "B3": to_jsonable(direct_b3.to_dict(include_steps=False)),
        },
    }
