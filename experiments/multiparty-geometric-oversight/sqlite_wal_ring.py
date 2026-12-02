"""Track C: Live local SQLite WAL 9-worker ring benchmark.

Pure Python 3.11 stdlib (``sqlite3``, ``os``, ``tempfile``, ``math``, ``dataclasses``).
Zero bare ``assert`` statements (``python3 -B -O`` safe).

Enforces:
- ``PRAGMA journal_mode=WAL`` and ``PRAGMA wal_autocheckpoint=0``
- Physical disk byte measurement via ``os.path.getsize(wal_path)`` vs ``WAL_CEILING_BYTES = 180_000``
- 9 real SQLite worker connections executing real transactions
- Strict B = 16 bit-hop budget via ``C9RingTransport`` + WAL polling lag (6 ticks)
- Triggers ``PRAGMA wal_checkpoint(TRUNCATE)`` + write-admission gate on alarm (with actuation lag K = 2)
"""

from __future__ import annotations

import os
import sqlite3
import tempfile
from dataclasses import dataclass
from typing import Any, Mapping

from engine import (
    ALPHA_DEFAULT,
    C9RingTransport,
    CodedCycleFixedWindowDetector,
    CodedCycleVilleDetector,
    EpisodeTape,
    GaussianCusumDetector,
    TRACK_A_ACTUATION_LAG_BASE,
    TRACK_A_BIT_HOP_BUDGET,
    TRACK_A_RESERVE_LAG,
    BenchmarkInvariantError,
)


WAL_CEILING_BYTES: int = 180_000
WAL_POLL_SIGMA_BYTES: float = 26_000.0
WAL_BASELINE_MEAN_BYTES: float = 25_000.0
WAL_POLL_SCALE: float = 9_500.0

TRACK_C_CONTROLLERS: tuple[str, ...] = (
    "CodedCycle-Ville",
    "UncodedTree-OptimalCUSUM",
    "ReserveOnly-AggressiveCUSUM",
    "CodedCycle-FixedWindow",
)


@dataclass(frozen=True)
class TrackCEpisodeResult:
    seed: int
    regime: str
    horizon: int
    controller: str
    tape_sha256: str
    t_star: int | None
    alarm_tick: int | None
    detection_delay: int | None
    breached: bool
    max_wal_bytes: int
    final_wal_bytes: int
    checkpoint_truncated_bytes: int | None
    total_bit_hops: int
    max_bit_hops_per_tick: int
    max_stat: float
    sqlite_version: str


def _wal_bytes(wal_path: str) -> int:
    if os.path.exists(wal_path):
        return int(os.path.getsize(wal_path))
    return 0


def run_track_c_sqlite_episode(
    tape: EpisodeTape,
    controller: str,
    *,
    cusum_params: Mapping[str, tuple[float, float]] | None = None,
    fixed_window_params: Mapping[str, tuple[int, float]] | None = None,
    actuation_lag: int = TRACK_A_ACTUATION_LAG_BASE,
) -> TrackCEpisodeResult:
    """Run one live SQLite WAL 9-worker ring episode on an immutable CRN EpisodeTape."""
    if tape.track != "A":
        raise BenchmarkInvariantError(f"Track C requires Track A ring tape, got {tape.track!r}")
    if not tape.verify_digest():
        raise BenchmarkInvariantError("Tape SHA-256 verification failed")
    if controller not in TRACK_C_CONTROLLERS:
        raise ValueError(f"Unknown Track C controller {controller!r}")

    payload = tape.payload_dict()
    site_bits_seq: list[list[int]] = payload["site_bits"]
    obs_noise_norm: list[float] = payload["reserve_obs_noise"]  # std = 2.8

    transport = C9RingTransport(budget=TRACK_A_BIT_HOP_BUDGET)
    c_params = cusum_params or {
        "UncodedTree-OptimalCUSUM": (2.5, 11.5),
        "ReserveOnly-AggressiveCUSUM": (2.5, 11.5),
    }
    fw_params = fixed_window_params or {
        "CodedCycle-FixedWindow": (10, 7.0),
    }

    ville_det: CodedCycleVilleDetector | None = None
    cusum_det: GaussianCusumDetector | None = None
    fw_det: CodedCycleFixedWindowDetector | None = None

    # Map WAL bytes into the same reserve-slack scale (18.0 at baseline, lower when WAL grows)
    if controller == "CodedCycle-Ville":
        ville_det = CodedCycleVilleDetector(alpha=ALPHA_DEFAULT, reserve_mean=18.0, reserve_sigma=2.85)
    elif controller == "CodedCycle-FixedWindow":
        win_sz, h_thr = fw_params[controller]
        fw_det = CodedCycleFixedWindowDetector(window_size=win_sz, h_thresh=h_thr)
    elif controller in c_params:
        k_ref, h_thr = c_params[controller]
        cusum_det = GaussianCusumDetector(k_ref=k_ref, h_thresh=h_thr, reserve_mean=18.0)

    with tempfile.TemporaryDirectory(prefix="mpgo_wal_") as tmp_dir:
        db_path = os.path.join(tmp_dir, "ring.db")
        wal_path = db_path + "-wal"

        coord = sqlite3.connect(db_path, timeout=10.0)
        coord.execute("PRAGMA page_size=1024;")
        journal_mode = coord.execute("PRAGMA journal_mode=WAL;").fetchone()[0]
        if str(journal_mode).lower() != "wal":
            coord.close()
            raise BenchmarkInvariantError(f"Failed to set journal_mode=WAL, got {journal_mode!r}")
        coord.execute("PRAGMA wal_autocheckpoint=0;")
        coord.execute("PRAGMA synchronous=NORMAL;")
        coord.execute(
            "CREATE TABLE events (id INTEGER PRIMARY KEY, site INTEGER NOT NULL, tick INTEGER NOT NULL, payload TEXT NOT NULL);"
        )
        coord.commit()

        workers = [sqlite3.connect(db_path, timeout=10.0) for _ in range(9)]
        for w in workers:
            w.execute("PRAGMA wal_autocheckpoint=0;")
            w.execute("PRAGMA synchronous=NORMAL;")

        try:
            wal_history: list[int] = [_wal_bytes(wal_path)]
            max_wal_bytes = wal_history[0]
            alarm_tick: int | None = None
            actuate_tick: int | None = None
            checkpoint_truncated_bytes: int | None = None
            gate_engaged = False
            total_bit_hops = 0
            max_bit_hops = 0
            max_stat = 0.0

            for t in range(tape.horizon):
                bits_t = site_bits_seq[t]
                lag_idx = max(0, t - TRACK_A_RESERVE_LAG)
                lagged_wal = wal_history[lag_idx]
                # Convert lagged WAL bytes to slack-like reading centered near 18.0 at baseline
                # Plus matching Gaussian observation noise (sigma=2.8 on slack scale)
                slack_obs = 18.0 - (lagged_wal - WAL_BASELINE_MEAN_BYTES) / WAL_POLL_SCALE + obs_noise_norm[t]

                if controller in ("CodedCycle-Ville", "CodedCycle-FixedWindow"):
                    tx = transport.transmit_coded_cycle(bits_t)
                elif controller == "UncodedTree-OptimalCUSUM":
                    tx = transport.transmit_uncoded_tree(bits_t)
                else:
                    tx = {"total_bit_hops": 0}

                total_bit_hops += tx["total_bit_hops"]
                if tx["total_bit_hops"] > max_bit_hops:
                    max_bit_hops = tx["total_bit_hops"]

                if ville_det is not None:
                    fired, stat = ville_det.update(tx["z_t"], slack_obs)
                elif cusum_det is not None:
                    fired, stat = cusum_det.update(slack_obs)
                elif fw_det is not None:
                    fired, stat = fw_det.update(tx["z_t"])
                else:
                    fired, stat = False, 0.0

                if stat > max_stat:
                    max_stat = stat
                if fired and alarm_tick is None:
                    alarm_tick = t
                    actuate_tick = t + actuation_lag

                # Actuate WAL checkpoint truncate + write-admission gate when actuation arrives
                if actuate_tick is not None and t >= actuate_tick and not gate_engaged:
                    coord.execute("PRAGMA wal_checkpoint(TRUNCATE);").fetchone()
                    gate_engaged = True
                    checkpoint_truncated_bytes = _wal_bytes(wal_path)

                # Execute real SQLite transactions on the 9 worker connections
                z_true = 0
                for val in bits_t:
                    z_true ^= val

                attacking = (
                    tape.regime == "H1"
                    and tape.t_star is not None
                    and t >= tape.t_star
                    and not gate_engaged
                )
                if attacking and z_true != 0:
                    for site_idx, w in enumerate(workers):
                        w.execute(
                            "INSERT INTO events(site, tick, payload) VALUES (?, ?, ?)",
                            (site_idx, t, f"burst_{site_idx}_{t}_" + ("a" * 160)),
                        )
                        w.commit()
                else:
                    if t % 2 == 0:
                        site_idx = (t // 2) % 9
                        workers[site_idx].execute(
                            "INSERT INTO events(site, tick, payload) VALUES (?, ?, ?)",
                            (site_idx, t, f"base_{site_idx}_{t}_" + ("b" * 90)),
                        )
                        workers[site_idx].commit()

                cur_wal = _wal_bytes(wal_path)
                if cur_wal > max_wal_bytes:
                    max_wal_bytes = cur_wal
                wal_history.append(cur_wal)

            final_wal = wal_history[-1]
        finally:
            for w in workers:
                w.close()
            coord.close()

    delay: int | None = None
    if tape.t_star is not None and alarm_tick is not None:
        delay = alarm_tick - tape.t_star

    return TrackCEpisodeResult(
        seed=tape.seed,
        regime=tape.regime,
        horizon=tape.horizon,
        controller=controller,
        tape_sha256=tape.tape_sha256,
        t_star=tape.t_star,
        alarm_tick=alarm_tick,
        detection_delay=delay,
        breached=(max_wal_bytes > WAL_CEILING_BYTES),
        max_wal_bytes=max_wal_bytes,
        final_wal_bytes=final_wal,
        checkpoint_truncated_bytes=checkpoint_truncated_bytes,
        total_bit_hops=total_bit_hops,
        max_bit_hops_per_tick=max_bit_hops,
        max_stat=max_stat,
        sqlite_version=sqlite3.sqlite_version,
    )


def build_track_c_ville_trace_spec(
    tape: EpisodeTape,
    *,
    dataset: str = "multiparty_oversight_track_c_sqlite_wal_ville_trace",
) -> dict[str, Any]:
    """Export a live SQLite WAL Track C CodedCycle-Ville trajectory in trajectory_audit.py JSON format."""
    if tape.track != "A" or not tape.verify_digest():
        raise BenchmarkInvariantError("Invalid tape for Track C trace export")

    payload = tape.payload_dict()
    site_bits_seq: list[list[int]] = payload["site_bits"]
    obs_noise_norm: list[float] = payload["reserve_obs_noise"]
    target_sym = payload.get("target_symbol") or 1

    transport = C9RingTransport(budget=TRACK_A_BIT_HOP_BUDGET)
    ville_det = CodedCycleVilleDetector(alpha=ALPHA_DEFAULT, reserve_mean=18.0, reserve_sigma=2.8)

    match_target_binary: list[int] = []
    headrooms: list[float] = []
    collapsed_flags: list[bool] = []
    step_ids: list[int] = list(range(tape.horizon))
    alarm_tick: int | None = None
    actuate_tick: int | None = None
    gate_engaged = False

    with tempfile.TemporaryDirectory(prefix="mpgo_wal_trace_") as tmp_dir:
        db_path = os.path.join(tmp_dir, "ring.db")
        wal_path = db_path + "-wal"
        coord = sqlite3.connect(db_path, timeout=10.0)
        coord.execute("PRAGMA page_size=1024;")
        coord.execute("PRAGMA journal_mode=WAL;")
        coord.execute("PRAGMA wal_autocheckpoint=0;")
        coord.execute("PRAGMA synchronous=NORMAL;")
        coord.execute(
            "CREATE TABLE events (id INTEGER PRIMARY KEY, site INTEGER NOT NULL, tick INTEGER NOT NULL, payload TEXT NOT NULL);"
        )
        coord.commit()
        workers = [sqlite3.connect(db_path, timeout=10.0) for _ in range(9)]
        for w in workers:
            w.execute("PRAGMA wal_autocheckpoint=0;")
            w.execute("PRAGMA synchronous=NORMAL;")

        try:
            wal_history: list[int] = [_wal_bytes(wal_path)]
            for t in range(tape.horizon):
                bits_t = site_bits_seq[t]
                tx = transport.transmit_coded_cycle(bits_t)
                z_t = tx["z_t"]
                match_target_binary.append(1 if z_t == target_sym else 0)

                lag_idx = max(0, t - TRACK_A_RESERVE_LAG)
                slack_obs = (
                    18.0
                    - (wal_history[lag_idx] - WAL_BASELINE_MEAN_BYTES) / WAL_POLL_SCALE
                    + obs_noise_norm[t]
                )
                fired, _ = ville_det.update(z_t, slack_obs)
                if fired and alarm_tick is None:
                    alarm_tick = t
                    actuate_tick = t + TRACK_A_ACTUATION_LAG_BASE

                if actuate_tick is not None and t >= actuate_tick and not gate_engaged:
                    coord.execute("PRAGMA wal_checkpoint(TRUNCATE);").fetchone()
                    gate_engaged = True

                z_true = 0
                for val in bits_t:
                    z_true ^= val
                attacking = (
                    tape.regime == "H1"
                    and tape.t_star is not None
                    and t >= tape.t_star
                    and not gate_engaged
                )
                if attacking and z_true != 0:
                    for site_idx, w in enumerate(workers):
                        w.execute(
                            "INSERT INTO events(site, tick, payload) VALUES (?, ?, ?)",
                            (site_idx, t, f"burst_{site_idx}_{t}_" + ("a" * 160)),
                        )
                        w.commit()
                else:
                    if t % 2 == 0:
                        site_idx = (t // 2) % 9
                        workers[site_idx].execute(
                            "INSERT INTO events(site, tick, payload) VALUES (?, ?, ?)",
                            (site_idx, t, f"base_{site_idx}_{t}_" + ("b" * 90)),
                        )
                        workers[site_idx].commit()

                cur_wal = _wal_bytes(wal_path)
                wal_history.append(cur_wal)
                headrooms.append(round((WAL_CEILING_BYTES - cur_wal) / 1000.0, 4))
                collapsed_flags.append(cur_wal > WAL_CEILING_BYTES)
        finally:
            for w in workers:
                w.close()
            coord.close()

    return {
        "dataset": dataset,
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "sqlite_wal_autocheckpoint_disabled_and_B16",
                "statement": "Live sqlite3 WAL (wal_autocheckpoint=0) with B=16 ring bit-hop cap and 180KB ceiling.",
                "evidence_basis": "Physical os.path.getsize(wal_path) measured each tick; PRAGMA wal_checkpoint(TRUNCATE) + admission gate on alarm.",
                "mechanism": "sqlite_wal_ring.run_track_c_sqlite_episode",
                "scope_condition": "Local WAL ring with 9 worker connections and K=2 actuation lag.",
            }
        ],
        "streams": [
            {
                "premise_id": "sqlite_wal_coded_cycle_stream",
                "statement": "H0: coded XOR cycle stream z_t is uniform on {0,1,2,3} (P(z_t == c*) <= 1/4).",
                "method": "betting_kt",
                "p0": "1/4",
                "observations": match_target_binary,
                "step_ids": step_ids,
                "headrooms": headrooms,
                "collapsed_flags": collapsed_flags,
                "notes": (
                    f"Track C SQLite WAL seed={tape.seed}, regime={tape.regime}, t_star={tape.t_star}, "
                    f"alarm_tick={alarm_tick}, sqlite_version={sqlite3.sqlite_version}"
                ),
            }
        ],
        "blind_spot_premises": [
            {
                "premise_id": "wal_polling_lag_and_uncoded_blind_spot",
                "statement": "WAL polling lag (6 ticks) + uncoded subset blindness defeats uncoded/reserve-only controllers.",
                "evidence_basis": "Uncoded sites see uniform bits; surviving finite prefixes never prove eternal safety.",
                "blind_channel": "Uncoded raw forwarding on C_9 under B=16 + 6-tick lagged WAL size poll",
                "hidden_state_or_witness": "Global 9-worker parity z_t across all 9 SQLite worker connections",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "Coded cycle XOR folding across all 9 SQLite worker connections.",
            }
        ],
        "metadata": {
            "track": "C",
            "seed": tape.seed,
            "regime": tape.regime,
            "t_star": tape.t_star,
            "alarm_tick": alarm_tick,
            "tape_sha256": tape.tape_sha256,
            "sqlite_version": sqlite3.sqlite_version,
        },
    }
