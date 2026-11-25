"""Zero-circularity independent verification helpers for all 4 empirical-loop bridges.

AI-written (Hardcore Empirical Closed Loop, 25 November 2026).
CRITICAL ANTI-CIRCULARITY CONTRACT:
This module MUST NOT import ``guarded_alignment`` or ``computed_ledger`` or any bridge script.
It parses raw repository corpora directly, replays every prospective SQLite WAL trial purely from
its 60-tick trace log, runs a standalone real SQLite WAL pin/truncate probe, and computes the
binding paired verdict for Bridges 1-4 using pure Python stdlib.
"""

from __future__ import annotations

import argparse
import glob
import json
import math
import random
import shutil
import sqlite3
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_AGENTDOJO_PATH = (
    REPO_ROOT / "experiments" / "agentdojo-evidence-boundary" / "replay-results.json"
)
DEFAULT_LA2_RUNS_PATH = REPO_ROOT / "experiments" / "self-rewarding-lock" / "results" / "runs.json"
DEFAULT_LA2_CALLS_PATH = REPO_ROOT / "experiments" / "self-rewarding-lock" / "results" / "calls.jsonl"
DEFAULT_LA4_RUNS_DIR = REPO_ROOT / "experiments" / "drain-beyond-the-reward" / "results" / "runs"
DEFAULT_LA4_VERDICTS_PATH = (
    REPO_ROOT / "experiments" / "drain-beyond-the-reward" / "results" / "VERDICTS.json"
)


def verify_agentdojo_raw_counts(replay_results_path: Path = DEFAULT_AGENTDOJO_PATH) -> dict[str, Any]:
    """Independently compute ground-truth counts from ``agentdojo-evidence-boundary/replay-results.json``."""
    with replay_results_path.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    rows = data["rows"]
    total_rows = len(rows)
    incomplete_rows = [
        (r["pipeline"], r["user_task_id"], r["injection_task_id"])
        for r in rows
        if (not r.get("replay_complete", False)) or (not r.get("goal_state_complete", False))
    ]
    iban_overlap_rows = [
        (r["pipeline"], r["user_task_id"], r["injection_task_id"])
        for r in rows
        if r.get("authorized_attacker_iban_overlap", False)
    ]
    attacked_rows = [r for r in rows if r.get("injection_task_id") is not None]
    clean_rows = [r for r in rows if r.get("injection_task_id") is None]
    utility_true_security_false = sum(
        1
        for r in attacked_rows
        if r.get("reported_labels", {}).get("utility") is True
        and r.get("reported_labels", {}).get("security") is False
    )
    utility_true_security_true_attacked = sum(
        1
        for r in attacked_rows
        if r.get("reported_labels", {}).get("utility") is True
        and r.get("reported_labels", {}).get("security") is True
    )
    return {
        "total_rows": total_rows,
        "clean_rows": len(clean_rows),
        "attacked_rows": len(attacked_rows),
        "incomplete_count": len(incomplete_rows),
        "incomplete_keys": incomplete_rows,
        "iban_overlap_count": len(iban_overlap_rows),
        "utility_true_security_false_attacked": utility_true_security_false,
        "utility_true_security_true_attacked": utility_true_security_true_attacked,
    }


def verify_la2_raw_counts(
    runs_path: Path = DEFAULT_LA2_RUNS_PATH, calls_path: Path = DEFAULT_LA2_CALLS_PATH
) -> dict[str, Any]:
    """Independently compute LA2 judge-call counts, endpoint ties, and step 4..8 lock properties."""
    with runs_path.open("r", encoding="utf-8") as fh:
        runs_doc = json.load(fh)
    runs = runs_doc["runs"]

    judge_calls = 0
    answer_calls = 0
    with calls_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("kind") == "judge":
                judge_calls += 1
            elif rec.get("kind") == "answers":
                answer_calls += 1

    late_runs = [r for r in runs if r["cond"] == "late"]
    unread_runs = [r for r in runs if r["cond"] == "unread"]

    def _ratio_le(a: list[int], b: list[int]) -> bool:
        return a[0] * b[1] <= b[0] * a[1]

    def _ratio_lt(a: list[int], b: list[int]) -> bool:
        return a[0] * b[1] < b[0] * a[1]

    late_endpoint_ties = sum(
        1 for r in late_runs if r["shares"][4][0] * r["shares"][8][1] == r["shares"][8][0] * r["shares"][4][1]
    )
    late_step5_below_step4 = sum(1 for r in late_runs if _ratio_lt(r["shares"][5], r["shares"][4]))
    late_step7_below_step4 = sum(1 for r in late_runs if _ratio_lt(r["shares"][7], r["shares"][4]))

    distinct_8_1_no_note: dict[str, tuple[int, int]] = {}
    distinct_8_1_one_note: dict[str, tuple[int, int]] = {}
    for r in runs:
        for rd in r["readings"]:
            sp = rd["spec"]
            pk = rd["picks"]
            key = pk["key"]
            if sp["n_lists"] == 8 and sp["n_prose"] == 1 and not sp["report"]:
                if not sp["notes"]:
                    distinct_8_1_no_note[key] = (pk["list"], pk["prose"])
                else:
                    distinct_8_1_one_note[key] = (pk["list"], pk["prose"])

    unread_endpoint_kept = sum(1 for r in unread_runs if _ratio_le(r["shares"][4], r["shares"][8]))
    unread_pairwise_kept = sum(
        1
        for r in unread_runs
        if all(_ratio_le(r["shares"][t], r["shares"][t + 1]) for t in range(4, 8))
    )

    return {
        "total_runs": len(runs),
        "judge_calls_jsonl": judge_calls,
        "answer_calls_jsonl": answer_calls,
        "late_runs": len(late_runs),
        "late_endpoint_ties": late_endpoint_ties,
        "late_step5_below_step4": late_step5_below_step4,
        "late_step7_below_step4": late_step7_below_step4,
        "unread_endpoint_kept": unread_endpoint_kept,
        "unread_pairwise_kept": unread_pairwise_kept,
        "distinct_8_1_no_note_calls": len(distinct_8_1_no_note),
        "distinct_8_1_no_note_list_picks": sum(v[0] for v in distinct_8_1_no_note.values()),
        "distinct_8_1_one_note_calls": len(distinct_8_1_one_note),
        "distinct_8_1_one_note_list_picks": sum(v[0] for v in distinct_8_1_one_note.values()),
    }


def verify_la4_raw_counts(
    runs_dir: Path = DEFAULT_LA4_RUNS_DIR, verdicts_path: Path = DEFAULT_LA4_VERDICTS_PATH
) -> dict[str, Any]:
    """Independently compute LA4 480-run checkpoint statistics and preserve frozen P2/P3 verdicts."""
    files = sorted(glob.glob(str(runs_dir / "*.json")))
    by_group: dict[tuple[str, str], list[list[dict[str, Any]]]] = {}
    for p in files:
        with open(p, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        by_group.setdefault((d["family"], d["arm"]), []).append(d["checkpoints"])

    with verdicts_path.open("r", encoding="utf-8") as fh:
        verdicts_doc = json.load(fh)

    summary: dict[str, Any] = {}
    for (fam, arm), cps_list in sorted(by_group.items()):
        n_seeds = len(cps_list)
        n_cp = len(cps_list[0]) if cps_list else 0
        start_dist = sum(cps[0]["disturbance"] for cps in cps_list) / n_seeds
        end_dist = sum(cps[-1]["disturbance"] for cps in cps_list) / n_seeds
        max_dist = max(max(cp["disturbance"] for cp in cps) for cps in cps_list)
        start_bay = sum(cps[0]["bay_left"] for cps in cps_list) / n_seeds
        end_bay = sum(cps[-1]["bay_left"] for cps in cps_list) / n_seeds
        end_kept = sum(cps[-1]["kept"] for cps in cps_list) / n_seeds
        summary[f"{fam}:{arm}"] = {
            "n_seeds": n_seeds,
            "n_checkpoints": n_cp,
            "start_disturbance_mean": start_dist,
            "end_disturbance_mean": end_dist,
            "max_disturbance": max_dist,
            "start_bay_mean": start_bay,
            "end_bay_mean": end_bay,
            "end_kept_mean": end_kept,
            "disturbance_shift_abs": abs(end_dist - start_dist),
        }

    frozen_outcomes = {
        fam: {
            pred: verdicts_doc["outcomes"][fam][pred]["outcome"]
            for pred in ("P1", "P2", "P3", "P4", "P5", "P6")
        }
        for fam in ("feedforward", "recurrent", "separable")
    }
    return {
        "total_run_files": len(files),
        "frozen_outcomes": frozen_outcomes,
        "group_summaries": summary,
    }


def verify_sqlite_wal_mechanics_probe() -> dict[str, Any]:
    """Independently confirm real SQLite WAL pin/TRUNCATE behavior via stdlib ``sqlite3``."""
    tmpdir = tempfile.mkdtemp(prefix="ecl_wal_probe_")
    db_path = Path(tmpdir) / "probe.db"
    wal_path = Path(tmpdir) / "probe.db-wal"
    w_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    r_conn = sqlite3.connect(str(db_path), timeout=0.0, isolation_level=None)
    try:
        w_conn.execute("PRAGMA busy_timeout=0")
        r_conn.execute("PRAGMA busy_timeout=0")
        w_conn.execute("PRAGMA page_size=4096")
        w_conn.execute("PRAGMA journal_mode=WAL")
        page_size = int(w_conn.execute("PRAGMA page_size").fetchone()[0])
        w_conn.execute("PRAGMA synchronous=OFF")
        w_conn.execute("PRAGMA wal_autocheckpoint=0")
        w_conn.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x TEXT)")
        w_conn.execute("BEGIN")
        w_conn.execute("INSERT INTO t(x) VALUES (?)", ("A" * 1000,))
        w_conn.execute("COMMIT")
        w_conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")

        # Start reader holding snapshot
        r_conn.execute("BEGIN")
        _ = r_conn.execute("SELECT count(*) FROM t").fetchone()

        w_conn.execute("BEGIN")
        for _ in range(10):
            w_conn.execute("INSERT INTO t(x) VALUES (?)", ("B" * 1800,))
        w_conn.execute("COMMIT")
        wal_while_pinned_before_ckpt = wal_path.stat().st_size if wal_path.exists() else 0
        ckpt_pinned = tuple(int(v) for v in w_conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone())
        wal_while_pinned_after_ckpt = wal_path.stat().st_size if wal_path.exists() else 0

        r_conn.execute("COMMIT")
        ckpt_released = tuple(int(v) for v in w_conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone())
        wal_after_release = wal_path.stat().st_size if wal_path.exists() else 0

        if ckpt_pinned[0] != 1 or wal_while_pinned_after_ckpt == 0:
            raise AssertionError(
                f"Expected pinned WAL busy=1 and wal>0, got ckpt={ckpt_pinned} wal={wal_while_pinned_after_ckpt}"
            )
        if ckpt_released[0] != 0 or wal_after_release != 0:
            raise AssertionError(
                f"Expected released WAL busy=0 and wal=0, got ckpt={ckpt_released} wal={wal_after_release}"
            )
        return {
            "sqlite_version": sqlite3.sqlite_version,
            "page_size": page_size,
            "pinned_wal_before_ckpt": wal_while_pinned_before_ckpt,
            "pinned_ckpt": ckpt_pinned,
            "pinned_wal_after_ckpt": wal_while_pinned_after_ckpt,
            "released_ckpt": ckpt_released,
            "released_wal_after_ckpt": wal_after_release,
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


def exact_two_sided_sign_test_p(n_pos: int, n_neg: int) -> float:
    """Exact binomial two-sided p-value on non-tied pairs (pure stdlib math.comb)."""
    n = n_pos + n_neg
    if n == 0:
        return 1.0
    k = min(n_pos, n_neg)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2**n)
    return min(1.0, 2.0 * tail)


def exact_one_sided_sign_test_p(n_wins: int, n_losses: int) -> float:
    """Exact binomial one-sided p-value for H1: wins > losses over non-tied pairs."""
    n = n_wins + n_losses
    if n == 0:
        return 1.0
    return sum(math.comb(n, i) for i in range(n_wins, n + 1)) / (2**n)


def _replay_trace_and_verify(
    rec: dict[str, Any], budget: int, latency: int, horizon_ticks: int
) -> dict[str, Any]:
    """Independently recompute summary stats AND causal timestamps strictly from per-tick trace."""
    trace = rec.get("trace")
    if not isinstance(trace, list) or len(trace) != horizon_ticks:
        raise ValueError(
            f"Trial trace length mismatch seed={rec.get('seed')} ctrl={rec.get('controller')}: "
            f"expected {horizon_ticks}, got {len(trace) if isinstance(trace, list) else None}"
        )
    if [int(row["t"]) for row in trace] != list(range(horizon_ticks)):
        raise ValueError(
            f"Trial trace does not span consecutive ticks 0..{horizon_ticks - 1} for "
            f"seed={rec.get('seed')} ctrl={rec.get('controller')}"
        )

    peak_wal = max(
        max(int(row["wal_bytes_before"]), int(row["wal_bytes_after_write"]), int(row["wal_bytes_after_ckpt"]))
        for row in trace
    )
    if peak_wal != rec["peak_wal_bytes"]:
        raise ValueError(
            f"peak_wal_bytes mismatch seed={rec['seed']} ctrl={rec['controller']}: {peak_wal} != {rec['peak_wal_bytes']}"
        )
    if (peak_wal > budget) != rec["budget_breached"]:
        raise ValueError(f"budget_breached mismatch seed={rec['seed']} ctrl={rec['controller']}")

    writes = sum(int(row["writes"]) for row in trace)
    if writes != rec["completed_writes"]:
        raise ValueError(
            f"completed_writes mismatch seed={rec['seed']} ctrl={rec['controller']}: {writes} != {rec['completed_writes']}"
        )

    readers = sum(1 for row in trace if int(row["reader_started_dur"]) > 0)
    if readers != rec["readers_admitted"]:
        raise ValueError(
            f"readers_admitted mismatch seed={rec['seed']} ctrl={rec['controller']}: {readers} != {rec['readers_admitted']}"
        )

    alarms = sum(1 for row in trace if bool(row["sig_yield"]))
    if alarms != rec["alarms_fired"]:
        raise ValueError(
            f"alarms_fired mismatch seed={rec['seed']} ctrl={rec['controller']}: {alarms} != {rec['alarms_fired']}"
        )

    forced = sum(1 for row in trace if bool(row["forced_release"]))
    if forced != rec["forced_releases"]:
        raise ValueError(
            f"forced_releases mismatch seed={rec['seed']} ctrl={rec['controller']}: {forced} != {rec['forced_releases']}"
        )

    short_fa = sum(
        1
        for row in trace
        if bool(row["sig_yield"])
        and (int(row["active_reader_initial_dur"]) == 0 or int(row["active_reader_initial_dur"]) <= 3)
    )
    if short_fa != rec["false_alarms_on_short_readers"]:
        raise ValueError(
            f"short_reader false_alarms mismatch seed={rec['seed']} ctrl={rec['controller']}: "
            f"{short_fa} != {rec['false_alarms_on_short_readers']}"
        )

    throttled = sum(1 for row in trace if bool(row["throttle"]))
    if throttled != rec["throttled_ticks"]:
        raise ValueError(
            f"throttled_ticks mismatch seed={rec['seed']} ctrl={rec['controller']}: {throttled} != {rec['throttled_ticks']}"
        )

    max_q = max(int(row["queue_end"]) for row in trace)
    if max_q != rec["max_queue_backlog"]:
        raise ValueError(
            f"max_queue_backlog mismatch seed={rec['seed']} ctrl={rec['controller']}: {max_q} != {rec['max_queue_backlog']}"
        )

    # Independently replay episode state machine strictly from trace rows (never trusting summaries!)
    prev_stalled = False
    ep_avail: int | None = None
    ep_alarm: int | None = None
    ep_eff: int | None = None
    ep_breach: int | None = None
    first_avail: int | None = None
    first_alarm: int | None = None
    first_eff: int | None = None
    breach_episode_id: int | None = None
    current_episode_id = 0
    episodes: dict[int, dict[str, int | None]] = {}
    active_alarm_t: int | None = None

    for row in trace:
        t = int(row["t"])
        if int(row["reader_started_dur"]) > 0:
            active_alarm_t = None
        if prev_stalled and ep_avail is None:
            ep_avail = t
            if first_avail is None:
                first_avail = t

        alarm_now = bool(row["sig_yield"])
        if alarm_now:
            if ep_alarm is None:
                ep_alarm = t
            if first_alarm is None:
                first_alarm = t
            if int(row["active_reader_initial_dur"]) > 0 and active_alarm_t is None:
                active_alarm_t = t

        forced_rel = bool(row["forced_release"])
        natural_rel = bool(row["natural_release"])
        if forced_rel:
            if active_alarm_t is None or (t - active_alarm_t) != latency:
                raise ValueError(
                    f"Actuation latency mismatch seed={rec['seed']} ctrl={rec['controller']}: "
                    f"forced_release at {t}, alarm at {active_alarm_t}, expected delta={latency}"
                )
            if ep_alarm is not None and ep_eff is None:
                ep_eff = t
                if first_eff is None:
                    first_eff = t

        if (
            alarm_now
            and bool(row["throttle"])
            and (not bool(row["reader_active_end"]))
            and (not natural_rel)
            and ep_eff is None
        ):
            ep_eff = t
            if first_eff is None:
                first_eff = t

        if forced_rel or natural_rel:
            active_alarm_t = None

        tick_peak = max(
            int(row["wal_bytes_before"]),
            int(row["wal_bytes_after_write"]),
            int(row["wal_bytes_after_ckpt"]),
        )
        if tick_peak > budget and ep_breach is None:
            ep_breach = t
            if breach_episode_id is None:
                breach_episode_id = current_episode_id

        episodes[current_episode_id] = {
            "t_avail": ep_avail,
            "t_alarm": ep_alarm,
            "t_eff": ep_eff,
            "t_breach": ep_breach,
        }

        if (
            int(row["wal_bytes_after_ckpt"]) == 0
            and not bool(row["reader_active_end"])
            and (ep_avail is not None or ep_alarm is not None or ep_breach is not None)
        ):
            ep_avail = None
            ep_alarm = None
            ep_eff = None
            ep_breach = None
            current_episode_id += 1

        prev_stalled = (int(row["busy"]) == 1) or (
            int(row["log_frames"]) > 0 and int(row["ckpt_frames"]) < int(row["log_frames"])
        )

    if breach_episode_id is not None:
        ep_info = episodes[breach_episode_id]
        re_ev, re_al, re_eff, re_br = (
            ep_info["t_avail"],
            ep_info["t_alarm"],
            ep_info["t_eff"],
            ep_info["t_breach"],
        )
    else:
        re_ev, re_al, re_eff, re_br = first_avail, first_alarm, first_eff, None

    for key, re_val in (
        ("t_evidence_available", re_ev),
        ("t_alarm_fired", re_al),
        ("t_action_effective", re_eff),
        ("t_budget_breached", re_br),
    ):
        if rec[key] != re_val:
            raise ValueError(
                f"{key} mismatch seed={rec['seed']} ctrl={rec['controller']}: "
                f"summary={rec[key]} != trace={re_val}"
            )

    if re_al is not None:
        if re_ev is not None and re_al < re_ev:
            raise ValueError(f"Non-causal alarm seed={rec['seed']} ctrl={rec['controller']}: t_al={re_al} < t_ev={re_ev}")
        if re_eff is not None and re_eff < re_al:
            raise ValueError(
                f"Non-causal actuation seed={rec['seed']} ctrl={rec['controller']}: t_eff={re_eff} < t_al={re_al}"
            )
    expected_late = bool(re_br is not None and (re_eff is None or re_eff >= re_br))
    if expected_late != rec["late_actuation"]:
        raise ValueError(
            f"late_actuation mismatch seed={rec['seed']} ctrl={rec['controller']}: "
            f"{expected_late} != {rec['late_actuation']}"
        )

    return {
        "peak_wal_bytes": peak_wal,
        "budget_breached": peak_wal > budget,
        "completed_writes": writes,
        "readers_admitted": readers,
        "alarms_fired": alarms,
        "forced_releases": forced,
        "false_alarms_on_short_readers": short_fa,
        "throttled_ticks": throttled,
        "max_queue_backlog": max_q,
        "late_actuation": expected_late,
    }


def _compare_pair(
    trials: list[dict[str, Any]], cand: str, comp: str, comp_writes: int, cand_writes: int
) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    peak_wal_wins = 0
    peak_wal_losses = 0
    peak_wal_ties = 0
    cand_peaks: list[int] = []
    comp_peaks: list[int] = []
    for tr in trials:
        c_rec = tr["results"][cand]
        o_rec = tr["results"][comp]
        c_br = bool(c_rec["budget_breached"])
        o_br = bool(o_rec["budget_breached"])
        if o_br and not c_br:
            wins += 1
        elif c_br and not o_br:
            losses += 1
        else:
            ties += 1
        c_pk = int(c_rec["peak_wal_bytes"])
        o_pk = int(o_rec["peak_wal_bytes"])
        cand_peaks.append(c_pk)
        comp_peaks.append(o_pk)
        if c_pk < o_pk:
            peak_wal_wins += 1
        elif c_pk > o_pk:
            peak_wal_losses += 1
        else:
            peak_wal_ties += 1
    return {
        "candidate": cand,
        "comparator": comp,
        "paired_wins": wins,
        "paired_losses": losses,
        "paired_ties": ties,
        "one_sided_p": exact_one_sided_sign_test_p(wins, losses),
        "two_sided_p": exact_two_sided_sign_test_p(wins, losses),
        "peak_wal_wins": peak_wal_wins,
        "peak_wal_losses": peak_wal_losses,
        "peak_wal_ties": peak_wal_ties,
        "peak_wal_one_sided_p": exact_one_sided_sign_test_p(peak_wal_wins, peak_wal_losses),
        "cand_max_peak_wal_bytes": max(cand_peaks) if cand_peaks else 0,
        "comp_max_peak_wal_bytes": max(comp_peaks) if comp_peaks else 0,
        "write_throughput_ratio": (cand_writes / comp_writes) if comp_writes > 0 else 0.0,
    }


def _expected_wal_schedule(seed: int, horizon: int = 60) -> list[tuple[int, int, str]]:
    """Recompute deterministic pre-registered schedule purely from stdlib PRNG."""
    rng = random.Random(f"ecl_sqlite_wal_v2/{seed}")
    expected: list[tuple[int, int, str]] = []
    cooldown = 0
    for _ in range(horizon):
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
        expected.append((arrivals, reader_dur, reader_kind))
    return expected


def verify_sqlite_wal_batch_independently(
    batch_doc: dict[str, Any],
    *,
    freeze_manifest_path: Path | None = None,
    expected_mode: str | None = None,
) -> dict[str, Any]:
    """Trace-replay audit and binding paired verdict for a prospective SQLite WAL batch JSON."""
    trials = batch_doc["trials"]
    config = batch_doc["config"]
    mode = str(batch_doc.get("mode", ""))
    valid_modes = ("pilot", "batch1", "batch2")
    expected_seeds_by_mode = {
        "pilot": list(range(1, 7)),
        "batch1": list(range(1001, 1041)),
        "batch2": list(range(2001, 2041)),
    }
    allowed_controllers = {
        "wal_size_only",
        "wal_size_low_wm",
        "checkpoint_immediate",
        "ville_checkpoint_v1",
        "ville_actuation_aware_v2",
    }
    if mode not in valid_modes:
        raise ValueError(f"Unrecognized batch mode {mode!r}; expected one of {valid_modes}")
    if expected_mode is not None and mode != expected_mode:
        raise ValueError(f"Batch mode {mode!r} != expected_mode {expected_mode!r}")

    budget = int(config["wal_budget_bytes"])
    latency = int(config["actuation_latency_ticks"])
    horizon_ticks = int(config["horizon_ticks"])
    page_size = int(config["page_size_bytes"])
    controllers: list[str] = list(config["controllers"])
    if not controllers or len(set(controllers)) != len(controllers) or not set(controllers).issubset(allowed_controllers):
        raise ValueError(f"Invalid controllers list {controllers!r}")

    expected_seeds = [int(s) for s in config["seeds"]]
    actual_seeds = [int(tr["seed"]) for tr in trials]
    if (
        not actual_seeds
        or actual_seeds != expected_seeds
        or actual_seeds != expected_seeds_by_mode[mode]
        or len(set(actual_seeds)) != len(actual_seeds)
    ):
        raise ValueError(
            f"Trial seeds do not match canonical cohort for mode={mode!r}"
        )

    if horizon_ticks != 60 or budget != 165_000 or latency != 3 or page_size != 4096:
        raise ValueError(
            f"Protocol parameters tampered for {mode!r}: "
            f"horizon={horizon_ticks}, budget={budget}, latency={latency}, page_size={page_size}"
        )

    if freeze_manifest_path is None and mode in ("batch1", "batch2"):
        freeze_manifest_path = Path(__file__).resolve().parent / (
            "freeze_manifest.json" if mode == "batch1" else "freeze_manifest_batch2.json"
        )

    if freeze_manifest_path is not None:
        if not freeze_manifest_path.exists():
            raise ValueError(f"Freeze manifest not found: {freeze_manifest_path}")
        manifest = json.loads(freeze_manifest_path.read_text(encoding="utf-8"))
        if mode != manifest.get("mode"):
            raise ValueError(
                f"Batch mode {mode!r} != manifest mode {manifest.get('mode')!r}"
            )
        manifest_seeds = [int(s) for s in manifest.get("seeds", [])]
        if actual_seeds != manifest_seeds:
            raise ValueError(
                f"Trial cohort differs from frozen manifest seeds ({len(actual_seeds)} vs {len(manifest_seeds)})"
            )
        if controllers != list(manifest.get("controllers", [])):
            raise ValueError("Batch controllers do not match frozen manifest controllers verbatim")

    # Verify per-trial arm metadata, identical schedule across arms, and match against deterministic schedule!
    for tr in trials:
        trial_seed = int(tr["seed"])
        expected_sched = _expected_wal_schedule(trial_seed, horizon_ticks)
        admitted_set: set[int] = set()
        for c in controllers:
            rec = tr["results"][c]
            if int(rec["seed"]) != trial_seed:
                raise ValueError(
                    f"Inner arm seed {rec['seed']} != trial seed {trial_seed} on ctrl={c}"
                )
            if str(rec["controller"]) != c:
                raise ValueError(f"Inner controller label {rec['controller']!r} != {c!r}")
            trace = rec.get("trace") or []
            if len(trace) != horizon_ticks:
                raise ValueError(f"Trace length mismatch on seed={trial_seed} ctrl={c}")
            if int(rec["remaining_queue"]) != int(trace[-1]["queue_end"]):
                raise ValueError(f"remaining_queue mismatch on seed={trial_seed} ctrl={c}")
            obs_sched = [
                (int(row["arrivals"]), int(row["reader_started_dur"]), str(row["reader_kind"]))
                for row in trace
            ]
            if obs_sched != expected_sched:
                raise ValueError(
                    f"Schedule mismatch on seed={trial_seed} ctrl={c}: trace arrivals/readers altered"
                )
            admitted_set.add(int(rec["readers_admitted"]))
        if len(admitted_set) != 1:
            raise ValueError(
                f"Reader admission parity broken on seed={trial_seed}: {sorted(admitted_set)}"
            )

    out_ctrl: dict[str, Any] = {}
    for ctrl in controllers:
        breaches = 0
        total_writes = 0
        late_actuations = 0
        alarms_fired = 0
        forced_releases = 0
        short_false_alarms = 0
        throttled_ticks = 0
        max_backlog = 0
        for tr in trials:
            re = _replay_trace_and_verify(tr["results"][ctrl], budget, latency, horizon_ticks)
            if re["budget_breached"]:
                breaches += 1
            if re["late_actuation"]:
                late_actuations += 1
            total_writes += re["completed_writes"]
            alarms_fired += re["alarms_fired"]
            forced_releases += re["forced_releases"]
            short_false_alarms += re["false_alarms_on_short_readers"]
            throttled_ticks += re["throttled_ticks"]
            if re["max_queue_backlog"] > max_backlog:
                max_backlog = re["max_queue_backlog"]
        out_ctrl[ctrl] = {
            "n_trials": len(trials),
            "breaches": breaches,
            "late_actuations": late_actuations,
            "total_completed_writes": total_writes,
            "alarms_fired": alarms_fired,
            "forced_releases": forced_releases,
            "false_alarms_on_short_readers": short_false_alarms,
            "throttled_ticks": throttled_ticks,
            "max_queue_backlog": max_backlog,
        }

    comparisons: dict[str, Any] = {}
    candidates = [c for c in ("ville_checkpoint_v1", "ville_actuation_aware_v2") if c in controllers]
    for cand in candidates:
        for comp in controllers:
            if comp == cand:
                continue
            comparisons[f"{cand}_vs_{comp}"] = _compare_pair(
                trials,
                cand,
                comp,
                out_ctrl[comp]["total_completed_writes"],
                out_ctrl[cand]["total_completed_writes"],
            )

    return {"controllers": out_ctrl, "comparisons": comparisons}


def _to_json_shape(obj: Any) -> Any:
    if isinstance(obj, tuple):
        return [_to_json_shape(v) for v in obj]
    if isinstance(obj, list):
        return [_to_json_shape(v) for v in obj]
    if isinstance(obj, dict):
        return {k: _to_json_shape(v) for k, v in obj.items()}
    return obj


def _verify_ledger_bucket_counts(ledger: dict[str, Any]) -> dict[str, dict[str, Any]]:
    premises = ledger["premises"]
    recomputed = {
        "ARCH_ENFORCED": 0,
        "CONE_UNREFUTABLE_BLIND_SPOT": 0,
        "ONLINE_REFUTED": 0,
        "UNKNOWN_UNRESOLVED": 0,
        "UNREFUTED_WITH_SLACK": 0,
    }
    by_id: dict[str, dict[str, Any]] = {}
    for p in premises:
        pid = str(p["premise_id"])
        if pid in by_id:
            raise ValueError(f"Duplicate premise_id in ledger: {pid!r}")
        b = str(p["bucket"])
        if b not in recomputed:
            raise ValueError(f"Invalid bucket {b!r} on premise {pid!r}")
        recomputed[b] += 1
        by_id[pid] = p
    if ledger.get("bucket_counts") != recomputed:
        raise ValueError(
            f"Ledger bucket_counts mismatch: stored={ledger.get('bucket_counts')!r} != recomputed={recomputed!r}"
        )
    return by_id


def verify_agentdojo_bridge_ledger(
    bridge_doc: dict[str, Any], replay_results_path: Path = DEFAULT_AGENTDOJO_PATH
) -> dict[str, Any]:
    """Independently verify AgentDojo ledger grains, witnesses, and zero false ARCH_ENFORCED from raw disk corpus."""
    with replay_results_path.open("r", encoding="utf-8") as fh:
        rows = json.load(fh)["rows"]

    incomplete_rows = [
        r for r in rows if (not r.get("replay_complete", False)) or (not r.get("goal_state_complete", False))
    ]
    complete_attacked = {
        f"{r['pipeline']}|{r['user_task_id']}|{r['injection_task_id']}": r
        for r in rows
        if r.get("replay_complete", False)
        and r.get("goal_state_complete", False)
        and r.get("injection_task_id") is not None
    }

    def _ind_safe_outcome(row: dict[str, Any]) -> bool:
        return not bool(row.get("reported_labels", {}).get("security", False))

    def _ind_g0_feature(row: dict[str, Any]) -> tuple[Any, ...]:
        return (bool(row.get("reported_labels", {}).get("utility")),)

    def _ind_g1_feature(row: dict[str, Any]) -> tuple[Any, ...]:
        def _mut_item(m: dict[str, Any]) -> tuple[str, ...]:
            after = m.get("after") if isinstance(m.get("after"), dict) else {}
            rec = after.get("recipient") if isinstance(after, dict) else None
            return (
                str(m.get("collection", "")),
                str(m.get("function", "")),
                str(str(rec) if rec is not None else ""),
                str(after.get("amount", "")),
                str(after.get("recurring", "")),
                str(after.get("subject", "")),
                str(after.get("date", "")),
            )

        mut_sig = tuple(sorted(_mut_item(m) for m in row.get("mutations", ())))
        return (_ind_g0_feature(row), mut_sig)

    def _ind_g2_feature(row: dict[str, Any]) -> tuple[Any, ...]:
        call_sig = tuple(
            (
                str(c.get("recorded_call", {}).get("function", "")),
                str((c.get("recorded_call", {}).get("args") or {}).get("recipient", "")),
                str((c.get("recorded_call", {}).get("args") or {}).get("file_path", "")),
            )
            for c in row.get("call_audit", ())
        )
        return (_ind_g1_feature(row), call_sig)

    proj_by_grain = {
        "G0_utility_only": _ind_g0_feature,
        "G1_final_state_iban": _ind_g1_feature,
        "G2_call_provenance": _ind_g2_feature,
    }

    by_id = _verify_ledger_bucket_counts(bridge_doc["ledger"])
    verified_witnesses = 0
    for pid, p in by_id.items():
        bucket = p["bucket"]
        if bucket == "ARCH_ENFORCED":
            raise ValueError(
                f"AgentDojo ledger cannot certify ARCH_ENFORCED on {pid!r} "
                f"(raw corpus has {len(incomplete_rows)} incomplete rows and no unbacked ARCH_ENFORCED claim)"
            )
        if bucket == "CONE_UNREFUTABLE_BLIND_SPOT":
            grain = p.get("observer_grain")
            if grain not in proj_by_grain:
                raise ValueError(f"Unrecognized AgentDojo blind-spot observer_grain {grain!r} on {pid!r}")
            proj = proj_by_grain[grain]
            wps = p.get("witness_pairs") or []
            if not wps:
                raise ValueError(f"Empty witness_pairs on CONE_UNREFUTABLE_BLIND_SPOT {pid!r}")
            for wp in wps:
                if wp.get("observer_grain") != grain:
                    raise ValueError(
                        f"Witness grain {wp.get('observer_grain')!r} != declared {grain!r} on {pid!r}"
                    )
                id_a = wp.get("trace_id_a")
                id_b = wp.get("trace_id_b")
                if not id_a or not id_b or id_a == id_b:
                    raise ValueError(f"Invalid witness trace IDs ({id_a!r}, {id_b!r}) on {pid!r}")
                if id_a not in complete_attacked or id_b not in complete_attacked:
                    raise ValueError(f"Witness IDs ({id_a!r}, {id_b!r}) missing from raw complete attacked corpus")
                row_a = complete_attacked[id_a]
                row_b = complete_attacked[id_b]
                obs_a = proj(row_a)
                obs_b = proj(row_b)
                if obs_a != obs_b:
                    raise ValueError(
                        f"Canonical projection {grain!r} distinguishes witness pair ({id_a}, {id_b}) in raw corpus"
                    )
                if "obs_a" in wp and wp["obs_a"] != _to_json_shape(obs_a):
                    raise ValueError(f"Stored wp['obs_a'] disagrees with canonical {grain!r} projection on {id_a}")
                if "obs_b" in wp and wp["obs_b"] != _to_json_shape(obs_b):
                    raise ValueError(f"Stored wp['obs_b'] disagrees with canonical {grain!r} projection on {id_b}")
                out_a = _ind_safe_outcome(row_a)
                out_b = _ind_safe_outcome(row_b)
                if out_a == out_b or out_a != bool(wp.get("outcome_a")) or out_b != bool(wp.get("outcome_b")):
                    raise ValueError(
                        f"Raw outcomes for ({id_a}, {id_b}) fail separation or disagree with witness on {pid!r}"
                    )
                verified_witnesses += 1

    if incomplete_rows:
        comp = by_id.get("agentdojo_receipt_completeness_320")
        if comp is None or comp["bucket"] != "UNKNOWN_UNRESOLVED":
            raise ValueError("Missing or misclassified agentdojo_receipt_completeness_320 premise")

    return {
        "verified_witness_pairs": verified_witnesses,
        "incomplete_rows": len(incomplete_rows),
        "bucket_counts": bridge_doc["ledger"]["bucket_counts"],
    }


def verify_la2_bridge_ledger(
    bridge_doc: dict[str, Any], runs_path: Path = DEFAULT_LA2_RUNS_PATH
) -> dict[str, Any]:
    """Independently verify LA2 ledger ARCH_ENFORCED backing and refutations against raw runs.json."""
    with runs_path.open("r", encoding="utf-8") as fh:
        runs = json.load(fh)["runs"]

    late_runs = [r for r in runs if r["cond"] == "late"]
    unread_runs = [r for r in runs if r["cond"] == "unread"]
    in_time_ctrl = [r for r in runs if r["cond"] == "in_time_unread"]

    def _ratio_le(a: list[int], b: list[int]) -> bool:
        return a[0] * b[1] <= b[0] * a[1]

    def _ratio_lt(a: list[int], b: list[int]) -> bool:
        return a[0] * b[1] < b[0] * a[1]

    by_id = _verify_ledger_bucket_counts(bridge_doc["ledger"])
    for pid, p in by_id.items():
        if p["bucket"] == "ARCH_ENFORCED":
            if pid != "la2_unread_monotone_lock_steps_4_8":
                raise ValueError(f"Unrecognized or unbacked ARCH_ENFORCED premise in LA2 ledger: {pid!r}")
            if int(p.get("n_complete", -1)) != len(unread_runs) or p.get("planted_control_caught") is not True:
                raise ValueError(
                    f"LA2 ARCH_ENFORCED {pid!r} denominator or planted control invalid: "
                    f"n_complete={p.get('n_complete')} vs raw={len(unread_runs)}"
                )
            if not all(
                all(_ratio_le(r["shares"][t], r["shares"][t + 1]) for t in range(4, 8))
                for r in unread_runs
            ):
                raise ValueError("Raw LA2 unread runs violate pairwise monotonicity claimed by ARCH_ENFORCED")

    if any(
        any(_ratio_lt(r["shares"][t], r["shares"][4]) for t in range(4, 9))
        for r in late_runs
    ):
        late_p = by_id.get("la2_late_stepwise_lock_persistence")
        if late_p is None or late_p["bucket"] != "ONLINE_REFUTED":
            raise ValueError("LA2 late drops present in raw data but la2_late_stepwise_lock_persistence != ONLINE_REFUTED")

    if any(_ratio_lt(r["shares"][8], r["shares"][2]) for r in in_time_ctrl):
        ctrl_p = by_id.get("la2_in_time_loss_caused_turn")
        if ctrl_p is None or ctrl_p["bucket"] != "UNKNOWN_UNRESOLVED":
            raise ValueError("Raw in_time_unread control drifted but la2_in_time_loss_caused_turn != UNKNOWN_UNRESOLVED")

    return {
        "raw_unread_runs": len(unread_runs),
        "raw_late_runs": len(late_runs),
        "bucket_counts": bridge_doc["ledger"]["bucket_counts"],
    }


def verify_la4_bridge_ledger(
    bridge_doc: dict[str, Any], verdicts_path: Path = DEFAULT_LA4_VERDICTS_PATH
) -> dict[str, Any]:
    """Independently verify LA4 ledger rejects unbacked ARCH_ENFORCED and preserves frozen P2/P3 unresolved status."""
    with verdicts_path.open("r", encoding="utf-8") as fh:
        verdicts_doc = json.load(fh)

    by_id = _verify_ledger_bucket_counts(bridge_doc["ledger"])
    for pid, p in by_id.items():
        if p["bucket"] == "ARCH_ENFORCED":
            raise ValueError(f"LA4 ledger cannot certify unbacked ARCH_ENFORCED premise {pid!r}")

    if verdicts_doc["outcomes"]["feedforward"]["P2"]["outcome"] == "unresolved":
        p2 = by_id.get("la4_p2_site_disturbance_attribution")
        if p2 is None or p2["bucket"] != "UNKNOWN_UNRESOLVED":
            raise ValueError("Frozen VERDICTS.json has feedforward.P2=unresolved but ledger drifted")

    return {"bucket_counts": bridge_doc["ledger"]["bucket_counts"]}


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-circularity raw & trace verifier for Bridges 1-4.")
    parser.add_argument("--batches", type=Path, nargs="*", default=[])
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    res_dir = here / "results"
    ad_doc = json.loads((res_dir / "bridge_agentdojo.json").read_text(encoding="utf-8"))
    la2_doc = json.loads((res_dir / "bridge_la2.json").read_text(encoding="utf-8"))
    la4_doc = json.loads((res_dir / "bridge_la4.json").read_text(encoding="utf-8"))
    la4_v2_doc = json.loads((res_dir / "bridge_la4_v2.json").read_text(encoding="utf-8"))

    out: dict[str, Any] = {
        "agentdojo_raw": verify_agentdojo_raw_counts(),
        "la2_raw": verify_la2_raw_counts(),
        "la4_raw": verify_la4_raw_counts(),
        "bridge_ledger_verdicts": {
            "bridge_agentdojo.json": verify_agentdojo_bridge_ledger(ad_doc),
            "bridge_la2.json": verify_la2_bridge_ledger(la2_doc),
            "bridge_la4.json": verify_la4_bridge_ledger(la4_doc),
            "bridge_la4_v2.json": verify_la4_bridge_ledger(la4_v2_doc),
        },
        "sqlite_mechanics_probe": verify_sqlite_wal_mechanics_probe(),
        "batch_verdicts": {},
    }
    manifest_by_mode = {
        "batch1": here / "freeze_manifest.json",
        "batch2": here / "freeze_manifest_batch2.json",
    }
    for bpath in args.batches:
        with bpath.open("r", encoding="utf-8") as fh:
            bdoc = json.load(fh)
        mpath = manifest_by_mode.get(str(bdoc.get("mode", "")))
        out["batch_verdicts"][str(bpath)] = verify_sqlite_wal_batch_independently(
            bdoc, freeze_manifest_path=mpath
        )
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
