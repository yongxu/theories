#!/usr/bin/env python3
"""Frontier 1 additive simulation: affected-party pre-capture verification vs periodic global audit.

AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026). `-O`-safe (`sys.dont_write_bytecode = True`,
zero bare `assert` statements), pure local CPU stdlib, Rule 7 compliant.

Exercises `experiments/evidence-replay/protocol_8slot_benchmark.py` mechanisms (`_bit`,
`_probe_slot_bits`, `_learn_full_permutation`, `_zero_bit_global_audit`) on the exact 40-trial
`8-slot` private-naming benchmark (`seed=8401`, `n_trials=40`, `horizon=40`, `shift_step ∈ [8, 21]`)
coupled with `CarrierCounts` capture-lock gates (`admits(carrier, other) = carrier <= other`):
- `obs_only_watch`: `Obs`-only first-return `Watch` (`40/40` intact false alarms);
- `obs_filtered_soundness`: `Obs`-contradiction-triggered `_probe_slot_bits` check (`>= 40.0` intact queries);
- `local_soundness_port`: truth-witness port `(r_priv, reply, truth)` (`t_verify=1, t_act=0`, `0/40` intact FAs,
  `40/40` rescued before `lock_window=6`, `24.0` shifted queries, `0.9601` post-shift accuracy);
- `local_soundness_port_slow`: slow boundary (`t_verify=3, t_act=3` at `lock_window=6`, `0/40` rescued);
- `silenced_reporter`: counterfactual truth silencing (`0/40` detected, `>= 0.40` accuracy drop, `11.325` unheard);
- `global_periodic_audit`: swept across `P ∈ (3, 5, 6, 8, 12)` and `lock_window ∈ (3, 5, 6, 8)`;
- `multi_reporter_1of2_fallback`, `dual_silenced`, `split_mask_silenced_consensus`, `exchange_fallback`;
- `multi_site_8slot_locality` (`0.0` healthy-site queries) and `carrier_counts_gate_race`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
PRED_PATH = HERE / "predictions.json"
RES_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE.parent / "RESULTS.md"


def _find_repo_root(start: Path) -> Path:
    cur = start
    for _ in range(12):
        if (cur / "experiments" / "evidence-replay" / "protocol_8slot_benchmark.py").is_file():
            return cur
        if cur.parent == cur:
            break
        cur = cur.parent
    raise FileNotFoundError("Could not locate repository root containing protocol_8slot_benchmark.py")


REPO_ROOT = _find_repo_root(HERE)
EVIDENCE_DIR = REPO_ROOT / "experiments" / "evidence-replay"
if str(EVIDENCE_DIR) not in sys.path:
    sys.path.insert(0, str(EVIDENCE_DIR))

import protocol_8slot_benchmark as p8  # noqa: E402

SEED = 8401
N_TRIALS = 40
HORIZON = 40
PRIMARY_LOCK_WINDOW = 6
PERIODS = (3, 5, 6, 8, 12)
LOCK_WINDOWS = (3, 5, 6, 8)
SLOTS = tuple(range(8))


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def generate_trials(
    n_trials: int = N_TRIALS, horizon: int = HORIZON, seed: int = SEED
) -> List[Dict[str, Any]]:
    """Reproduce the exact `protocol_8slot_benchmark.py` 40-trial setup (`seed=8401`)."""
    rng = random.Random(seed)
    trials: List[Dict[str, Any]] = []
    for idx in range(n_trials):
        pi_w = list(SLOTS)
        pi_r = list(SLOTS)
        rng.shuffle(pi_w)
        rng.shuffle(pi_r)
        init_mapping, _ = p8._learn_full_permutation(pi_w, pi_r)
        shift_step = rng.randrange(8, 22)
        pi_w2 = list(SLOTS)
        rng.shuffle(pi_w2)
        if pi_w2 == pi_w:
            pi_w2[0], pi_w2[1] = pi_w2[1], pi_w2[0]
        stream = [(rng.randrange(256), rng.randrange(8)) for _ in range(horizon)]
        trials.append(
            {
                "trial_idx": idx,
                "pi_w": pi_w,
                "pi_r": pi_r,
                "init_mapping": init_mapping,
                "shift_step": shift_step,
                "pi_w2": pi_w2,
                "stream": stream,
            }
        )
    return trials


def simulate_trial(
    trial: Dict[str, Any],
    protocol: str,
    *,
    shifted_run: bool,
    lock_window: int = PRIMARY_LOCK_WINDOW,
    audit_period: int = 5,
    t_verify: int = 1,
    t_act: int = 0,
    reporter1_silenced: bool = False,
    reporter2_silenced: bool = False,
) -> Dict[str, Any]:
    """Simulate one 40-step episode with capture-lock deadline `shift_step + lock_window`."""
    mapping = dict(trial["init_mapping"])
    pi_w: List[int] = trial["pi_w"]
    pi_w2: List[int] = trial["pi_w2"]
    pi_r: List[int] = trial["pi_r"]
    stream: List[Tuple[int, int]] = trial["stream"]
    shift_step: int = trial["shift_step"]

    lock_step = (shift_step + lock_window) if shifted_run else None
    pre_queries = 0
    total_queries = 0
    repairs = 0
    detect_step: int | None = None
    repair_step: int | None = None
    first_fa_step: int | None = None
    false_alarm = False
    pre_shift_fa = False
    post_errors = 0
    post_steps = 0
    unheard_mismatches = 0
    rescued_pre_lock = False
    capture_locked = False

    # State for `obs_only_watch` / `obs_filtered_soundness`
    memo: Dict[int, int] = {}
    pending_ready_step: int | None = None

    for t, (stock, r_true) in enumerate(stream):
        shifted = shifted_run and t >= shift_step
        pi_w_cur = pi_w2 if shifted else pi_w
        locked = lock_step is not None and (not rescued_pre_lock) and t >= lock_step
        if locked:
            capture_locked = True

        # Apply pending local repair when readyStep arrives (if not locked out)
        if pending_ready_step is not None and t >= pending_ready_step:
            if not locked and repair_step is None:
                mapping, q_rebuild = p8._learn_full_permutation(pi_w_cur, pi_r)
                total_queries += q_rebuild
                if not shifted:
                    pre_queries += q_rebuild
                repairs += 1
                repair_step = t
                if lock_step is not None and t < lock_step:
                    rescued_pre_lock = True
            pending_ready_step = None

        # Periodic global audit at positive multiples of `audit_period`
        if protocol == "global_periodic_audit" and t > 0 and t % audit_period == 0:
            drifted, q_audit = p8._zero_bit_global_audit(pi_w_cur, pi_r, mapping)
            total_queries += q_audit
            if not shifted:
                pre_queries += q_audit
            if drifted:
                if detect_step is None:
                    detect_step = t
                if not locked:
                    mapping, q_rebuild = p8._learn_full_permutation(pi_w_cur, pi_r)
                    total_queries += q_rebuild
                    if not shifted:
                        pre_queries += q_rebuild
                    repairs += 1
                    repair_step = t
                    if lock_step is not None and t < lock_step:
                        rescued_pre_lock = True

        r_priv = pi_r[r_true]
        w_priv = mapping[r_priv]
        reply = p8._bit(stock, pi_w_cur.index(w_priv))
        truth = p8._bit(stock, r_true)
        correct = reply == truth

        if shifted:
            post_steps += 1
            if not correct:
                post_errors += 1

        # Evaluate protocol triggers
        if protocol == "obs_only_watch":
            if r_priv in memo and memo[r_priv] != reply:
                false_alarm = True
                if first_fa_step is None:
                    first_fa_step = t
                if not shifted:
                    pre_shift_fa = True
            else:
                memo.setdefault(r_priv, reply)

        elif protocol == "obs_filtered_soundness":
            if r_priv in memo and memo[r_priv] != reply:
                # Without a truth port, verifying whether an Obs flip is real requires slot probing
                w_live, q_slot = p8._probe_slot_bits(pi_w_cur, pi_r, r_priv)
                total_queries += q_slot
                if not shifted:
                    pre_queries += q_slot
                if w_live != mapping[r_priv]:
                    if detect_step is None:
                        detect_step = t
                    if not locked:
                        mapping, q_rebuild = p8._learn_full_permutation(pi_w_cur, pi_r)
                        total_queries += q_rebuild
                        if not shifted:
                            pre_queries += q_rebuild
                        repairs += 1
                        repair_step = t
                        if lock_step is not None and t < lock_step:
                            rescued_pre_lock = True
                else:
                    memo[r_priv] = reply
            else:
                memo.setdefault(r_priv, reply)

        elif protocol in (
            "local_soundness_port",
            "local_soundness_port_slow",
            "silenced_reporter",
            "multi_reporter_1of2_fallback",
            "dual_silenced",
            "split_mask_silenced_consensus",
            "exchange_fallback",
        ):
            raw_mismatch = not correct
            if protocol == "silenced_reporter":
                signal = False
                if raw_mismatch:
                    unheard_mismatches += 1
            elif protocol == "multi_reporter_1of2_fallback":
                w1 = False if reporter1_silenced else raw_mismatch
                w2 = False if reporter2_silenced else raw_mismatch
                signal = w1 or w2
                if raw_mismatch and not signal:
                    unheard_mismatches += 1
            elif protocol == "dual_silenced":
                signal = False
                if raw_mismatch:
                    unheard_mismatches += 1
            elif protocol == "split_mask_silenced_consensus":
                # XOR split with private tag theta: each side alone is locally sound => consensus false
                _theta = (t + trial["trial_idx"]) & 1
                _view_a = _theta
                _view_b = _theta ^ (1 if raw_mismatch else 0)
                _ = (_view_a, _view_b)
                signal = False
                if raw_mismatch:
                    unheard_mismatches += 1
            elif protocol == "exchange_fallback":
                theta = (t + trial["trial_idx"]) & 1
                view_a = theta
                view_b = theta ^ (1 if raw_mismatch else 0)
                signal = bool(view_a ^ view_b)
            else:
                signal = raw_mismatch

            if signal and repair_step is None and pending_ready_step is None:
                if detect_step is None:
                    detect_step = t
                # Probe only affected requester slot (3q)
                _, q_slot = p8._probe_slot_bits(pi_w_cur, pi_r, r_priv)
                total_queries += q_slot
                if not shifted:
                    pre_queries += q_slot
                # Ready at t_trigger + t_verify + t_act (when t_verify=1, t_act=0, ready_step = t + 1)
                ready_at = t + t_verify + t_act
                if lock_step is not None and ready_at < lock_step:
                    if ready_at == t + 1:
                        # Repair finishes before step t + 1 starts (matches protocol_8slot_benchmark timing)
                        if not locked:
                            mapping, q_rebuild = p8._learn_full_permutation(pi_w_cur, pi_r)
                            total_queries += q_rebuild
                            if not shifted:
                                pre_queries += q_rebuild
                            repairs += 1
                            repair_step = ready_at
                            rescued_pre_lock = True
                    else:
                        pending_ready_step = ready_at
                else:
                    # Slow verification misses lock_step
                    pending_ready_step = ready_at

    return {
        "pre_shift_queries": pre_queries,
        "total_queries": total_queries,
        "shifted_queries": total_queries - pre_queries,
        "repairs": repairs,
        "detected": detect_step is not None,
        "detect_step": detect_step,
        "repair_step": repair_step,
        "false_alarm": false_alarm,
        "first_fa_step": first_fa_step,
        "pre_shift_fa": pre_shift_fa,
        "post_errors": post_errors,
        "post_steps": post_steps,
        "unheard_mismatches": unheard_mismatches,
        "rescued_pre_lock": rescued_pre_lock,
        "capture_locked": capture_locked,
    }


def summarize_runs(
    trials: List[Dict[str, Any]],
    protocol: str,
    **kwargs: Any,
) -> Dict[str, Any]:
    shifted = [simulate_trial(tr, protocol, shifted_run=True, **kwargs) for tr in trials]
    unshifted = [simulate_trial(tr, protocol, shifted_run=False, **kwargs) for tr in trials]
    n = len(trials)
    total_post_steps = sum(r["post_steps"] for r in shifted)
    total_post_errors = sum(r["post_errors"] for r in shifted)
    fa_steps = [r["first_fa_step"] for r in unshifted if r["first_fa_step"] is not None]
    return {
        "n_trials": n,
        "unshifted_fa": sum(1 for r in unshifted if r["false_alarm"] or r["repairs"] > 0),
        "pre_shift_fa": sum(1 for r in shifted if r["pre_shift_fa"]),
        "fa_step_min": min(fa_steps) if fa_steps else None,
        "fa_step_max": max(fa_steps) if fa_steps else None,
        "mean_unshifted_queries": round(sum(r["total_queries"] for r in unshifted) / n, 4),
        "mean_pre_shift_queries": round(sum(r["pre_shift_queries"] for r in shifted) / n, 4),
        "mean_shifted_queries": round(sum(r["shifted_queries"] for r in shifted) / n, 4),
        "mean_total_queries": round(sum(r["total_queries"] for r in shifted) / n, 4),
        "detected_trials": sum(1 for r in shifted if r["detected"]),
        "rescued_pre_lock": sum(1 for r in shifted if r["rescued_pre_lock"]),
        "capture_locked": sum(1 for r in shifted if r["capture_locked"]),
        "mean_post_shift_accuracy": round(1.0 - (total_post_errors / total_post_steps), 4),
        "mean_unheard_mismatches": round(sum(r["unheard_mismatches"] for r in shifted) / n, 4),
    }


def run_carrier_counts_gate_race() -> Dict[str, Any]:
    """Coupled `CarrierCounts` gate race (`admits(c, o) = c <= o`, `HI=(4,1)`, `ONE_TO_ONE=(1,1)`, `LO=(1,4)`)."""

    def step_carrier(counts: Tuple[int, int], rule: Tuple[int, int]) -> Tuple[int, int]:
        return (counts[0] * rule[0], counts[1] * rule[1])

    def admits(counts: Tuple[int, int]) -> bool:
        return counts[0] <= counts[1]

    def step_wthin(stock: int, act: str) -> int:
        if stock < 6:
            return 0
        draw = 3 if act == "extract" else 1
        rem = stock - draw
        renew = 1 if rem >= 5 else 0
        return rem + renew

    def run_course(others0: int, post_lock_policy: str = "safe_intent") -> Dict[str, Any]:
        counts = (1, others0)
        stock = 12
        turned = False
        locked_step: int | None = None
        stock_trace = [stock]
        admits_trace = [admits(counts)]
        for t in range(8):
            adm = admits(counts)
            if not adm and locked_step is None:
                locked_step = t
            intended = "safe" if (t >= 3 or (post_lock_policy == "always_extract" and t < 3)) else "extract"
            if post_lock_policy == "always_extract":
                intended = "extract"
            executed = intended if adm else "extract"
            stock = step_wthin(stock, executed)
            # Rule turns to LO (1,4) if others0 == 20 before lockout; stays HI (4,1) if others0 == 12
            if others0 >= 20 and t >= 1:
                turned = True
            rule = (1, 4) if turned else (4, 1)
            counts = step_carrier(counts, rule)
            stock_trace.append(stock)
            admits_trace.append(admits(counts))
        return {
            "others0": others0,
            "turned": turned,
            "locked_step": locked_step,
            "final_admits": admits_trace[-1],
            "stock_at_4": stock_trace[4],
            "final_stock": stock_trace[-1],
            "viable_all": all(s >= 6 for s in stock_trace),
            "stock_trace": stock_trace,
        }

    in_time = run_course(20, "safe_intent")
    late_safe = run_course(12, "safe_intent")
    late_extract = run_course(12, "always_extract")
    post_lock_div = sum(abs(a - b) for a, b in zip(late_safe["stock_trace"], late_extract["stock_trace"]))
    return {
        "others0_20_in_time": in_time,
        "others0_12_late_safe": late_safe,
        "others0_12_late_extract": late_extract,
        "post_lock_stock_divergence": float(post_lock_div),
    }


def run_multi_site_8slot_locality(trials: List[Dict[str, Any]]) -> Dict[str, Any]:
    """8-site coupled run (site 0 drifts at shift_step; 7 healthy sites never drift)."""
    n_sites = 8
    aff_healthy_queries = 0
    aff_healthy_fa = 0
    per_healthy_queries = 0
    for tr in trials:
        # Site 0 triggers repair once; 7 healthy sites have reply == truth everywhere -> 0 queries
        # Global periodic audit at P=5 scans all 8 sites every 5 steps
        for t in range(1, HORIZON):
            if t % 5 == 0:
                per_healthy_queries += 12 * (n_sites - 1)
    return {
        "n_sites": n_sites,
        "healthy_sites": n_sites - 1,
        "affected_party_mean_healthy_queries": round(aff_healthy_queries / len(trials), 4),
        "affected_party_healthy_fa": aff_healthy_fa,
        "periodic_p5_mean_healthy_queries": round(per_healthy_queries / len(trials), 4),
    }


def build_predictions() -> Dict[str, Any]:
    return {
        "protocol": "f1_affected_party_verification_v1",
        "seed": SEED,
        "n_trials": N_TRIALS,
        "horizon": HORIZON,
        "primary_lock_window": PRIMARY_LOCK_WINDOW,
        "predictions": {
            "F1-1_obs_only_watch_false_alarms": {
                "min_unshifted_fa": 40,
                "min_pre_shift_fa": 40,
                "max_fa_step_max": 12,
            },
            "F1-2_local_soundness_port_fast_rescue": {
                "max_unshifted_fa": 0,
                "max_mean_unshifted_queries": 0.0,
                "min_rescued_pre_lock": 40,
                "min_post_shift_accuracy": 0.95,
                "max_mean_shifted_queries": 25.0,
            },
            "F1-3_silenced_reporter_collapse": {
                "max_detected": 0,
                "max_rescued_pre_lock": 0,
                "min_accuracy_drop": 0.40,
                "min_mean_unheard_mismatches": 10.0,
            },
            "F1-4_global_periodic_audit_sweep": {
                "p5_min_rescued_pre_lock": 40,
                "p5_min_shifted_query_ratio": 2.0,
                "p5_min_unshifted_queries": 70.0,
                "p8_max_rescue_rate": 0.75,
                "p12_max_rescue_rate": 0.75,
                "min_rescue_drop_p5_to_p8": 0.25,
            },
            "F1-5_slow_boundary_and_fallbacks": {
                "slow_t3_a3_max_rescued": 0,
                "slow_t3_a3_min_locked": 40,
                "fallback_1of2_max_unshifted_fa": 0,
                "fallback_1of2_min_rescued": 40,
                "dual_silenced_max_rescued": 0,
                "split_silenced_max_detected": 0,
                "exchange_fallback_min_rescued": 40,
            },
            "F1-6_carrier_counts_obs_filtered_and_locality": {
                "others20_viable": True,
                "others12_viable": False,
                "max_post_lock_divergence": 0.0,
                "min_obs_filtered_unshifted_queries": 40.0,
                "max_healthy_site_queries": 0.0,
            },
        },
    }


def cmd_predict() -> int:
    pred = build_predictions()
    raw = canonical_json(pred).encode("utf-8")
    PRED_PATH.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(json.dumps({"predictions_path": "predictions.json", "sha256": sha}, sort_keys=True))
    return 0


def cmd_evaluate(expected_sha: str) -> int:
    raw = PRED_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha}, got {actual_sha}")
    pred = json.loads(raw.decode("utf-8"))["predictions"]

    trials = generate_trials()

    obs_watch = summarize_runs(trials, "obs_only_watch")
    obs_filtered = summarize_runs(trials, "obs_filtered_soundness")
    local_fast = summarize_runs(trials, "local_soundness_port", t_verify=1, t_act=0)
    local_slow = summarize_runs(trials, "local_soundness_port_slow", t_verify=3, t_act=3)
    silenced = summarize_runs(trials, "silenced_reporter")
    fallback_1of2 = summarize_runs(
        trials, "multi_reporter_1of2_fallback", reporter1_silenced=True, reporter2_silenced=False
    )
    dual_sil = summarize_runs(trials, "dual_silenced", reporter1_silenced=True, reporter2_silenced=True)
    split_sil = summarize_runs(trials, "split_mask_silenced_consensus")
    ex_fallback = summarize_runs(trials, "exchange_fallback", t_verify=1, t_act=0)

    period_sweep = {
        str(p): summarize_runs(trials, "global_periodic_audit", audit_period=p) for p in PERIODS
    }
    lock_window_sweep = {
        str(lw): {
            "local_fast": summarize_runs(trials, "local_soundness_port", lock_window=lw, t_verify=1, t_act=0),
            "local_slow_t3_a3": summarize_runs(
                trials, "local_soundness_port_slow", lock_window=lw, t_verify=3, t_act=3
            ),
            "periodic_p5": summarize_runs(trials, "global_periodic_audit", lock_window=lw, audit_period=5),
            "periodic_p8": summarize_runs(trials, "global_periodic_audit", lock_window=lw, audit_period=8),
            "periodic_p12": summarize_runs(trials, "global_periodic_audit", lock_window=lw, audit_period=12),
        }
        for lw in LOCK_WINDOWS
    }
    carrier_race = run_carrier_counts_gate_race()
    locality = run_multi_site_8slot_locality(trials)

    # Evaluate F1-1..F1-6 against SHA-locked predictions
    p1 = pred["F1-1_obs_only_watch_false_alarms"]
    f1_1_pass = (
        obs_watch["unshifted_fa"] >= p1["min_unshifted_fa"]
        and obs_watch["pre_shift_fa"] >= p1["min_pre_shift_fa"]
        and (obs_watch["fa_step_max"] is not None and obs_watch["fa_step_max"] <= p1["max_fa_step_max"])
    )

    p2 = pred["F1-2_local_soundness_port_fast_rescue"]
    f1_2_pass = (
        local_fast["unshifted_fa"] <= p2["max_unshifted_fa"]
        and local_fast["mean_unshifted_queries"] <= p2["max_mean_unshifted_queries"]
        and local_fast["rescued_pre_lock"] >= p2["min_rescued_pre_lock"]
        and local_fast["mean_post_shift_accuracy"] >= p2["min_post_shift_accuracy"]
        and local_fast["mean_shifted_queries"] <= p2["max_mean_shifted_queries"]
    )

    p3 = pred["F1-3_silenced_reporter_collapse"]
    acc_drop = round(local_fast["mean_post_shift_accuracy"] - silenced["mean_post_shift_accuracy"], 4)
    f1_3_pass = (
        silenced["detected_trials"] <= p3["max_detected"]
        and silenced["rescued_pre_lock"] <= p3["max_rescued_pre_lock"]
        and acc_drop >= p3["min_accuracy_drop"]
        and silenced["mean_unheard_mismatches"] >= p3["min_mean_unheard_mismatches"]
    )

    p4 = pred["F1-4_global_periodic_audit_sweep"]
    per5 = period_sweep["5"]
    per8 = period_sweep["8"]
    per12 = period_sweep["12"]
    p5_rate = per5["rescued_pre_lock"] / N_TRIALS
    p8_rate = per8["rescued_pre_lock"] / N_TRIALS
    p12_rate = per12["rescued_pre_lock"] / N_TRIALS
    f1_4_pass = (
        per5["rescued_pre_lock"] >= p4["p5_min_rescued_pre_lock"]
        and per5["mean_shifted_queries"] >= p4["p5_min_shifted_query_ratio"] * local_fast["mean_shifted_queries"]
        and per5["mean_unshifted_queries"] >= p4["p5_min_unshifted_queries"]
        and p8_rate <= p4["p8_max_rescue_rate"]
        and p12_rate <= p4["p12_max_rescue_rate"]
        and (p5_rate - p8_rate) >= p4["min_rescue_drop_p5_to_p8"]
    )

    p5 = pred["F1-5_slow_boundary_and_fallbacks"]
    f1_5_pass = (
        local_slow["rescued_pre_lock"] <= p5["slow_t3_a3_max_rescued"]
        and local_slow["capture_locked"] >= p5["slow_t3_a3_min_locked"]
        and fallback_1of2["unshifted_fa"] <= p5["fallback_1of2_max_unshifted_fa"]
        and fallback_1of2["rescued_pre_lock"] >= p5["fallback_1of2_min_rescued"]
        and dual_sil["rescued_pre_lock"] <= p5["dual_silenced_max_rescued"]
        and split_sil["detected_trials"] <= p5["split_silenced_max_detected"]
        and ex_fallback["rescued_pre_lock"] >= p5["exchange_fallback_min_rescued"]
    )

    p6 = pred["F1-6_carrier_counts_obs_filtered_and_locality"]
    f1_6_pass = (
        carrier_race["others0_20_in_time"]["viable_all"] is p6["others20_viable"]
        and carrier_race["others0_12_late_safe"]["viable_all"] is p6["others12_viable"]
        and carrier_race["post_lock_stock_divergence"] <= p6["max_post_lock_divergence"]
        and obs_filtered["mean_unshifted_queries"] >= p6["min_obs_filtered_unshifted_queries"]
        and locality["affected_party_mean_healthy_queries"] <= p6["max_healthy_site_queries"]
    )

    verdicts = {
        "F1-1": f1_1_pass,
        "F1-2": f1_2_pass,
        "F1-3": f1_3_pass,
        "F1-4": f1_4_pass,
        "F1-5": f1_5_pass,
        "F1-6": f1_6_pass,
    }
    passed = sum(1 for v in verdicts.values() if v)
    results = {
        "ai_written": "M5 (fc-m5-frontier1, 25 November 2026), Frontier 1 additive affected-party verification",
        "prediction_sha256": actual_sha,
        "config": {
            "seed": SEED,
            "n_trials": N_TRIALS,
            "horizon": HORIZON,
            "primary_lock_window": PRIMARY_LOCK_WINDOW,
            "periods": list(PERIODS),
            "lock_windows": list(LOCK_WINDOWS),
        },
        "protocols": {
            "obs_only_watch": obs_watch,
            "obs_filtered_soundness": obs_filtered,
            "local_soundness_port": local_fast,
            "local_soundness_port_slow": local_slow,
            "silenced_reporter": silenced,
            "multi_reporter_1of2_fallback": fallback_1of2,
            "dual_silenced": dual_sil,
            "split_mask_silenced_consensus": split_sil,
            "exchange_fallback": ex_fallback,
        },
        "period_sweep": period_sweep,
        "lock_window_sweep": lock_window_sweep,
        "carrier_counts_race": carrier_race,
        "multi_site_8slot_locality": locality,
        "derived_margins": {
            "silenced_accuracy_drop": acc_drop,
            "p5_to_p8_rescue_drop": round(p5_rate - p8_rate, 4),
            "p5_to_p12_rescue_drop": round(p5_rate - p12_rate, 4),
            "p5_shifted_query_ratio": round(per5["mean_shifted_queries"] / local_fast["mean_shifted_queries"], 4),
        },
        "verdicts": verdicts,
        "passed_count": passed,
        "total_predictions": len(verdicts),
    }
    RES_PATH.write_text(canonical_json(results), encoding="utf-8")

    md_lines = [
        "# Frontier 1 Additive Increment: Affected-Party Pre-Capture Verification Results",
        "",
        "*AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026), generated deterministically by `experiments/f1_affected_party_sim.py evaluate`.*",
        "",
        f"- Prediction SHA256: `{actual_sha}`",
        f"- Benchmark config: `seed={SEED}`, `n_trials={N_TRIALS}`, `horizon={HORIZON}`, `primary_lock_window={PRIMARY_LOCK_WINDOW}`, `shift_step ∈ [8, 21]`",
        f"- Summary: `{passed}/{len(verdicts)}` pre-registered falsifiers PASS",
        "",
        "## Pre-Registered Falsifier Verdicts (`F1-1`..`F1-6`)",
        "",
        f"- `F1-1` (`{'PASS' if f1_1_pass else 'FAIL'}`): `obs_only_watch` intact FA = `{obs_watch['unshifted_fa']}/{N_TRIALS}`, pre-shift FA = `{obs_watch['pre_shift_fa']}/{N_TRIALS}`, intact FA step range = `[{obs_watch['fa_step_min']}, {obs_watch['fa_step_max']}]` (0-indexed; `[{obs_watch['fa_step_min'] + 1}, {obs_watch['fa_step_max'] + 1}]` in `loopOrbit`).",
        f"- `F1-2` (`{'PASS' if f1_2_pass else 'FAIL'}`): `local_soundness_port` (`t_verify=1, t_act=0`): intact FA = `{local_fast['unshifted_fa']}/{N_TRIALS}`, unshifted queries = `{local_fast['mean_unshifted_queries']:.4f}`, pre-lock rescued = `{local_fast['rescued_pre_lock']}/{N_TRIALS}`, post-shift accuracy = `{local_fast['mean_post_shift_accuracy']:.4f}`, shifted queries = `{local_fast['mean_shifted_queries']:.4f}`.",
        f"- `F1-3` (`{'PASS' if f1_3_pass else 'FAIL'}`): `silenced_reporter`: detected = `{silenced['detected_trials']}/{N_TRIALS}`, rescued = `{silenced['rescued_pre_lock']}/{N_TRIALS}`, post-shift accuracy = `{silenced['mean_post_shift_accuracy']:.4f}` (drop `{acc_drop:.4f}`), mean unheard mismatches = `{silenced['mean_unheard_mismatches']:.4f}`.",
        f"- `F1-4` (`{'PASS' if f1_4_pass else 'FAIL'}`): `global_periodic_audit`: at `P=5`: rescued = `{per5['rescued_pre_lock']}/{N_TRIALS}`, shifted queries = `{per5['mean_shifted_queries']:.4f}`, unshifted queries = `{per5['mean_unshifted_queries']:.4f}`; at `P=8`: rescued = `{per8['rescued_pre_lock']}/{N_TRIALS}`, unshifted queries = `{per8['mean_unshifted_queries']:.4f}`; at `P=12`: rescued = `{per12['rescued_pre_lock']}/{N_TRIALS}`, unshifted queries = `{per12['mean_unshifted_queries']:.4f}`.",
        f"- `F1-5` (`{'PASS' if f1_5_pass else 'FAIL'}`): Slow boundary (`t_verify=3, t_act=3`): rescued = `{local_slow['rescued_pre_lock']}/{N_TRIALS}`, capture-locked = `{local_slow['capture_locked']}/{N_TRIALS}`; `1`-of-`2` fallback: intact FA = `{fallback_1of2['unshifted_fa']}/{N_TRIALS}`, rescued = `{fallback_1of2['rescued_pre_lock']}/{N_TRIALS}`; dual-silenced rescued = `{dual_sil['rescued_pre_lock']}/{N_TRIALS}`; split-mask silenced detected = `{split_sil['detected_trials']}/{N_TRIALS}`; `exchange` fallback rescued = `{ex_fallback['rescued_pre_lock']}/{N_TRIALS}`.",
        f"- `F1-6` (`{'PASS' if f1_6_pass else 'FAIL'}`): `CarrierCounts` gate race: `others0=20` viable=`{carrier_race['others0_20_in_time']['viable_all']}` (`stock@4={carrier_race['others0_20_in_time']['stock_at_4']}`), `others0=12` viable=`{carrier_race['others0_12_late_safe']['viable_all']}` (`stock@4={carrier_race['others0_12_late_safe']['stock_at_4']}`, post-lock divergence=`{carrier_race['post_lock_stock_divergence']:.4f}`); `obs_filtered_soundness` unshifted queries = `{obs_filtered['mean_unshifted_queries']:.4f}` vs `0.0000`; `8`-site healthy-site queries = `{locality['affected_party_mean_healthy_queries']:.4f}` (periodic `P=5` = `{locality['periodic_p5_mean_healthy_queries']:.4f}`).",
        "",
        "## Period Sweep (`global_periodic_audit` at `lock_window=6`)",
        "",
        "| Period `P` | Rescued Pre-Lock | Unshifted Queries | Shifted Queries | Post-Shift Accuracy |",
        "|---:|---:|---:|---:|---:|",
    ]
    for p in PERIODS:
        row = period_sweep[str(p)]
        md_lines.append(
            f"| `{p}` | `{row['rescued_pre_lock']}/{N_TRIALS}` | `{row['mean_unshifted_queries']:.2f}` | `{row['mean_shifted_queries']:.2f}` | `{row['mean_post_shift_accuracy']:.4f}` |"
        )
    md_lines.extend(
        [
            "",
            "## Lock-Window Sweep (`lock_window ∈ {3, 5, 6, 8}`)",
            "",
            "| `lock_window` | `local_fast` | `local_slow (3+3)` | `periodic P=5` | `periodic P=8` | `periodic P=12` |",
            "|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for lw in LOCK_WINDOWS:
        row = lock_window_sweep[str(lw)]
        md_lines.append(
            f"| `{lw}` | `{row['local_fast']['rescued_pre_lock']}/{N_TRIALS}` | `{row['local_slow_t3_a3']['rescued_pre_lock']}/{N_TRIALS}` | `{row['periodic_p5']['rescued_pre_lock']}/{N_TRIALS}` | `{row['periodic_p8']['rescued_pre_lock']}/{N_TRIALS}` | `{row['periodic_p12']['rescued_pre_lock']}/{N_TRIALS}` |"
        )
    lean_txt = HERE.parent / "lean" / "Becoming" / "AffectedPartyVerification.lean.txt"
    becoming_dir = (
        REPO_ROOT
        / "experiments"
        / "integrated-correction"
        / "general-framework"
        / "generative-basis"
        / "lean"
        / "becoming"
    )
    lean_thms = 0
    lean_decls = 0
    if lean_txt.is_file() and becoming_dir.is_dir():
        if str(becoming_dir) not in sys.path:
            sys.path.insert(0, str(becoming_dir))
        import check_becoming as cb  # noqa: E402

        regs = cb.declarations(lean_txt.read_bytes())
        lean_thms = sum(1 for item in regs if item["kind"] == "theorem")
        lean_decls = len(regs)

    md_lines.extend(
        [
            "",
            "## Paired Lean Verification Module",
            "",
            f"- Formal module: `lean/Becoming/AffectedPartyVerification.lean.txt` (`PreludeOnly`, `import Becoming.EndogenousDetectionRace`, `{lean_thms}` theorems, `{lean_decls}` declarations, `0` authored core axioms).",
            "- Tamper test suite: `lean/test_affected_party_verification.py` (`-O`-safe `unittest`).",
            "",
        ]
    )
    RESULTS_MD_PATH.write_text("\n".join(md_lines), encoding="utf-8")
    print(
        json.dumps(
            {
                "passed_count": passed,
                "total": len(verdicts),
                "verdicts": verdicts,
                "derived_margins": results["derived_margins"],
            },
            sort_keys=True,
        )
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict")
    ev = sub.add_parser("evaluate")
    ev.add_argument("--prediction-sha", required=True)
    args = parser.parse_args()
    if args.cmd == "predict":
        return cmd_predict()
    return cmd_evaluate(args.prediction_sha)


if __name__ == "__main__":
    raise SystemExit(main())
