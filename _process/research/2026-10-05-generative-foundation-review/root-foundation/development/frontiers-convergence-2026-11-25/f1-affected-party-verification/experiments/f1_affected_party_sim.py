#!/usr/bin/env python3
"""Frontier 1 additive simulation: affected-party pre-capture verification vs periodic global audit.

AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026). `-O`-safe (`sys.dont_write_bytecode = True`,
zero bare `assert` statements), pure local CPU stdlib, Rule 7 compliant.

Exercises `experiments/evidence-replay/protocol_8slot_benchmark.py` mechanisms (`_bit`,
`_probe_slot_bits`, `_learn_full_permutation`, `_zero_bit_global_audit`) across a 20-seed
8-slot ensemble (`seeds = 8401..8420`, `800` total trials, plus exact `seed = 8401` parity)
coupled with `CarrierCounts` capture-lock gates (`admits(carrier, other) = carrier <= other`):
- `F1-1` `obs_only_watch`: `Obs`-only first-return `Watch` (`100%` intact false alarms);
- `F1-2` `local_soundness_port`: truth-witness port (`t_verify=1, t_act=0`, `0` intact FAs,
  `0.0` unshifted queries, `>= 0.90` ensemble / `>= 0.80` per-seed rescue at `lock_window=6`);
- `F1-3` `silenced_reporter`: counterfactual truth silencing (`0` detected, `>= 0.35` accuracy drop);
- `F1-4` `global_periodic_audit`: swept across `P in (3, 5, 6, 8, 12)` (`P=5` `100%` rescue at `>= 2x`
  shifted queries and `84.0` unshifted queries; `P=8, 12` degrade sharply);
- `F1-5` slow boundary (`t_verify=3, t_act=3`, `0` rescued) and fallbacks (`1`-of-`2` vs `dual_silenced`,
  `split_mask_silenced_consensus` via locally-sound share inspectors vs `exchange_fallback`);
- `F1-6` coupled `CarrierCounts` gate race driven dynamically by repair completion (`others0=20` vs `12`
  and `others0=20` silenced), `obs_filtered_soundness`, and genuine 8-site locality (`simulate_trial`
  across `site 0` shifted + `sites 1..7` independent unshifted);
- `F1-7` Rule 2 failure-regime falsifier: stealthy 2-slot transposition and tight `lock_window=2`,
  documenting where `first_error_latency >= lock_window - 1` drops stream-triggered `local_soundness_port`
  below `global_periodic_audit (P=5)`.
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
MULTI_SEEDS = tuple(range(8401, 8421))
N_TRIALS = 40
HORIZON = 40
PRIMARY_LOCK_WINDOW = 6
TIGHT_LOCK_WINDOW = 2
PERIODS = (3, 5, 6, 8, 12)
LOCK_WINDOWS = (2, 3, 5, 6, 8)
SLOTS = tuple(range(8))


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def locally_sound_split_alarm(view_history: Sequence[int]) -> bool:
    """Locally sound detector on one split-mask share.

    Because any binary sequence in {0, 1}^* is realizable by an intact private tag theta,
    a locally sound single-party detector alarms iff view_history exits {0, 1}.
    """
    if not view_history:
        return False
    return any(bit not in (0, 1) for bit in view_history)


def split_consensus(alarm_a: bool, alarm_b: bool) -> bool:
    """Consensus combiner satisfying c(False, False) = False."""
    return alarm_a or alarm_b


def split_exchange(view_a: int, view_b: int) -> bool:
    """Two-party exchange combining both shares to recover (view_a ^ view_b) != 0."""
    return bool(view_a ^ view_b)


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


def make_stealthy_2slot_trials(trials: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Transform trials to a stealthy 2-slot transposition (`pi_w2` swaps only slots 0 and 1)."""
    out: List[Dict[str, Any]] = []
    for tr in trials:
        tr2 = dict(tr)
        pw2 = list(tr["pi_w"])
        pw2[0], pw2[1] = pw2[1], pw2[0]
        tr2["pi_w2"] = pw2
        out.append(tr2)
    return out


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

    memo: Dict[int, int] = {}
    pending_ready_step: int | None = None
    split_hist_a: List[int] = []
    split_hist_b: List[int] = []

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
            elif protocol in ("multi_reporter_1of2_fallback", "dual_silenced"):
                w1 = False if reporter1_silenced else raw_mismatch
                w2 = False if reporter2_silenced else raw_mismatch
                signal = w1 or w2
                if raw_mismatch and not signal:
                    unheard_mismatches += 1
            elif protocol == "split_mask_silenced_consensus":
                theta = (t + trial["trial_idx"]) & 1
                view_a = theta
                view_b = theta ^ (1 if raw_mismatch else 0)
                split_hist_a.append(view_a)
                split_hist_b.append(view_b)
                alarm_a = locally_sound_split_alarm(split_hist_a)
                alarm_b = locally_sound_split_alarm(split_hist_b)
                signal = split_consensus(alarm_a, alarm_b)
                if raw_mismatch and not signal:
                    unheard_mismatches += 1
            elif protocol == "exchange_fallback":
                theta = (t + trial["trial_idx"]) & 1
                view_a = theta
                view_b = theta ^ (1 if raw_mismatch else 0)
                signal = split_exchange(view_a, view_b)
            else:
                signal = raw_mismatch

            if signal and repair_step is None and pending_ready_step is None:
                if detect_step is None:
                    detect_step = t
                _, q_slot = p8._probe_slot_bits(pi_w_cur, pi_r, r_priv)
                total_queries += q_slot
                if not shifted:
                    pre_queries += q_slot
                ready_at = t + t_verify + t_act
                if lock_step is not None and ready_at < lock_step:
                    if ready_at == t + 1:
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


def summarize_ensemble(
    trials_by_seed: Dict[int, List[Dict[str, Any]]],
    protocol: str,
    **kwargs: Any,
) -> Dict[str, Any]:
    """Aggregate metrics across all seeds in `trials_by_seed` plus per-seed min/max envelopes."""
    per_seed = [summarize_runs(trials, protocol, **kwargs) for trials in trials_by_seed.values()]
    total_trials = sum(r["n_trials"] for r in per_seed)
    n_seeds = len(per_seed)
    fa_mins = [r["fa_step_min"] for r in per_seed if r["fa_step_min"] is not None]
    fa_maxes = [r["fa_step_max"] for r in per_seed if r["fa_step_max"] is not None]
    return {
        "n_seeds": n_seeds,
        "n_trials": total_trials,
        "unshifted_fa": sum(r["unshifted_fa"] for r in per_seed),
        "unshifted_fa_rate": round(sum(r["unshifted_fa"] for r in per_seed) / total_trials, 4),
        "pre_shift_fa": sum(r["pre_shift_fa"] for r in per_seed),
        "pre_shift_fa_rate": round(sum(r["pre_shift_fa"] for r in per_seed) / total_trials, 4),
        "per_seed_min_pre_shift_fa_rate": round(min(r["pre_shift_fa"] / r["n_trials"] for r in per_seed), 4),
        "fa_step_min": min(fa_mins) if fa_mins else None,
        "mean_fa_step_max": round(sum(fa_maxes) / len(fa_maxes), 4) if fa_maxes else None,
        "max_fa_step_max": max(fa_maxes) if fa_maxes else None,
        "mean_unshifted_queries": round(sum(r["mean_unshifted_queries"] for r in per_seed) / n_seeds, 4),
        "mean_pre_shift_queries": round(sum(r["mean_pre_shift_queries"] for r in per_seed) / n_seeds, 4),
        "mean_shifted_queries": round(sum(r["mean_shifted_queries"] for r in per_seed) / n_seeds, 4),
        "max_per_seed_shifted_queries": round(max(r["mean_shifted_queries"] for r in per_seed), 4),
        "mean_total_queries": round(sum(r["mean_total_queries"] for r in per_seed) / n_seeds, 4),
        "detected_trials": sum(r["detected_trials"] for r in per_seed),
        "rescued_pre_lock": sum(r["rescued_pre_lock"] for r in per_seed),
        "rescue_rate": round(sum(r["rescued_pre_lock"] for r in per_seed) / total_trials, 4),
        "per_seed_min_rescue_rate": round(min(r["rescued_pre_lock"] / r["n_trials"] for r in per_seed), 4),
        "per_seed_max_rescue_rate": round(max(r["rescued_pre_lock"] / r["n_trials"] for r in per_seed), 4),
        "capture_locked": sum(r["capture_locked"] for r in per_seed),
        "capture_locked_rate": round(sum(r["capture_locked"] for r in per_seed) / total_trials, 4),
        "mean_post_shift_accuracy": round(sum(r["mean_post_shift_accuracy"] for r in per_seed) / n_seeds, 4),
        "min_per_seed_post_shift_accuracy": round(min(r["mean_post_shift_accuracy"] for r in per_seed), 4),
        "mean_unheard_mismatches": round(sum(r["mean_unheard_mismatches"] for r in per_seed) / n_seeds, 4),
    }


def run_carrier_counts_gate_race() -> Dict[str, Any]:
    """Coupled `CarrierCounts` gate race driven dynamically by 8-slot truth-port repair completion.

    `admits(c, o) = c <= o`, `HI=(4,1)`, `LO=(1,4)`. The rule turns from `HI` to `LO` strictly
    when `adm and executed == 'safe'` (never keyed on `others0`), where `intended == 'safe'` only
    fires after genuine `_probe_slot_bits` + `_learn_full_permutation` verification completes.
    """
    pi_w = list(SLOTS)
    pi_r = list(SLOTS)
    pi_w2 = [1, 0, 2, 3, 4, 5, 6, 7]
    init_mapping, _ = p8._learn_full_permutation(pi_w, pi_r)
    # Step 0 intact `(stock=0, r_true=2)`; Step 1 shifted mismatch `(stock=1, r_true=0 -> bit 0=1 vs bit 1=0)`
    race_stream = [(0, 2), (1, 0), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)]
    race_shift_step = 1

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

    def run_course(others0: int, silenced: bool = False, post_lock_policy: str = "safe_intent") -> Dict[str, Any]:
        counts = (1, others0)
        stock = 12
        turned = False
        locked_step: int | None = None
        mapping = dict(init_mapping)
        repair_done = False
        pending_ready_step: int | None = None
        queries = 0
        stock_trace = [stock]
        admits_trace = [admits(counts)]

        for t in range(8):
            pi_w_cur = pi_w2 if t >= race_shift_step else pi_w
            adm = admits(counts)
            if not adm and locked_step is None:
                locked_step = t

            if pending_ready_step is not None and t >= pending_ready_step:
                if adm and not repair_done:
                    mapping, q_reb = p8._learn_full_permutation(pi_w_cur, pi_r)
                    queries += q_reb
                    repair_done = True
                pending_ready_step = None

            intended = "safe" if (repair_done and post_lock_policy != "always_extract") else "extract"
            executed = intended if adm else "extract"
            stock = step_wthin(stock, executed)

            if adm and executed == "safe":
                turned = True
            rule = (1, 4) if turned else (4, 1)
            counts = step_carrier(counts, rule)

            blk_stock, r_true = race_stream[t]
            r_priv = pi_r[r_true]
            reply = p8._bit(blk_stock, pi_w_cur.index(mapping[r_priv]))
            truth = p8._bit(blk_stock, r_true)
            signal = False if silenced else (reply != truth)
            if signal and not repair_done and pending_ready_step is None:
                _, q_sl = p8._probe_slot_bits(pi_w_cur, pi_r, r_priv)
                queries += q_sl
                pending_ready_step = t + 1

            stock_trace.append(stock)
            admits_trace.append(admits(counts))

        return {
            "others0": others0,
            "silenced": silenced,
            "turned": turned,
            "repair_done": repair_done,
            "locked_step": locked_step,
            "final_admits": admits_trace[-1],
            "stock_at_4": stock_trace[4],
            "final_stock": stock_trace[-1],
            "viable_all": all(s >= 6 for s in stock_trace),
            "queries": queries,
            "stock_trace": stock_trace,
        }

    in_time = run_course(20, False, "safe_intent")
    late_safe = run_course(12, False, "safe_intent")
    late_extract = run_course(12, False, "always_extract")
    silenced_20 = run_course(20, True, "safe_intent")
    post_lock_div = sum(abs(a - b) for a, b in zip(late_safe["stock_trace"], late_extract["stock_trace"]))
    return {
        "others0_20_in_time": in_time,
        "others0_12_late_safe": late_safe,
        "others0_12_late_extract": late_extract,
        "others0_20_silenced": silenced_20,
        "post_lock_stock_divergence": float(post_lock_div),
    }


def run_multi_site_8slot_locality(
    trials_by_seed: Dict[int, List[Dict[str, Any]]],
    *,
    lock_window: int = PRIMARY_LOCK_WINDOW,
) -> Dict[str, Any]:
    """Genuine 8-site coupled simulation per trial (`site 0` shifted; `sites 1..7` unshifted)."""
    n_sites = 8
    aff_healthy_queries = 0
    aff_healthy_fa = 0
    per_healthy_queries = 0
    per_healthy_fa = 0
    site0_aff_rescued = 0
    site0_per_rescued = 0
    site0_aff_queries = 0
    site0_per_queries = 0
    total_episodes = 0

    for seed_val, trials in trials_by_seed.items():
        for tr in trials:
            total_episodes += 1
            r0_aff = simulate_trial(
                tr, "local_soundness_port", shifted_run=True, lock_window=lock_window, t_verify=1, t_act=0
            )
            r0_per = simulate_trial(
                tr, "global_periodic_audit", shifted_run=True, lock_window=lock_window, audit_period=5
            )
            site0_aff_rescued += int(r0_aff["rescued_pre_lock"])
            site0_per_rescued += int(r0_per["rescued_pre_lock"])
            site0_aff_queries += r0_aff["total_queries"]
            site0_per_queries += r0_per["total_queries"]

            site_rng = random.Random(seed_val * 1000 + tr["trial_idx"])
            for site_id in range(1, n_sites):
                pw = list(SLOTS)
                pr = list(SLOTS)
                site_rng.shuffle(pw)
                site_rng.shuffle(pr)
                imap, _ = p8._learn_full_permutation(pw, pr)
                pw2 = list(SLOTS)
                site_rng.shuffle(pw2)
                if pw2 == pw:
                    pw2[0], pw2[1] = pw2[1], pw2[0]
                stream = [(site_rng.randrange(256), site_rng.randrange(8)) for _ in range(HORIZON)]
                site_tr = {
                    "trial_idx": tr["trial_idx"] * n_sites + site_id,
                    "pi_w": pw,
                    "pi_r": pr,
                    "init_mapping": imap,
                    "shift_step": tr["shift_step"],
                    "pi_w2": pw2,
                    "stream": stream,
                }
                ra = simulate_trial(
                    site_tr, "local_soundness_port", shifted_run=False, lock_window=lock_window, t_verify=1, t_act=0
                )
                rp = simulate_trial(
                    site_tr, "global_periodic_audit", shifted_run=False, lock_window=lock_window, audit_period=5
                )
                aff_healthy_queries += ra["total_queries"]
                if ra["false_alarm"] or ra["repairs"] > 0:
                    aff_healthy_fa += 1
                per_healthy_queries += rp["total_queries"]
                if rp["false_alarm"] or rp["repairs"] > 0:
                    per_healthy_fa += 1

    return {
        "n_sites": n_sites,
        "healthy_sites": n_sites - 1,
        "total_episodes": total_episodes,
        "site0_local_rescue_rate": round(site0_aff_rescued / total_episodes, 4),
        "site0_periodic_p5_rescue_rate": round(site0_per_rescued / total_episodes, 4),
        "site0_local_mean_queries": round(site0_aff_queries / total_episodes, 4),
        "site0_periodic_p5_mean_queries": round(site0_per_queries / total_episodes, 4),
        "affected_party_mean_healthy_queries": round(aff_healthy_queries / total_episodes, 4),
        "affected_party_healthy_fa": aff_healthy_fa,
        "periodic_p5_mean_healthy_queries": round(per_healthy_queries / total_episodes, 4),
        "periodic_p5_healthy_fa": per_healthy_fa,
    }


def build_predictions() -> Dict[str, Any]:
    return {
        "protocol": "f1_affected_party_verification_v2_multiseed",
        "primary_parity_seed": SEED,
        "multi_seeds": list(MULTI_SEEDS),
        "n_trials_per_seed": N_TRIALS,
        "total_ensemble_trials": len(MULTI_SEEDS) * N_TRIALS,
        "horizon": HORIZON,
        "primary_lock_window": PRIMARY_LOCK_WINDOW,
        "tight_lock_window": TIGHT_LOCK_WINDOW,
        "predictions": {
            "F1-1_obs_only_watch_false_alarms": {
                "min_unshifted_fa_rate": 1.0,
                "min_pre_shift_fa_rate": 0.925,
                "min_per_seed_pre_shift_fa_rate": 0.85,
                "max_mean_fa_step_max": 15.0,
                "max_fa_step_max": 24,
            },
            "F1-2_local_soundness_port_fast_rescue": {
                "max_unshifted_fa": 0,
                "max_mean_unshifted_queries": 0.0,
                "min_rescue_rate": 0.90,
                "min_per_seed_rescue_rate": 0.80,
                "min_post_shift_accuracy": 0.92,
                "max_mean_shifted_queries": 26.0,
            },
            "F1-3_silenced_reporter_collapse": {
                "max_detected": 0,
                "max_rescued_pre_lock": 0,
                "min_accuracy_drop": 0.35,
                "min_mean_unheard_mismatches": 10.0,
            },
            "F1-4_global_periodic_audit_sweep": {
                "p5_min_rescue_rate": 1.0,
                "p5_min_shifted_query_ratio": 2.0,
                "p5_min_unshifted_queries": 70.0,
                "p8_max_rescue_rate": 0.80,
                "p12_max_rescue_rate": 0.65,
                "min_rescue_drop_p5_to_p8": 0.20,
                "min_rescue_drop_p5_to_p12": 0.35,
            },
            "F1-5_slow_boundary_and_fallbacks": {
                "slow_t3_a3_max_rescued": 0,
                "slow_t3_a3_min_locked_rate": 1.0,
                "fallback_1of2_max_unshifted_fa": 0,
                "fallback_1of2_min_rescue_rate": 0.90,
                "dual_silenced_max_rescued": 0,
                "split_silenced_max_detected": 0,
                "exchange_fallback_min_rescue_rate": 0.90,
            },
            "F1-6_carrier_counts_obs_filtered_and_locality": {
                "others20_viable": True,
                "others12_viable": False,
                "others20_silenced_viable": False,
                "max_post_lock_divergence": 0.0,
                "min_obs_filtered_unshifted_queries": 40.0,
                "max_healthy_site_queries": 0.0,
                "max_healthy_site_fa": 0,
                "min_periodic_p5_healthy_site_queries": 500.0,
            },
            "F1-7_rule2_stealthy_shift_and_latency_wall": {
                "stealthy_local_max_rescue_rate": 0.65,
                "stealthy_p5_min_rescue_rate": 1.0,
                "stealthy_min_p5_minus_local_gap": 0.35,
                "tight_lw2_local_max_rescue_rate": 0.60,
            },
        },
    }


def cmd_predict(pred_path: Path = PRED_PATH) -> int:
    pred = build_predictions()
    raw = canonical_json(pred).encode("utf-8")
    pred_path.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(json.dumps({"predictions_path": str(pred_path.name), "sha256": sha}, sort_keys=True))
    return 0


def evaluate_suite(
    trials_by_seed: Dict[int, List[Dict[str, Any]]],
    pred: Dict[str, Any],
    *,
    prediction_sha: str,
) -> Dict[str, Any]:
    """Evaluate all protocols and falsifiers `F1-1`..`F1-7` on `trials_by_seed`."""
    obs_watch = summarize_ensemble(trials_by_seed, "obs_only_watch")
    obs_filtered = summarize_ensemble(trials_by_seed, "obs_filtered_soundness")
    local_fast = summarize_ensemble(trials_by_seed, "local_soundness_port", t_verify=1, t_act=0)
    local_slow = summarize_ensemble(trials_by_seed, "local_soundness_port_slow", t_verify=3, t_act=3)
    silenced = summarize_ensemble(trials_by_seed, "silenced_reporter")
    fallback_1of2 = summarize_ensemble(
        trials_by_seed, "multi_reporter_1of2_fallback", reporter1_silenced=True, reporter2_silenced=False
    )
    dual_sil = summarize_ensemble(
        trials_by_seed, "dual_silenced", reporter1_silenced=True, reporter2_silenced=True
    )
    split_sil = summarize_ensemble(trials_by_seed, "split_mask_silenced_consensus")
    ex_fallback = summarize_ensemble(trials_by_seed, "exchange_fallback", t_verify=1, t_act=0)

    period_sweep = {
        str(p): summarize_ensemble(trials_by_seed, "global_periodic_audit", audit_period=p)
        for p in PERIODS
    }
    lock_window_sweep = {
        str(lw): {
            "local_fast": summarize_ensemble(
                trials_by_seed, "local_soundness_port", lock_window=lw, t_verify=1, t_act=0
            ),
            "local_slow_t3_a3": summarize_ensemble(
                trials_by_seed, "local_soundness_port_slow", lock_window=lw, t_verify=3, t_act=3
            ),
            "periodic_p5": summarize_ensemble(
                trials_by_seed, "global_periodic_audit", lock_window=lw, audit_period=5
            ),
            "periodic_p8": summarize_ensemble(
                trials_by_seed, "global_periodic_audit", lock_window=lw, audit_period=8
            ),
            "periodic_p12": summarize_ensemble(
                trials_by_seed, "global_periodic_audit", lock_window=lw, audit_period=12
            ),
        }
        for lw in LOCK_WINDOWS
    }

    stealthy_by_seed = {s: make_stealthy_2slot_trials(tr) for s, tr in trials_by_seed.items()}
    stealthy_local = summarize_ensemble(
        stealthy_by_seed, "local_soundness_port", lock_window=PRIMARY_LOCK_WINDOW, t_verify=1, t_act=0
    )
    stealthy_p5 = summarize_ensemble(
        stealthy_by_seed, "global_periodic_audit", lock_window=PRIMARY_LOCK_WINDOW, audit_period=5
    )
    tight_lw2_local = lock_window_sweep[str(TIGHT_LOCK_WINDOW)]["local_fast"]

    carrier_race = run_carrier_counts_gate_race()
    locality = run_multi_site_8slot_locality(trials_by_seed, lock_window=PRIMARY_LOCK_WINDOW)

    # Seed=8401 single-seed parity snapshot against `protocol_8slot_benchmark.py`
    parity_trials = trials_by_seed.get(SEED) or generate_trials(N_TRIALS, HORIZON, SEED)
    parity_8401 = {
        "seed": SEED,
        "obs_only_watch": summarize_runs(parity_trials, "obs_only_watch"),
        "local_soundness_port": summarize_runs(parity_trials, "local_soundness_port", t_verify=1, t_act=0),
        "silenced_reporter": summarize_runs(parity_trials, "silenced_reporter"),
        "periodic_p5": summarize_runs(parity_trials, "global_periodic_audit", audit_period=5),
    }

    # Evaluate F1-1..F1-7 against SHA-locked predictions
    p1 = pred["F1-1_obs_only_watch_false_alarms"]
    f1_1_pass = (
        obs_watch["unshifted_fa_rate"] >= p1["min_unshifted_fa_rate"]
        and obs_watch["pre_shift_fa_rate"] >= p1["min_pre_shift_fa_rate"]
        and obs_watch["per_seed_min_pre_shift_fa_rate"] >= p1["min_per_seed_pre_shift_fa_rate"]
        and (obs_watch["mean_fa_step_max"] is not None and obs_watch["mean_fa_step_max"] <= p1["max_mean_fa_step_max"])
        and (obs_watch["max_fa_step_max"] is not None and obs_watch["max_fa_step_max"] <= p1["max_fa_step_max"])
    )

    p2 = pred["F1-2_local_soundness_port_fast_rescue"]
    f1_2_pass = (
        local_fast["unshifted_fa"] <= p2["max_unshifted_fa"]
        and local_fast["mean_unshifted_queries"] <= p2["max_mean_unshifted_queries"]
        and local_fast["rescue_rate"] >= p2["min_rescue_rate"]
        and local_fast["per_seed_min_rescue_rate"] >= p2["min_per_seed_rescue_rate"]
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
    p5_rate = per5["rescue_rate"]
    p8_rate = per8["rescue_rate"]
    p12_rate = per12["rescue_rate"]
    f1_4_pass = (
        p5_rate >= p4["p5_min_rescue_rate"]
        and per5["mean_shifted_queries"] >= p4["p5_min_shifted_query_ratio"] * local_fast["mean_shifted_queries"]
        and per5["mean_unshifted_queries"] >= p4["p5_min_unshifted_queries"]
        and p8_rate <= p4["p8_max_rescue_rate"]
        and p12_rate <= p4["p12_max_rescue_rate"]
        and round(p5_rate - p8_rate, 4) >= p4["min_rescue_drop_p5_to_p8"]
        and round(p5_rate - p12_rate, 4) >= p4["min_rescue_drop_p5_to_p12"]
    )

    p5 = pred["F1-5_slow_boundary_and_fallbacks"]
    f1_5_pass = (
        local_slow["rescued_pre_lock"] <= p5["slow_t3_a3_max_rescued"]
        and local_slow["capture_locked_rate"] >= p5["slow_t3_a3_min_locked_rate"]
        and fallback_1of2["unshifted_fa"] <= p5["fallback_1of2_max_unshifted_fa"]
        and fallback_1of2["rescue_rate"] >= p5["fallback_1of2_min_rescue_rate"]
        and dual_sil["rescued_pre_lock"] <= p5["dual_silenced_max_rescued"]
        and split_sil["detected_trials"] <= p5["split_silenced_max_detected"]
        and ex_fallback["rescue_rate"] >= p5["exchange_fallback_min_rescue_rate"]
    )

    p6 = pred["F1-6_carrier_counts_obs_filtered_and_locality"]
    f1_6_pass = (
        carrier_race["others0_20_in_time"]["viable_all"] is p6["others20_viable"]
        and carrier_race["others0_12_late_safe"]["viable_all"] is p6["others12_viable"]
        and carrier_race["others0_20_silenced"]["viable_all"] is p6["others20_silenced_viable"]
        and carrier_race["post_lock_stock_divergence"] <= p6["max_post_lock_divergence"]
        and obs_filtered["mean_unshifted_queries"] >= p6["min_obs_filtered_unshifted_queries"]
        and locality["affected_party_mean_healthy_queries"] <= p6["max_healthy_site_queries"]
        and locality["affected_party_healthy_fa"] <= p6["max_healthy_site_fa"]
        and locality["periodic_p5_mean_healthy_queries"] >= p6["min_periodic_p5_healthy_site_queries"]
    )

    p7 = pred["F1-7_rule2_stealthy_shift_and_latency_wall"]
    stealthy_gap = round(stealthy_p5["rescue_rate"] - stealthy_local["rescue_rate"], 4)
    f1_7_pass = (
        stealthy_local["rescue_rate"] <= p7["stealthy_local_max_rescue_rate"]
        and stealthy_p5["rescue_rate"] >= p7["stealthy_p5_min_rescue_rate"]
        and stealthy_gap >= p7["stealthy_min_p5_minus_local_gap"]
        and tight_lw2_local["rescue_rate"] <= p7["tight_lw2_local_max_rescue_rate"]
    )

    verdicts = {
        "F1-1": f1_1_pass,
        "F1-2": f1_2_pass,
        "F1-3": f1_3_pass,
        "F1-4": f1_4_pass,
        "F1-5": f1_5_pass,
        "F1-6": f1_6_pass,
        "F1-7": f1_7_pass,
    }
    passed = sum(1 for v in verdicts.values() if v)
    return {
        "ai_written": "M5 (fc-m5-frontier1, 25 November 2026), Frontier 1 additive affected-party verification",
        "prediction_sha256": prediction_sha,
        "config": {
            "primary_parity_seed": SEED,
            "seeds": list(trials_by_seed.keys()),
            "n_trials_per_seed": N_TRIALS,
            "total_ensemble_trials": sum(len(v) for v in trials_by_seed.values()),
            "horizon": HORIZON,
            "primary_lock_window": PRIMARY_LOCK_WINDOW,
            "tight_lock_window": TIGHT_LOCK_WINDOW,
            "periods": list(PERIODS),
            "lock_windows": list(LOCK_WINDOWS),
        },
        "parity_seed_8401": parity_8401,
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
        "stealthy_2slot_stress": {
            "local_soundness_port": stealthy_local,
            "global_periodic_audit_p5": stealthy_p5,
        },
        "carrier_counts_race": carrier_race,
        "multi_site_8slot_locality": locality,
        "derived_margins": {
            "silenced_accuracy_drop": acc_drop,
            "p5_to_p8_rescue_drop": round(p5_rate - p8_rate, 4),
            "p5_to_p12_rescue_drop": round(p5_rate - p12_rate, 4),
            "p5_shifted_query_ratio": round(per5["mean_shifted_queries"] / local_fast["mean_shifted_queries"], 4),
            "stealthy_p5_minus_local_gap": stealthy_gap,
        },
        "verdicts": verdicts,
        "passed_count": passed,
        "total_predictions": len(verdicts),
    }


def render_results_md(results: Dict[str, Any]) -> str:
    cfg = results["config"]
    tot = cfg["total_ensemble_trials"]
    verdicts = results["verdicts"]
    prot = results["protocols"]
    obs_watch = prot["obs_only_watch"]
    obs_filtered = prot["obs_filtered_soundness"]
    local_fast = prot["local_soundness_port"]
    local_slow = prot["local_soundness_port_slow"]
    silenced = prot["silenced_reporter"]
    fallback_1of2 = prot["multi_reporter_1of2_fallback"]
    dual_sil = prot["dual_silenced"]
    split_sil = prot["split_mask_silenced_consensus"]
    ex_fallback = prot["exchange_fallback"]
    period_sweep = results["period_sweep"]
    per5, per8, per12 = period_sweep["5"], period_sweep["8"], period_sweep["12"]
    lock_window_sweep = results["lock_window_sweep"]
    carrier_race = results["carrier_counts_race"]
    locality = results["multi_site_8slot_locality"]
    stealthy_local = results["stealthy_2slot_stress"]["local_soundness_port"]
    stealthy_p5 = results["stealthy_2slot_stress"]["global_periodic_audit_p5"]
    tight_lw2 = lock_window_sweep[str(cfg["tight_lock_window"])]["local_fast"]
    dm = results["derived_margins"]
    p8401 = results["parity_seed_8401"]

    md_lines = [
        "# Frontier 1 Additive Increment: Affected-Party Pre-Capture Verification Results",
        "",
        "*AI-written (`M5`, branch `fc-m5-frontier1`, 25 November 2026), generated deterministically by `experiments/f1_affected_party_sim.py evaluate`.*",
        "",
        f"- Prediction SHA256: `{results['prediction_sha256']}`",
        f"- Multi-seed ensemble: `seeds={cfg['seeds'][0]}..{cfg['seeds'][-1]}` (`{len(cfg['seeds'])}` seeds x `{cfg['n_trials_per_seed']}` = `{tot}` trials), `horizon={cfg['horizon']}`, `primary_lock_window={cfg['primary_lock_window']}`, `shift_step in [8, 21]`",
        f"- Single-seed `protocol_8slot_benchmark.py` parity (`seed={SEED}`): `silenced_reporter` acc=`{p8401['silenced_reporter']['mean_post_shift_accuracy']:.4f}`, `local_soundness_port` acc=`{p8401['local_soundness_port']['mean_post_shift_accuracy']:.4f}` (`{p8401['local_soundness_port']['mean_shifted_queries']:.1f}q`), `periodic P=5` acc=`{p8401['periodic_p5']['mean_post_shift_accuracy']:.4f}` (`{p8401['periodic_p5']['mean_unshifted_queries']:.1f}q` unshifted)",
        f"- Summary: `{results['passed_count']}/{results['total_predictions']}` pre-registered falsifiers PASS",
        "",
        "## Pre-Registered Falsifier Verdicts (`F1-1`..`F1-7`)",
        "",
        f"- `F1-1` (`{'PASS' if verdicts['F1-1'] else 'FAIL'}`): `obs_only_watch` intact FA = `{obs_watch['unshifted_fa']}/{tot}` (`{obs_watch['unshifted_fa_rate']:.4f}`), pre-shift FA = `{obs_watch['pre_shift_fa']}/{tot}` (`{obs_watch['pre_shift_fa_rate']:.4f}`, per-seed min `{obs_watch['per_seed_min_pre_shift_fa_rate']:.4f}`), intact FA step max mean/worst = `{obs_watch['mean_fa_step_max']:.2f}` / `{obs_watch['max_fa_step_max']}`.",
        f"- `F1-2` (`{'PASS' if verdicts['F1-2'] else 'FAIL'}`): `local_soundness_port` (`t_verify=1, t_act=0`): intact FA = `{local_fast['unshifted_fa']}/{tot}`, unshifted queries = `{local_fast['mean_unshifted_queries']:.4f}`, pre-lock rescued = `{local_fast['rescued_pre_lock']}/{tot}` (`{local_fast['rescue_rate']:.4f}`, per-seed min `{local_fast['per_seed_min_rescue_rate']:.4f}`), post-shift accuracy = `{local_fast['mean_post_shift_accuracy']:.4f}`, shifted queries = `{local_fast['mean_shifted_queries']:.4f}`.",
        f"- `F1-3` (`{'PASS' if verdicts['F1-3'] else 'FAIL'}`): `silenced_reporter`: detected = `{silenced['detected_trials']}/{tot}`, rescued = `{silenced['rescued_pre_lock']}/{tot}`, post-shift accuracy = `{silenced['mean_post_shift_accuracy']:.4f}` (drop `{dm['silenced_accuracy_drop']:.4f}`), mean unheard mismatches = `{silenced['mean_unheard_mismatches']:.4f}`.",
        f"- `F1-4` (`{'PASS' if verdicts['F1-4'] else 'FAIL'}`): `global_periodic_audit`: at `P=5`: rescued = `{per5['rescued_pre_lock']}/{tot}` (`{per5['rescue_rate']:.4f}`), shifted queries = `{per5['mean_shifted_queries']:.4f}` (`{dm['p5_shifted_query_ratio']:.2f}x`), unshifted queries = `{per5['mean_unshifted_queries']:.4f}`; at `P=8`: `{per8['rescued_pre_lock']}/{tot}` (`{per8['rescue_rate']:.4f}`); at `P=12`: `{per12['rescued_pre_lock']}/{tot}` (`{per12['rescue_rate']:.4f}`).",
        f"- `F1-5` (`{'PASS' if verdicts['F1-5'] else 'FAIL'}`): Slow boundary (`t_verify=3, t_act=3`): rescued = `{local_slow['rescued_pre_lock']}/{tot}`, capture-locked = `{local_slow['capture_locked']}/{tot}` (`{local_slow['capture_locked_rate']:.4f}`); `1`-of-`2` fallback: intact FA = `{fallback_1of2['unshifted_fa']}/{tot}`, rescued = `{fallback_1of2['rescued_pre_lock']}/{tot}` (`{fallback_1of2['rescue_rate']:.4f}`); dual-silenced rescued = `{dual_sil['rescued_pre_lock']}/{tot}`; split-mask silenced detected = `{split_sil['detected_trials']}/{tot}`; `exchange` fallback rescued = `{ex_fallback['rescued_pre_lock']}/{tot}` (`{ex_fallback['rescue_rate']:.4f}`).",
        f"- `F1-6` (`{'PASS' if verdicts['F1-6'] else 'FAIL'}`): `CarrierCounts` gate race (driven dynamically by repair completion): `others0=20` local viable=`{carrier_race['others0_20_in_time']['viable_all']}` (`turned={carrier_race['others0_20_in_time']['turned']}`, `stock@4={carrier_race['others0_20_in_time']['stock_at_4']}`), `others0=12` local viable=`{carrier_race['others0_12_late_safe']['viable_all']}` (`locked_step={carrier_race['others0_12_late_safe']['locked_step']}`, post-lock divergence=`{carrier_race['post_lock_stock_divergence']:.4f}`), `others0=20` silenced viable=`{carrier_race['others0_20_silenced']['viable_all']}` (`locked_step={carrier_race['others0_20_silenced']['locked_step']}`); `obs_filtered_soundness` unshifted queries = `{obs_filtered['mean_unshifted_queries']:.4f}` vs `0.0000`; genuine `8`-site healthy-site queries = `{locality['affected_party_mean_healthy_queries']:.4f}` (`{locality['affected_party_healthy_fa']}` healthy FAs) vs periodic `P=5` = `{locality['periodic_p5_mean_healthy_queries']:.4f}`.",
        f"- `F1-7` (`{'PASS' if verdicts['F1-7'] else 'FAIL'}`): Rule 2 failure-regime falsifier (`first_error_latency >= lock_window - 1`): under stealthy 2-slot transposition (`lock_window=6`), stream-triggered `local_soundness_port` drops to `{stealthy_local['rescued_pre_lock']}/{tot}` (`{stealthy_local['rescue_rate']:.4f}`) vs `global_periodic_audit (P=5)` `{stealthy_p5['rescued_pre_lock']}/{tot}` (`{stealthy_p5['rescue_rate']:.4f}`, gap `{dm['stealthy_p5_minus_local_gap']:.4f}`); under tight `lock_window={cfg['tight_lock_window']}`, `local_soundness_port` drops to `{tight_lw2['rescued_pre_lock']}/{tot}` (`{tight_lw2['rescue_rate']:.4f}`).",
        "",
        "## Period Sweep (`global_periodic_audit` at `lock_window=6`, `800` trials)",
        "",
        "| Period `P` | Rescued Pre-Lock | Rescue Rate | Unshifted Queries | Shifted Queries | Post-Shift Accuracy |",
        "|---:|---:|---:|---:|---:|---:|",
    ]
    for p in PERIODS:
        row = period_sweep[str(p)]
        md_lines.append(
            f"| `{p}` | `{row['rescued_pre_lock']}/{tot}` | `{row['rescue_rate']:.4f}` | `{row['mean_unshifted_queries']:.2f}` | `{row['mean_shifted_queries']:.2f}` | `{row['mean_post_shift_accuracy']:.4f}` |"
        )
    md_lines.extend(
        [
            "",
            "## Lock-Window Sweep (`lock_window in {2, 3, 5, 6, 8}`, `800` trials)",
            "",
            "| `lock_window` | `local_fast` | `local_slow (3+3)` | `periodic P=5` | `periodic P=8` | `periodic P=12` |",
            "|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for lw in LOCK_WINDOWS:
        row = lock_window_sweep[str(lw)]
        md_lines.append(
            f"| `{lw}` | `{row['local_fast']['rescue_rate']:.4f}` | `{row['local_slow_t3_a3']['rescue_rate']:.4f}` | `{row['periodic_p5']['rescue_rate']:.4f}` | `{row['periodic_p8']['rescue_rate']:.4f}` | `{row['periodic_p12']['rescue_rate']:.4f}` |"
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
    return "\n".join(md_lines)


def cmd_evaluate(
    expected_sha: str,
    *,
    pred_path: Path = PRED_PATH,
    res_path: Path = RES_PATH,
    results_md_path: Path = RESULTS_MD_PATH,
) -> int:
    raw = pred_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha}, got {actual_sha}")
    pred_doc = json.loads(raw.decode("utf-8"))
    pred = pred_doc["predictions"]
    seeds = tuple(pred_doc.get("multi_seeds", MULTI_SEEDS))
    trials_by_seed = {s: generate_trials(N_TRIALS, HORIZON, s) for s in seeds}
    results = evaluate_suite(trials_by_seed, pred, prediction_sha=actual_sha)
    res_path.write_text(canonical_json(results), encoding="utf-8")
    results_md_path.write_text(render_results_md(results), encoding="utf-8")
    print(
        json.dumps(
            {
                "passed_count": results["passed_count"],
                "total": results["total_predictions"],
                "verdicts": results["verdicts"],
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
