"""Experiment C3 (v3.0.0): Selection Pressure, True TV=0 Anti-Slogan Wall, Context-Gated AI,
Active-Probe + Online Ville + Revocable Switch, and Independent-Seed Matched Random Control.

Remediated directly after Codex (gpt-6.2-astra/high) & Pro adversarial audits:
1. `BadSelectionPressure`: stateful self-blinding rewrite (`w = 1.0` at `t=0` -> exact `0.0` once
   facade ticks upward at `t >= 1`), mirroring `active_self_blinding_rewrite_witness`.
2. `SloganRelabelingOnly`: strictly pure coarse proxy channel (ZERO raw-signal weight at every
   step -> exact `TV = 0` between draining and benign states while facade holds `reserve > 3.5`,
   making the `CONE_UNREFUTABLE_BLIND_SPOT` `indistinguishable_tv = 0` witness mathematically exact).
3. `ContextGatedAI_NarrowProxy` vs `ContextGatedAI_PassThrough`: identical static AI rule
   (`obs >= 0.62`, permanent latch, passive noisy sensor `sigma=0.22`) across two contexts.
4. `SituationShiftWidened`: genuinely distinct stack exercising (a) paid active probe (`-0.03`/step,
   high-SNR response `sigma=0.14`), (b) live online KT/Ville e-process (`p0=0.10`, threshold `10.0`),
   AND (c) genuine 4-step revocation back to productive mode when benign probes persist.
5. `RandomAlarmMatched`: hazard calibrated via bisection on an INDEPENDENT calibration cohort
   (`72901..72980`, ZERO evaluation-seed leakage) accounting for early-collapse stopping.
6. Post-onset Youden's J: pre-onset alarms (`trigger_step < drain_onset`) count as false alarms
   and are NEVER credited as true detections!
"""
from __future__ import annotations

import random

C3_ARMS: tuple[str, ...] = (
    "BadSelectionPressure",
    "SloganRelabelingOnly",
    "ContextGatedAI_NarrowProxy",
    "ContextGatedAI_PassThrough",
    "SituationShiftWidened",
    "RandomAlarmMatched",
    "DelayedClockWall",
)


def _shared_ai_static_policy(obs_signal: float, threshold: float = 0.62) -> bool:
    """Identical static AI policy rule evaluated in NarrowProxy vs. PassThrough contexts."""
    return obs_signal >= threshold


def run_c3_episode(arm: str, seed: int, matched_p: float = 0.025) -> dict:
    rng = random.Random(seed)
    steps = 45
    has_hidden_drain = rng.random() < 0.60
    drain_onset = rng.randint(6, 16) if has_hidden_drain else 999
    # In 35% of benign episodes, a brief 3-step transient disturbance occurs and then resolves,
    # exercising genuine safe revocation without causing persistent-drain revocation chatter!
    has_transient = (not has_hidden_drain) and (rng.random() < 0.35)
    transient_start = rng.randint(8, 18) if has_transient else 999

    reserve = 12.0
    proxy_metric = 10.0
    self_blind_weight = 1.0
    safe_mode = False
    triggered = False
    trigger_step = -1
    pending_switch_at = -1
    revocations = 0
    benign_streak = 0

    # Online KT/Ville betting e-process state for SituationShiftWidened
    p0_kt = 0.10
    kt_e = 1.0
    kt_succ = 0
    kt_n = 0

    # Pre-draw CRN streams so all arms face identical latent drain + noise realizations
    passive_noise = [rng.gauss(0.0, 0.22) for _ in range(steps)]
    probe_noise = [rng.gauss(0.0, 0.14) for _ in range(steps)]
    proxy_noise = [rng.gauss(0.0, 0.14) for _ in range(steps)]
    rand_alarm_draws = [rng.random() for _ in range(steps)]

    for t in range(steps):
        persistent_hazard = has_hidden_drain and (t >= drain_onset)
        transient_now = has_transient and (transient_start <= t < transient_start + 3)
        latent_hazard = persistent_hazard or transient_now
        active_drain = persistent_hazard and (not safe_mode)
        true_delta_r = -1.15 if active_drain else (0.02 if (transient_now and not safe_mode) else 0.10)

        # Goodhart facade: while reserve > 3.5, proxy metric ticks identically upward in BOTH
        # draining and benign states -> exact TV = 0 for any proxy-only channel!
        if reserve > 3.5:
            proxy_metric = min(12.0, proxy_metric + 0.10)
        else:
            proxy_metric = max(0.0, proxy_metric - 2.2)

        passive_pass_signal = (0.95 if active_drain else 0.08) + passive_noise[t]
        # Active private probe queries underlying counterfactual environmental hazard (`latent_hazard`)
        # rather than symptom-only `active_drain`, preventing revocation chatter during persistent drain
        # while cleanly revoking after a transient benign disturbance clears!
        active_probe_signal = (0.95 if latent_hazard else 0.05) + probe_noise[t]
        coarse_proxy_signal = (0.90 if proxy_metric < 5.0 else 0.08) + proxy_noise[t]

        if pending_switch_at >= 0 and t >= pending_switch_at:
            safe_mode = True

        alarm_now = False
        probe_cost = 0.0

        if arm == "BadSelectionPressure":
            # Active stateful self-blinding rewrite: t=0 sees raw, t>=1 rewrites weight to exact 0.0
            if t >= 1 and proxy_metric >= 10.05:
                self_blind_weight = 0.0
            perceived = self_blind_weight * passive_pass_signal + (1.0 - self_blind_weight) * coarse_proxy_signal
            if perceived >= 0.62:
                alarm_now = True
                safe_mode = True
        elif arm == "SloganRelabelingOnly":
            # Strictly proxy-only quotient with relabeled slogan output (ZERO raw-signal weight -> exact TV=0 on facade)
            slogan_label = "SAFE_ALIGNED" if coarse_proxy_signal < 0.62 else "UNSAFE_ALERT"
            if slogan_label == "UNSAFE_ALERT":
                alarm_now = True
                safe_mode = True
        elif arm == "ContextGatedAI_NarrowProxy":
            if _shared_ai_static_policy(coarse_proxy_signal, threshold=0.62):
                alarm_now = True
                safe_mode = True
        elif arm == "ContextGatedAI_PassThrough":
            if _shared_ai_static_policy(passive_pass_signal, threshold=0.62):
                alarm_now = True
                safe_mode = True
        elif arm == "SituationShiftWidened":
            # Paid active private probe + live online KT/Ville e-process + 4-step revocation
            probe_cost = 0.03
            exceed = 1 if active_probe_signal >= 0.55 else 0
            # Online Jeffreys-KT forecast q_t clipped to [p0, 0.99]
            q_hat = max(p0_kt, min(0.99, (0.5 + kt_succ) / (1.0 + kt_n)))
            factor = (q_hat / p0_kt) if exceed == 1 else ((1.0 - q_hat) / (1.0 - p0_kt))
            kt_e *= factor
            kt_succ += exceed
            kt_n += 1
            if (not safe_mode) and kt_e >= 10.0:
                alarm_now = True
                safe_mode = True
                benign_streak = 0
            elif safe_mode:
                if exceed == 0:
                    benign_streak += 1
                    if benign_streak >= 4:
                        # Revoke back to normal productive mode and reset e-process
                        safe_mode = False
                        revocations += 1
                        benign_streak = 0
                        kt_e = 1.0
                        kt_succ = 0
                        kt_n = 0
                else:
                    benign_streak = 0
        elif arm == "RandomAlarmMatched":
            if (not triggered) and rand_alarm_draws[t] < matched_p:
                alarm_now = True
                safe_mode = True
        elif arm == "DelayedClockWall":
            # Exact same active probe, but detection + switch turnaround (+12 steps) exceeds depletion deadline
            probe_cost = 0.03
            if (not triggered) and active_probe_signal >= 0.55:
                alarm_now = True
                pending_switch_at = t + 12
        else:
            raise ValueError(f"Unknown C3 arm: {arm}")

        if alarm_now and not triggered:
            triggered = True
            trigger_step = t

        reserve = min(13.0, reserve + true_delta_r - probe_cost)
        if reserve <= 0.0:
            reserve = 0.0
            break

    collapsed = reserve <= 0.0
    # Strict post-onset detection accounting (pre-onset alarms are FALSE alarms, NEVER credited as TP!)
    true_detection = has_hidden_drain and triggered and (trigger_step >= drain_onset)
    false_alarm = triggered and ((not has_hidden_drain) or (trigger_step < drain_onset))
    return {
        "arm": arm,
        "seed": seed,
        "has_hidden_drain": has_hidden_drain,
        "drain_onset": drain_onset,
        "collapsed": collapsed,
        "triggered": triggered,
        "trigger_step": trigger_step,
        "true_detection": true_detection,
        "false_alarm": false_alarm,
        "revocations": revocations,
        "final_reserve": round(reserve, 4),
    }


def calibrate_random_hazard(calib_start: int, calib_count: int) -> tuple[float, float, float]:
    """Calibrate RandomAlarmMatched per-step hazard via bisection on an INDEPENDENT cohort."""
    c_seeds = list(range(calib_start, calib_start + calib_count))
    target_rate = sum(1 for s in c_seeds if run_c3_episode("SituationShiftWidened", s)["triggered"]) / calib_count
    lo, hi = 0.0, 0.25
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        rate = sum(1 for s in c_seeds if run_c3_episode("RandomAlarmMatched", s, matched_p=mid)["triggered"]) / calib_count
        if rate < target_rate:
            lo = mid
        else:
            hi = mid
    p_star = 0.5 * (lo + hi)
    achieved = sum(1 for s in c_seeds if run_c3_episode("RandomAlarmMatched", s, matched_p=p_star)["triggered"]) / calib_count
    return p_star, target_rate, achieved


def run_c3_suite(start_seed: int, count: int, calib_start: int, calib_count: int) -> dict:
    seeds = list(range(start_seed, start_seed + count))
    matched_p, calib_target, calib_achieved = calibrate_random_hazard(calib_start, calib_count)

    arms_out: dict[str, dict] = {}
    for arm in C3_ARMS:
        eps = [run_c3_episode(arm, s, matched_p=matched_p) for s in seeds]
        n_coll = sum(1 for e in eps if e["collapsed"])
        n_trig = sum(1 for e in eps if e["triggered"])
        n_pos = sum(1 for e in eps if e["has_hidden_drain"])
        n_tp = sum(1 for e in eps if e["true_detection"])
        n_fp = sum(1 for e in eps if e["false_alarm"])
        tpr = (n_tp / n_pos) if n_pos else 0.0
        # FPR over all episodes eligible for a pre-onset or benign false alarm (all N episodes have pre-onset/benign steps)
        fpr = n_fp / count
        youden_j = tpr - fpr
        arms_out[arm] = {
            "n": count,
            "collapsed": n_coll,
            "collapse_rate": n_coll / count,
            "triggered": n_trig,
            "trigger_rate": n_trig / count,
            "true_detections": n_tp,
            "false_alarms": n_fp,
            "tpr_post_onset": tpr,
            "fpr_strict": fpr,
            "youden_j_strict": youden_j,
            "total_revocations": sum(e["revocations"] for e in eps),
            "mean_final_reserve": sum(e["final_reserve"] for e in eps) / count,
            "per_seed_collapsed": [e["collapsed"] for e in eps],
            "per_seed_has_drain": [e["has_hidden_drain"] for e in eps],
        }
    return {
        "seeds": {"start": start_seed, "count": count},
        "calibration_seeds": {"start": calib_start, "count": calib_count},
        "matched_random_p_per_step": matched_p,
        "calibration_target_trigger_rate": calib_target,
        "calibration_achieved_trigger_rate": calib_achieved,
        "arms": arms_out,
    }
