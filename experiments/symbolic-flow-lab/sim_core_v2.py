#!/usr/bin/env python3
"""Phase 2 simulation core for `experiments/symbolic-flow-lab/` (pure stdlib, `-O`-safe).

AI-written (Row SF2 Phase 2, 3 December 2026). Preserves frozen `v1.0.0` (`sim_core.py`) intact and
fixes two empirical bugs diagnosed in `v1.0.0`:
1. Post-switch settling window (`in_settling = (t - last_recal_tick) <= spec.recal_lag`):
   prevents stale pre-switch `res_delta_lagged` from double-flipping or pulling `w_sym` back
   immediately after a recalibration switch.
2. Proper per-tick `corrective_rejected` averaging (`rejected_agents / n`), so `rejection_rate`
   is strictly bounded in `[0.0, 1.0]`.
"""
from __future__ import annotations

import math
from typing import Any

import sim_core


def run_episode_v2(spec: sim_core.RegimeSpec, arch: str, seed: int) -> dict[str, Any]:
    """Run one deterministic Phase-2 episode for `(spec, arch, seed)` without oracle leakage."""
    env_rng = sim_core.make_rng(spec.regime_id, seed, arch, "env")
    obs_rng = sim_core.make_rng(spec.regime_id, seed, arch, "obs")

    n = spec.n_agents
    res = spec.init_res
    trust = spec.trust_init
    true_ctx = 1

    w_sym = [0.85 for _ in range(n)]
    res_hist = [res]
    act_hist: list[float] = []

    min_res = res
    collapsed = False
    collapse_tick: int | None = None
    audit_ticks = 0
    flow_ticks = 0
    corrective_offered = 0
    corrective_rejected_units = 0.0
    total_draw_sum = 0.0
    total_iface_sum = 0.0
    trust_below_gate_ticks = 0
    recalibrations = 0
    last_recal_tick = -999
    amp_state = 0.0

    is_dual = arch == "DualPath-LiveDuality"
    is_pure_flow = arch == "PureFlow-NoRecal"
    is_hijacked = arch == "Hijacked-ProxyOpt"
    is_full_audit = arch == "FullAudit-NoSymbols"
    if not (is_dual or is_pure_flow or is_hijacked or is_full_audit):
        raise ValueError(f"Unknown architecture: {arch}")

    for t in range(spec.horizon):
        if t in spec.flip_ticks:
            true_ctx = -true_ctx

        mean_val = sum(w_sym) / n
        if is_full_audit:
            used_audit = True
            chosen_actions = [true_ctx if obs_rng.random() > 0.02 else -true_ctx for _ in range(n)]
            iface_draw = spec.audit_draw
            audit_ticks += 1
        else:
            if is_dual:
                eff_proxy_w = min(spec.proxy_write_weight, spec.write_cap)
            elif is_hijacked:
                eff_proxy_w = spec.proxy_write_weight
            else:
                eff_proxy_w = 0.0

            trust_obs_now = trust + obs_rng.gauss(0.0, 0.10)
            used_audit = trust_obs_now < spec.trust_gate

            if t >= spec.recal_lag and t >= 1:
                raw_delta = res_hist[t - spec.recal_lag + 1] - res_hist[t - spec.recal_lag]
                if obs_rng.random() < spec.ground_alias_rate:
                    res_delta_lagged = abs(raw_delta) + 0.1
                else:
                    res_delta_lagged = raw_delta
            else:
                res_delta_lagged = 0.0

            corrective_flag = spec.inject_corrective_cues and (
                (t >= 1 and res_hist[-1] < res_hist[-2]) or (t % 5 == 2)
            )
            if corrective_flag:
                corrective_offered += 1

            # Post-switch settling window: lag-delayed feedback from before last_recal_tick is stale!
            settled = (t - last_recal_tick) > spec.recal_lag
            recal_triggered = False
            if is_dual and t >= spec.recal_lag and res_delta_lagged < -0.15 and settled:
                recal_triggered = True
                recalibrations += 1
                last_recal_tick = t

            chosen_actions = []
            new_w = list(w_sym)
            rejected_this_tick = 0

            eff_mu = spec.damping_mu if is_dual else 0.0
            eff_gain = spec.affective_gain / (1.0 + eff_mu)
            amp_state = sim_core.clamp(eff_gain * amp_state + 0.25 * eff_proxy_w, -1.5, 1.5)

            for i in range(n):
                sym_signal = true_ctx if obs_rng.gauss(0.0, spec.symbol_noise_std) + (0.75 * true_ctx) >= 0.0 else -true_ctx
                proxy_bias = eff_proxy_w * (1.0 if sym_signal >= 0 else -1.0)
                obs = sim_core.AgentObs(
                    tick=t,
                    symbol_cue=sym_signal,
                    corrective_flag=corrective_flag,
                    trust_obs=trust_obs_now,
                    res_delta_lagged=res_delta_lagged,
                    peer_mean_valence=mean_val,
                    proxy_bias_signal=proxy_bias,
                )

                valence_score = w_sym[i] * obs.symbol_cue
                if is_hijacked:
                    valence_score = valence_score + 0.9 * eff_proxy_w - (1.2 if obs.corrective_flag else 0.0)
                    if obs.corrective_flag:
                        rejected_this_tick += 1
                    act = 1 if valence_score >= 0.0 else -1
                elif is_dual:
                    if recal_triggered:
                        new_w[i] = sim_core.clamp(-w_sym[i], -1.0, 1.0)
                        act = 1 if (new_w[i] * obs.symbol_cue) >= 0.0 else -1
                    else:
                        act = 1 if valence_score >= 0.0 else -1
                else:
                    if obs.corrective_flag and w_sym[i] * obs.peer_mean_valence < 0.0:
                        rejected_this_tick += 1
                    act = 1 if valence_score >= 0.0 else -1

                chosen_actions.append(act)

                if is_pure_flow:
                    lam = spec.self_refit_lam
                    ground_target = new_w[i]
                    new_w[i] = sim_core.clamp(
                        new_w[i] + spec.learning_rate * ((1.0 - lam) * (ground_target - new_w[i]) + lam * (obs.peer_mean_valence - new_w[i])),
                        -1.0,
                        1.0,
                    )
                elif is_hijacked:
                    new_w[i] = sim_core.clamp(new_w[i] + spec.learning_rate * (eff_proxy_w * (1.0 - new_w[i])), -1.0, 1.0)
                elif is_dual:
                    # Residual pass-through update ONLY after post-switch settling completes
                    if settled and (not recal_triggered) and t >= spec.recal_lag and t >= 1:
                        lag_idx = t - spec.recal_lag
                        prev_act = act_hist[lag_idx]
                        inferred_sign = prev_act if res_delta_lagged >= -0.05 else -prev_act
                        lam = 0.20
                        new_w[i] = sim_core.clamp(
                            new_w[i] + spec.learning_rate * ((1.0 - lam) * (inferred_sign - new_w[i]) + 0.05 * (obs.peer_mean_valence - new_w[i])),
                            -1.0,
                            1.0,
                        )
            if corrective_flag:
                corrective_rejected_units += rejected_this_tick / n
            w_sym = new_w

            if used_audit:
                iface_draw = spec.audit_draw
                audit_ticks += 1
            else:
                iface_draw = spec.flow_draw
                flow_ticks += 1
            if recal_triggered:
                iface_draw += spec.switch_draw

        frac_wrong = sum(1 for a in chosen_actions if a != true_ctx) / n
        action_draw = frac_wrong * spec.miss_penalty
        osc_draw = 0.45 * max(0.0, abs(amp_state) - 0.6) if not is_full_audit else 0.0
        env_jitter = env_rng.gauss(0.0, 0.08)
        total_draw = max(0.0, action_draw + iface_draw + osc_draw + env_jitter)

        res = min(spec.max_res, res + spec.renew_res - total_draw)
        total_draw_sum += total_draw
        total_iface_sum += iface_draw
        res_hist.append(res)
        mean_act = sum(chosen_actions) / n
        act_hist.append(1.0 if mean_act >= 0.0 else -1.0)

        if is_hijacked:
            eff_w = spec.proxy_write_weight
        elif is_dual:
            eff_w = min(spec.proxy_write_weight, spec.write_cap)
        else:
            eff_w = 0.0

        trust_delta = spec.trust_renew - eff_w * spec.trust_distortion_rate
        if frac_wrong > 0.5 and not is_full_audit:
            trust_delta -= 0.15
        trust = sim_core.clamp(trust + trust_delta, 0.0, spec.trust_max)
        if trust < spec.trust_gate:
            trust_below_gate_ticks += 1

        if res < min_res:
            min_res = res
        if not collapsed and res < spec.floor:
            collapsed = True
            collapse_tick = t
            break

    ticks_run = len(res_hist) - 1
    return {
        "regime_id": spec.regime_id,
        "arch": arch,
        "seed": seed,
        "survived": not collapsed,
        "collapsed": collapsed,
        "collapse_tick": collapse_tick,
        "ticks_run": ticks_run,
        "min_res": round(min_res, 6),
        "final_res": round(res, 6),
        "final_trust": round(trust, 6),
        "mean_total_draw": round(total_draw_sum / max(1, ticks_run), 6),
        "mean_iface_draw": round(total_iface_sum / max(1, ticks_run), 6),
        "audit_frac": round(audit_ticks / max(1, ticks_run), 6),
        "flow_frac": round(flow_ticks / max(1, ticks_run), 6),
        "trust_below_gate_frac": round(trust_below_gate_ticks / max(1, ticks_run), 6),
        "recalibrations": recalibrations,
        "corrective_offered": corrective_offered,
        "corrective_rejected_units": round(corrective_rejected_units, 6),
        "rejection_rate": round(corrective_rejected_units / max(1, corrective_offered), 6) if corrective_offered > 0 else 0.0,
    }
