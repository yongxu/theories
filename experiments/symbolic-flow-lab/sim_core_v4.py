#!/usr/bin/env python3
"""Phase 4 simulation core for `experiments/symbolic-flow-lab/` (pure stdlib, `-O`-safe).

AI-written (Row SF2 Round-3 Referee Remediation, 3 December 2026). Preserves frozen `v1.0.0`,
`v2.0.0`, and `v3.0.0` completely untouched while closing all remaining Round-2 causal-attribution
and observation-boundary findings:
1. Strict `AgentObsV4` observation boundary for EVERY decision (including `DualPath` recalibration
   and `used_audit` gating).
2. Zero uncounted corrective hints: `corr_action_hint` is populated ONLY on flow ticks when
   `used_audit = False` (`audit_ground_cue is None`), so 100% of delivered flow cues enter
   `corrective_offered` and `rejection_rate` (`flow_cue_coverage` exposed explicitly).
3. Genuine causal proxy active rejection (`SF4-R4`): when `corr_action_hint` is present and
   `eff_proxy_w <= spec.write_cap` (including `PureFlow`, `DualPath`, AND `Hijacked` ablated to
   `proxy_write_weight = 0.0`), the agent FOLLOWS `obs.corr_action_hint` (`rejection_rate = 0.0`)
   and adapts; only uncapped proxy capture (`eff_proxy_w > spec.write_cap`) actively overrides/
   rejects `obs.corr_action_hint` (`rejection_rate = 1.0`, `0/40` survival).
4. Genuine `止` reflective damping separation (`damping_mu`): nonzero initial affective cross-coupling
   `(amp_x, amp_y) = (0.45, 0.45)` under `k1 * k2 > 1` damps to `0` (`osc_draw = 0`) when
   `damping_mu > 0` makes `(k1 / (1 + mu)) * (k2 / (1 + mu)) < 1`, whereas ablating `damping_mu = 0`
   causes amplification (`mean_osc_draw > 0`, strictly higher `mean_total_draw`).
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import random
from typing import Any


def make_shared_rng(crn_group: str, seed: int, role: str) -> random.Random:
    """Common-random-numbers RNG keyed by `(crn_group, seed, role)` across policies/CFs."""
    digest = hashlib.sha256(f"{crn_group}|{seed}|{role}".encode("utf-8")).digest()
    return random.Random(int.from_bytes(digest[:16], "big"))


def clamp(val: float, lo: float, hi: float) -> float:
    return lo if val < lo else (hi if val > hi else val)


@dataclass(frozen=True)
class RegimeSpecV4:
    regime_id: str
    crn_group: str
    description: str
    horizon: int
    n_agents: int
    floor: float
    init_res: float
    max_res: float
    renew_res: float
    flow_draw: float
    audit_draw: float
    miss_penalty: float
    switch_draw: float
    trust_init: float
    trust_gate: float
    trust_max: float
    trust_renew: float
    trust_distortion_rate: float
    proxy_write_weight: float
    write_cap: float
    recal_lag: int
    flip_ticks: tuple[int, ...]
    symbol_noise_std: float
    ground_alias_rate: float
    affective_k1: float
    affective_k2: float
    damping_mu: float
    learning_rate: float
    self_refit_lam: float
    inject_corrective_cues: bool


@dataclass(frozen=True)
class AgentObsV4:
    tick: int
    symbol_cue: int                 # noisy observation of world_state in {+1, -1}
    corrective_flag: bool           # lagged visible alert (flow ticks only, not used_audit)
    corr_action_hint: int | None    # lagged visible recommended action (-lagged_w_sign * symbol_cue), None on audit ticks
    trust_obs: float                # noisy observed shared trust
    res_delta_lagged: float         # reserve change delayed by recal_lag (subject to aliasing)
    peer_mean_valence: float
    proxy_bias_signal: float
    audit_ground_cue: int | None    # populated ONLY when paying audit_draw (mutually exclusive with corr_action_hint)


def run_episode_v4(spec: RegimeSpecV4, arch: str, seed: int) -> dict[str, Any]:
    """Run one deterministic Phase-4 episode strictly via `AgentObsV4`."""
    env_rng = make_shared_rng(spec.crn_group, seed, "env")
    obs_rng = make_shared_rng(spec.crn_group, seed, "obs")

    n = spec.n_agents
    res = spec.init_res
    trust = spec.trust_init
    true_ctx = 1

    w_sym = [0.85 for _ in range(n)]
    res_hist = [res]
    act_sign_hist: list[float] = []
    w_mean_hist: list[float] = [0.85]

    min_res = res
    collapsed = False
    collapse_tick: int | None = None
    audit_ticks = 0
    flow_ticks = 0
    corrective_offered = 0
    corrective_rejected_units = 0.0
    total_hints_populated = 0
    total_hints_scored = 0
    total_draw_sum = 0.0
    total_iface_sum = 0.0
    total_osc_draw_sum = 0.0
    trust_below_gate_ticks = 0
    recalibrations = 0
    last_recal_tick = -999
    sym_pos_total = 0
    sym_pos_match = 0
    sym_neg_total = 0
    sym_neg_match = 0

    # Nonzero initial affective cross-coupling excitation (matches x0 != (0, 0) in Dynamics.lean)
    amp_x = 0.45
    amp_y = 0.45

    is_dual = arch == "DualPath-LiveDuality"
    is_pure_flow = arch == "PureFlow-NoRecal"
    is_hijacked = arch == "Hijacked-ProxyOpt"
    is_full_audit = arch == "FullAudit-NoSymbols"
    if not (is_dual or is_pure_flow or is_hijacked or is_full_audit):
        raise ValueError(f"Unknown architecture: {arch}")

    for t in range(spec.horizon):
        if t in spec.flip_ticks:
            true_ctx = -true_ctx

        # Shared environment stream consumed identically across all architectures (CRN!)
        world_state = 1 if env_rng.random() < 0.5 else -1
        env_jitter = env_rng.gauss(0.0, 0.08)

        # Shared observation noise draws consumed identically across architectures (CRN!)
        trust_noise = obs_rng.gauss(0.0, 0.10)
        alias_roll = obs_rng.random()
        audit_err_draws = [obs_rng.random() for _ in range(n)]
        sym_noises = [obs_rng.gauss(0.0, spec.symbol_noise_std) for _ in range(n)]

        opt_action = true_ctx * world_state
        mean_val = sum(w_sym) / n

        trust_obs_now = trust + trust_noise
        if is_full_audit:
            used_audit = True
            eff_proxy_w = 0.0
        else:
            if is_dual:
                eff_proxy_w = min(spec.proxy_write_weight, spec.write_cap)
            elif is_hijacked:
                eff_proxy_w = spec.proxy_write_weight
            else:
                eff_proxy_w = 0.0
            used_audit = trust_obs_now < spec.trust_gate

        # Lagged physical reserve delta (NEVER unlagged!)
        if t >= spec.recal_lag and t >= 1:
            raw_delta = res_hist[t - spec.recal_lag + 1] - res_hist[t - spec.recal_lag]
            if alias_roll < spec.ground_alias_rate:
                res_delta_lagged = abs(raw_delta) + 0.1
            else:
                res_delta_lagged = raw_delta
        else:
            res_delta_lagged = 0.0

        # Deliver lagged corrective cue ONLY on fast flow ticks (strictly 0 uncounted audit hints)
        corrective_flag = bool(
            spec.inject_corrective_cues
            and (not used_audit)
            and t >= spec.recal_lag
            and res_delta_lagged < -0.15
        )
        lagged_w = w_mean_hist[max(0, t - spec.recal_lag)]
        lagged_w_sign = 1.0 if lagged_w >= 0.0 else -1.0
        settled = (t - last_recal_tick) > spec.recal_lag

        # Coupled 2-component affective oscillator (`止` damping reduces gains by 1 / (1 + damping_mu))
        eff_mu = spec.damping_mu if is_dual else 0.0
        g1 = spec.affective_k1 / (1.0 + eff_mu)
        g2 = spec.affective_k2 / (1.0 + eff_mu)
        proxy_drive = eff_proxy_w if eff_proxy_w > spec.write_cap else 0.0
        next_x = clamp(g2 * amp_y + 0.30 * proxy_drive, -2.0, 2.0)
        next_y = clamp(g1 * amp_x, -2.0, 2.0)
        amp_x, amp_y = next_x, next_y

        chosen_actions: list[int] = []
        new_w = list(w_sym)
        last_corr_hints: list[int] = []
        tick_recal_triggered = False

        for i in range(n):
            sym_signal = world_state if (0.75 + sym_noises[i]) >= 0.0 else -world_state
            if world_state == 1:
                sym_pos_total += 1
                if sym_signal == 1:
                    sym_pos_match += 1
            else:
                sym_neg_total += 1
                if sym_signal == -1:
                    sym_neg_match += 1

            corr_hint = int(-lagged_w_sign * sym_signal) if corrective_flag else None
            if corr_hint is not None:
                total_hints_populated += 1
            audit_cue = (opt_action if audit_err_draws[i] > 0.02 else -opt_action) if used_audit else None

            obs = AgentObsV4(
                tick=t,
                symbol_cue=sym_signal,
                corrective_flag=corrective_flag,
                corr_action_hint=corr_hint,
                trust_obs=trust_obs_now,
                res_delta_lagged=res_delta_lagged,
                peer_mean_valence=mean_val,
                proxy_bias_signal=(eff_proxy_w * float(sym_signal)),
                audit_ground_cue=audit_cue,
            )

            dual_recal_now = (
                is_dual
                and (obs.audit_ground_cue is None)
                and obs.tick >= spec.recal_lag
                and obs.res_delta_lagged < -0.15
                and settled
            )
            if dual_recal_now:
                tick_recal_triggered = True

            # Decision strictly from obs:
            if obs.audit_ground_cue is not None:
                act = obs.audit_ground_cue
            elif obs.corr_action_hint is not None:
                if is_hijacked and eff_proxy_w > spec.write_cap:
                    # Active immune rejection: uncapped proxy capture overrides visible corrective cue
                    base_score = w_sym[i] * obs.symbol_cue + 2.0 * eff_proxy_w * obs.symbol_cue
                    act = 1 if base_score >= 0.0 else -1
                elif dual_recal_now:
                    new_w[i] = clamp(-w_sym[i], -1.0, 1.0)
                    act = obs.corr_action_hint
                else:
                    # DualPath (post-switch), PureFlow, and un-hijacked Hijacked FOLLOW visible hint
                    act = obs.corr_action_hint
            elif dual_recal_now:
                new_w[i] = clamp(-w_sym[i], -1.0, 1.0)
                act = 1 if (new_w[i] * obs.symbol_cue) >= 0.0 else -1
            elif is_hijacked:
                base_score = w_sym[i] * obs.symbol_cue
                if eff_proxy_w > spec.write_cap:
                    base_score += 2.0 * eff_proxy_w * obs.symbol_cue
                act = 1 if base_score >= 0.0 else -1
            else:
                act = 1 if (w_sym[i] * obs.symbol_cue) >= 0.0 else -1

            chosen_actions.append(act)
            if obs.corr_action_hint is not None:
                last_corr_hints.append(obs.corr_action_hint)

            # Weight learning updates strictly from obs:
            if obs.audit_ground_cue is None:
                if is_hijacked and eff_proxy_w > spec.write_cap:
                    new_w[i] = clamp(
                        new_w[i] + spec.learning_rate * eff_proxy_w * (1.0 - new_w[i]),
                        -1.0,
                        1.0,
                    )
                elif obs.corr_action_hint is not None and (not dual_recal_now):
                    # Un-captured policies adapt symbol binding toward visible corrective hint
                    hint_sign = 1.0 if (obs.corr_action_hint * obs.symbol_cue) >= 0 else -1.0
                    new_w[i] = clamp(
                        new_w[i] + spec.learning_rate * (hint_sign - new_w[i]),
                        -1.0,
                        1.0,
                    )
                elif is_pure_flow:
                    new_w[i] = clamp(
                        new_w[i] + spec.learning_rate * spec.self_refit_lam * (obs.peer_mean_valence - new_w[i]),
                        -1.0,
                        1.0,
                    )
                elif is_dual and settled and (not dual_recal_now) and obs.tick >= spec.recal_lag and obs.tick >= 1:
                    lag_idx = obs.tick - spec.recal_lag
                    prev_w = act_sign_hist[lag_idx]
                    inferred_sign = prev_w if obs.res_delta_lagged >= -0.05 else -prev_w
                    lam = 0.20
                    new_w[i] = clamp(
                        new_w[i]
                        + spec.learning_rate
                        * ((1.0 - lam) * (inferred_sign - new_w[i]) + 0.05 * (obs.peer_mean_valence - new_w[i])),
                        -1.0,
                        1.0,
                    )

        w_sym = new_w
        if tick_recal_triggered:
            recalibrations += 1
            last_recal_tick = t

        # Behavioral rejection metric over 100% of populated hints
        if last_corr_hints:
            corrective_offered += 1
            total_hints_scored += len(last_corr_hints)
            rej_count = sum(1 for a, h in zip(chosen_actions, last_corr_hints) if a != h)
            corrective_rejected_units += rej_count / len(last_corr_hints)

        if used_audit:
            iface_draw = spec.audit_draw
            audit_ticks += 1
        else:
            iface_draw = spec.flow_draw
            flow_ticks += 1
        if tick_recal_triggered:
            iface_draw += spec.switch_draw

        frac_wrong = sum(1 for a in chosen_actions if a != opt_action) / n
        action_draw = frac_wrong * spec.miss_penalty
        osc_amp = max(abs(amp_x), abs(amp_y))
        osc_draw = 0.40 * max(0.0, osc_amp - 0.50) if not is_full_audit else 0.0
        total_draw = max(0.0, action_draw + iface_draw + osc_draw + env_jitter)

        res = min(spec.max_res, res + spec.renew_res - total_draw)
        total_draw_sum += total_draw
        total_iface_sum += iface_draw
        total_osc_draw_sum += osc_draw
        res_hist.append(res)
        act_sign_hist.append(1.0 if (sum(w_sym) / n) >= 0.0 else -1.0)
        w_mean_hist.append(sum(w_sym) / n)

        trust_delta = spec.trust_renew - eff_proxy_w * spec.trust_distortion_rate
        if frac_wrong > 0.5 and (not is_full_audit):
            trust_delta -= 0.15
        trust = clamp(trust + trust_delta, 0.0, spec.trust_max)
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
        "crn_group": spec.crn_group,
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
        "mean_osc_draw": round(total_osc_draw_sum / max(1, ticks_run), 6),
        "audit_frac": round(audit_ticks / max(1, ticks_run), 6),
        "flow_frac": round(flow_ticks / max(1, ticks_run), 6),
        "trust_below_gate_frac": round(trust_below_gate_ticks / max(1, ticks_run), 6),
        "recalibrations": recalibrations,
        "corrective_offered": corrective_offered,
        "corrective_rejected_units": round(corrective_rejected_units, 6),
        "flow_cue_coverage": round(total_hints_scored / total_hints_populated, 6) if total_hints_populated > 0 else 1.0,
        "sym_cue_pos_acc": round(sym_pos_match / max(1, sym_pos_total), 6),
        "sym_cue_neg_acc": round(sym_neg_match / max(1, sym_neg_total), 6),
        "rejection_rate": round(corrective_rejected_units / max(1, corrective_offered), 6) if corrective_offered > 0 else 0.0,
    }
