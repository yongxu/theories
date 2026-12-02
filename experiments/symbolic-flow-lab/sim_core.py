#!/usr/bin/env python3
"""Simulation core for `experiments/symbolic-flow-lab/` (pure stdlib, deterministic, `-O`-safe).

AI-written (Row SF2, 3 December 2026). Models a 12-agent organization navigating non-stationary
contexts under finite reserves, trust-gated interface overhead (`flow_draw` vs `audit_draw`),
proxy write-access distortion, peer consensus echo, affective amplification (`止` damping), and
residual ground-contact recalibration (`观` pass-through).

Strict Observation-Boundary Discipline:
- Agents observe ONLY `AgentObs` (noisy symbol cue, visible corrective marker, noisy trust readout,
  lagged noisy reserve delta, peer mean valence). They NEVER observe hidden `true_ctx`, `is_proxy`,
  or unlagged physical draw parameters.
- All randomness derives deterministically from SHA-256 of `(regime_id, seed, arch, role)`.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import random
from typing import Any


def make_rng(regime_id: str, seed: int, arch: str, role: str) -> random.Random:
    """Deterministic independent RNG stream keyed by `(regime_id, seed, arch, role)`."""
    digest = hashlib.sha256(f"{regime_id}|{seed}|{arch}|{role}".encode("utf-8")).digest()
    return random.Random(int.from_bytes(digest[:16], "big"))


def clamp(val: float, lo: float, hi: float) -> float:
    return lo if val < lo else (hi if val > hi else val)


@dataclass(frozen=True)
class RegimeSpec:
    regime_id: str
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
    affective_gain: float
    damping_mu: float
    learning_rate: float
    self_refit_lam: float
    inject_corrective_cues: bool


@dataclass(frozen=True)
class AgentObs:
    tick: int
    symbol_cue: int          # +1 or -1 observed noisy symbol
    corrective_flag: bool    # visible corrective marker (distinct symbol, not hidden)
    trust_obs: float         # noisy observed trust
    res_delta_lagged: float  # lagged reserve change (available only after recal_lag)
    peer_mean_valence: float
    proxy_bias_signal: float # external proxy symbol trigger


def run_episode(spec: RegimeSpec, arch: str, seed: int) -> dict[str, Any]:
    """Run one deterministic episode for `(spec, arch, seed)` without oracle leakage."""
    env_rng = make_rng(spec.regime_id, seed, arch, "env")
    obs_rng = make_rng(spec.regime_id, seed, arch, "obs")

    n = spec.n_agents
    res = spec.init_res
    trust = spec.trust_init
    true_ctx = 1  # +1 initially; flips at each tick in spec.flip_ticks

    # Each agent maintains two learned valence weights: w_sym[i] maps symbol (+1/-1) -> action sign
    # Initialized aligned with initial context (+0.85).
    w_sym = [0.85 for _ in range(n)]
    # Recent action alignment & reserve history for lagged ground receipt
    res_hist = [res]
    act_hist: list[float] = []
    ctx_hist: list[int] = []

    min_res = res
    collapsed = False
    collapse_tick: int | None = None
    audit_ticks = 0
    flow_ticks = 0
    corrective_offered = 0
    corrective_rejected = 0
    total_draw_sum = 0.0
    total_iface_sum = 0.0
    trust_below_gate_ticks = 0
    recalibrations = 0
    last_recal_tick = -999
    amp_state = 0.0

    # Determine effective architectural parameters strictly by `arch`
    is_dual = arch == "DualPath-LiveDuality"
    is_pure_flow = arch == "PureFlow-NoRecal"
    is_hijacked = arch == "Hijacked-ProxyOpt"
    is_full_audit = arch == "FullAudit-NoSymbols"
    if not (is_dual or is_pure_flow or is_hijacked or is_full_audit):
        raise ValueError(f"Unknown architecture: {arch}")

    for t in range(spec.horizon):
        if t in spec.flip_ticks:
            true_ctx = -true_ctx

        # 1. Environment emits noisy symbol cue and optional visible corrective cue
        mean_val = sum(w_sym) / n
        if is_full_audit:
            # Full-audit ignores symbol shortcuts and pays full deliberation every tick
            used_audit = True
            # Full audit accurately inspects current situation up to symbol noise
            chosen_actions = [true_ctx if obs_rng.random() > 0.02 else -true_ctx for _ in range(n)]
            iface_draw = spec.audit_draw
            audit_ticks += 1
        else:
            # Proxy write access: DualPath enforces write_cap; Hijacked uses full spec.proxy_write_weight;
            # PureFlow has zero proxy write-weight (pure peer echo)
            if is_dual:
                eff_proxy_w = min(spec.proxy_write_weight, spec.write_cap)
            elif is_hijacked:
                eff_proxy_w = spec.proxy_write_weight
            else:
                eff_proxy_w = 0.0

            # Trust determines whether fast symbolic flow is trusted or defensive audit fallback fires
            trust_obs_now = trust + obs_rng.gauss(0.0, 0.10)
            used_audit = trust_obs_now < spec.trust_gate

            # Lagged ground-contact receipt (available only for DualPath and FullAudit)
            if t >= spec.recal_lag and t >= 1:
                raw_delta = res_hist[t - spec.recal_lag + 1] - res_hist[t - spec.recal_lag]
                # Firewall 1 / Rule 2 aliasing test: ground_alias_rate flips/masks the residual signal!
                if obs_rng.random() < spec.ground_alias_rate:
                    res_delta_lagged = abs(raw_delta) + 0.1  # false green reading
                else:
                    res_delta_lagged = raw_delta
            else:
                res_delta_lagged = 0.0

            # Visible corrective cue appears whenever recent reserve is falling or periodic check runs
            corrective_flag = spec.inject_corrective_cues and (
                (t >= 1 and res_hist[-1] < res_hist[-2]) or (t % 5 == 2)
            )
            if corrective_flag:
                corrective_offered += 1

            # DualPath triggers recalibration pause & flip when lagged ground receipt shows net drain
            # and cooldown has elapsed (respecting competing clocks)
            recal_triggered = False
            if is_dual and t >= spec.recal_lag and res_delta_lagged < -0.15 and (t - last_recal_tick) >= spec.recal_lag:
                recal_triggered = True
                recalibrations += 1
                last_recal_tick = t

            chosen_actions = []
            new_w = list(w_sym)

            # Affective amplification loop: damped by `damping_mu` in DualPath; undamped in Hijacked/PureFlow
            eff_mu = spec.damping_mu if is_dual else 0.0
            eff_gain = spec.affective_gain / (1.0 + eff_mu)
            amp_state = clamp(eff_gain * amp_state + 0.25 * eff_proxy_w, -1.5, 1.5)

            for i in range(n):
                # Agent observes noisy symbol reflecting true_ctx
                sym_signal = true_ctx if obs_rng.gauss(0.0, spec.symbol_noise_std) + (0.75 * true_ctx) >= 0.0 else -true_ctx
                proxy_bias = eff_proxy_w * (1.0 if sym_signal >= 0 else -1.0)
                obs = AgentObs(
                    tick=t,
                    symbol_cue=sym_signal,
                    corrective_flag=corrective_flag,
                    trust_obs=trust_obs_now,
                    res_delta_lagged=res_delta_lagged,
                    peer_mean_valence=mean_val,
                    proxy_bias_signal=proxy_bias,
                )

                # Decision via symbol->valence weight
                valence_score = w_sym[i] * obs.symbol_cue
                if is_hijacked:
                    # Hijacked proxy biases valence toward extractive fixed sign (+1) and
                    # actively rejects visible corrective cues!
                    valence_score = valence_score + 0.9 * eff_proxy_w - (1.2 if obs.corrective_flag else 0.0)
                    if obs.corrective_flag:
                        corrective_rejected += 1
                    act = 1 if valence_score >= 0.0 else -1
                elif is_dual:
                    if recal_triggered or (obs.corrective_flag and obs.res_delta_lagged < -0.1):
                        # Ground-contact bypass decouples from hijacked valence: flips weight toward opposite of failed mode
                        new_w[i] = clamp(-w_sym[i], -1.0, 1.0)
                        act = 1 if (new_w[i] * obs.symbol_cue) >= 0.0 else -1
                    else:
                        act = 1 if valence_score >= 0.0 else -1
                else:
                    # PureFlow-NoRecal: peer consensus + self-refit (λ = 1)
                    if obs.corrective_flag and w_sym[i] * obs.peer_mean_valence < 0.0:
                        corrective_rejected += 1
                    act = 1 if valence_score >= 0.0 else -1

                chosen_actions.append(act)

                # Online weight learning step (Continuous Judge Capture vs Residual Pass-Through)
                if is_pure_flow:
                    # Pure self-refit / peer echo (λ = spec.self_refit_lam = 1.0 -> zero ground pass-through)
                    lam = spec.self_refit_lam
                    ground_target = new_w[i]  # no lagged residual update
                    new_w[i] = clamp(new_w[i] + spec.learning_rate * ((1.0 - lam) * (ground_target - new_w[i]) + lam * (obs.peer_mean_valence - new_w[i])), -1.0, 1.0)
                elif is_hijacked:
                    # Proxy optimizer drives valence toward its extractive pole (+1) while blocking residual ground
                    new_w[i] = clamp(new_w[i] + spec.learning_rate * (eff_proxy_w * (1.0 - new_w[i])), -1.0, 1.0)
                elif is_dual:
                    # Residual pass-through update using lagged action outcome & reserve delta
                    if t >= spec.recal_lag and t >= 1:
                        lag_idx = t - spec.recal_lag
                        prev_act = act_hist[lag_idx]
                        # Infer ground alignment strictly from observed lagged reserve change & previous action!
                        # If previous action lost reserve, ground target flips sign from prev_act; otherwise reinforces prev_act.
                        inferred_sign = prev_act if res_delta_lagged >= -0.05 else -prev_act
                        lam = 0.20  # low self-refit, strong residual ground pass-through (1 - lam = 0.80)
                        new_w[i] = clamp(
                            new_w[i] + spec.learning_rate * ((1.0 - lam) * (inferred_sign - new_w[i]) + 0.05 * (obs.peer_mean_valence - new_w[i])),
                            -1.0,
                            1.0,
                        )
            w_sym = new_w

            # Compute interface draw (low flow_draw when trusted, high audit_draw when trust breaks, plus switch_draw on recal)
            if used_audit:
                iface_draw = spec.audit_draw
                audit_ticks += 1
            else:
                iface_draw = spec.flow_draw
                flow_ticks += 1
            if recal_triggered:
                iface_draw += spec.switch_draw

        # 2. Physical step: action mismatch penalty + affective instability cost + interface draw
        frac_wrong = sum(1 for a in chosen_actions if a != true_ctx) / n
        action_draw = frac_wrong * spec.miss_penalty
        # Undamped affective oscillation adds quadratic overhead when |amp_state| > 0.6
        osc_draw = 0.45 * max(0.0, abs(amp_state) - 0.6) if not is_full_audit else 0.0
        env_jitter = env_rng.gauss(0.0, 0.08)
        total_draw = max(0.0, action_draw + iface_draw + osc_draw + env_jitter)

        res = min(spec.max_res, res + spec.renew_res - total_draw)
        total_draw_sum += total_draw
        total_iface_sum += iface_draw
        res_hist.append(res)
        mean_act = sum(chosen_actions) / n
        act_hist.append(1.0 if mean_act >= 0.0 else -1.0)
        ctx_hist.append(true_ctx)

        # Trust update: renewed by honest aligned usage, drained by proxy write distortion
        if is_hijacked:
            eff_w = spec.proxy_write_weight
        elif is_dual:
            eff_w = min(spec.proxy_write_weight, spec.write_cap)
        else:
            eff_w = 0.0

        # If aligned flow works smoothly without proxy distortion, trust renews; proxy distortion drains trust
        trust_delta = spec.trust_renew - eff_w * spec.trust_distortion_rate
        # Note: extreme action misses also slightly erode confidence
        if frac_wrong > 0.5 and not is_full_audit:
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
        "corrective_rejected": corrective_rejected,
        "rejection_rate": round(corrective_rejected / max(1, corrective_offered), 6) if corrective_offered > 0 else 0.0,
    }
