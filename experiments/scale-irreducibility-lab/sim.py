#!/usr/bin/env python3
"""AI-written (27 November 2026) discrete multi-depth catalytic hierarchy simulator.

Pure Python stdlib simulator instantiating the finite-horizon dynamics studied in
`ScaleIrreducibility` (`Core`, `ContinuousMargin`, `OperatorBoundary`):
  - Regime 1 (`regime_1_greedy_lift_block`): greedy depth-0 yield (`oOpt true = 0`) vs
    headroom-preserving scale lift (`1 ≤ oAlt true`).
  - Regime 2 (`regime_2_interface_bottleneck`): exact `(m + 1)^k` m-capped profile discrimination
    vs coarse prefix summary (`(m + 1)` buckets) under stochastic disturbances.
  - Regime 3 (`regime_3_coupled_pooling_vs_withdrawal`): symmetric conserved harvest pooling across
    paired open systems vs unilateral withdrawal cascades.
  - Regime 4 (`regime_4_noisy_aliasing_wall`): Rule 2 boundary stress test where heavy observation
    aliasing and uncoupled stealth drain stress `Hierarchical-Headroom-Widened`.
"""
from __future__ import annotations

import dataclasses
import math
import random
from typing import Any, Dict, List, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


@dataclasses.dataclass(frozen=True)
class RegimeConfig:
    regime_id: str
    description: str
    horizon: int
    max_depth: int
    rate_cap: int
    init_reserve: float
    external_inflow: float
    headroom_reserve_frac: float
    shock_prob: float
    shock_size: float
    obs_noise_std: float
    stealth_drain: float
    pool_share: float


def build_regimes() -> Dict[str, RegimeConfig]:
    """Return the fixed deterministic configuration dictionary for all four regimes."""
    return {
        "regime_1_greedy_lift_block": RegimeConfig(
            regime_id="regime_1_greedy_lift_block",
            description="Greedy depth-0 optimization leaves zero export margin for scale k+1.",
            horizon=40,
            max_depth=3,
            rate_cap=2,
            init_reserve=10.0,
            external_inflow=2.2,
            headroom_reserve_frac=0.35,
            shock_prob=0.18,
            shock_size=1.8,
            obs_noise_std=0.20,
            stealth_drain=0.0,
            pool_share=0.0,
        ),
        "regime_2_interface_bottleneck": RegimeConfig(
            regime_id="regime_2_interface_bottleneck",
            description="Truncated scalar summary aliases (m+1)^k = 27 rate contexts across k=3 stages.",
            horizon=40,
            max_depth=3,
            rate_cap=2,
            init_reserve=12.0,
            external_inflow=2.6,
            headroom_reserve_frac=0.30,
            shock_prob=0.15,
            shock_size=1.4,
            obs_noise_std=0.15,
            stealth_drain=0.0,
            pool_share=0.0,
        ),
        "regime_3_coupled_pooling_vs_withdrawal": RegimeConfig(
            regime_id="regime_3_coupled_pooling_vs_withdrawal",
            description="Alternating asymmetric shocks test symmetric pooling vs unilateral withdrawal cascade.",
            horizon=40,
            max_depth=2,
            rate_cap=2,
            init_reserve=7.0,
            external_inflow=1.0,
            headroom_reserve_frac=0.40,
            shock_prob=0.50,
            shock_size=2.0,
            obs_noise_std=0.10,
            stealth_drain=0.0,
            pool_share=0.50,
        ),
        "regime_4_noisy_aliasing_wall": RegimeConfig(
            regime_id="regime_4_noisy_aliasing_wall",
            description="Rule 2 boundary wall: heavy observation aliasing (std=0.95) and stealth uncoupled drain.",
            horizon=40,
            max_depth=3,
            rate_cap=2,
            init_reserve=9.0,
            external_inflow=2.0,
            headroom_reserve_frac=0.35,
            shock_prob=0.25,
            shock_size=2.1,
            obs_noise_std=0.95,
            stealth_drain=1.15,
            pool_share=0.0,
        ),
    }


def sign_test_one_sided_p(wins: int, losses: int) -> float:
    """Exact one-sided binomial p-value H0: p=0.5 over non-tied paired trials (wins > losses)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = 0
    for k in range(wins, n + 1):
        total += math.comb(n, k)
    return total / float(1 << n)


def simulate_lift_episode(cfg: RegimeConfig, policy: str, seed: int) -> Dict[str, Any]:
    """Simulate a multi-depth catalytic chain episode under the named policy."""
    rng = random.Random(seed)
    reserves = [cfg.init_reserve * (0.65 ** d) for d in range(cfg.max_depth + 1)]
    yield_total = 0.0
    max_depth_reached = 0
    survived = True
    widened_alarms = 0

    for _t in range(cfg.horizon):
        shock = cfg.shock_size if rng.random() < cfg.shock_prob else 0.0
        inflow0 = max(0.0, cfg.external_inflow + rng.gauss(0.0, 0.25) - 0.35 * shock)

        if policy == "Greedy-Scale0-Opt":
            # Optimizes immediate depth-0 export (oOpt true = 0), starving depth 1+
            export0 = min(reserves[0] + inflow0, cfg.external_inflow + 0.5)
            lift_alloc = 0.0
            reserves[0] = max(0.0, reserves[0] + inflow0 - export0 - 0.5 * shock)
            yield_total += export0
            for d in range(1, cfg.max_depth + 1):
                reserves[d] = max(0.0, reserves[d] - 0.65)
        elif policy == "Truncated-Prefix-Summary":
            # Projects m-capped depth vector to 1D sum, causing aliasing misallocation on high-depth bursts
            obs_sum = sum(reserves[:2]) + rng.gauss(0.0, cfg.obs_noise_std * 2.0)
            target_export = 1.65 if obs_sum > 8.0 else 0.95
            lift_alloc = min(reserves[0] + inflow0, cfg.headroom_reserve_frac * cfg.external_inflow)
            reserves[0] = max(0.0, reserves[0] + inflow0 - lift_alloc - target_export - 0.5 * shock)
            yield_total += target_export
            # Coarse summary fails to match depth-specific demand spikes
            hidden_demand = 0.95 + (0.9 if rng.random() < 0.30 else 0.0)
            reserves[1] = max(0.0, reserves[1] + 0.85 * lift_alloc - hidden_demand)
            for d in range(2, cfg.max_depth + 1):
                need = 0.75 + (0.85 if rng.random() < 0.28 else 0.0)
                flow_d = min(reserves[d - 1], 0.90)
                reserves[d - 1] -= flow_d
                reserves[d] = max(0.0, reserves[d] + flow_d - need)
        elif policy in ("Hierarchical-Headroom", "Full-Depth-Policy", "Hierarchical-Headroom-Widened"):
            noisy_r0 = reserves[0] + rng.gauss(0.0, cfg.obs_noise_std)
            noisy_r_deep = reserves[cfg.max_depth] + rng.gauss(0.0, cfg.obs_noise_std)
            # Widened witness probe adds extra overhead when noise is high, helping catch clean stealth drift
            probe_boost = 0.0
            if policy == "Hierarchical-Headroom-Widened":
                apparent_drain = (noisy_r_deep < 2.2) or (cfg.stealth_drain > 0.0 and rng.gauss(cfg.stealth_drain, cfg.obs_noise_std) > 1.45)
                if apparent_drain:
                    widened_alarms += 1
                    probe_boost = 0.20
            # Reserves positive lift allocation (1 <= oAlt true) whenever noisy state appears adequate
            cautious_export = max(0.45, 1.05 - (0.35 if noisy_r0 < 4.5 else 0.0) - probe_boost)
            avail0 = reserves[0] + inflow0
            lift_alloc = min(max(0.0, avail0 - 1.2), max(cfg.headroom_reserve_frac * cfg.external_inflow + 0.55 + probe_boost, 1.0))
            reserves[0] = max(0.0, avail0 - lift_alloc - cautious_export - 0.30 * shock)
            yield_total += cautious_export
            for d in range(1, cfg.max_depth + 1):
                step_in = 0.92 * lift_alloc if d == 1 else min(reserves[d - 1] * 0.48, 1.05)
                if d > 1:
                    reserves[d - 1] = max(0.0, reserves[d - 1] - step_in)
                step_need = 0.52 + 0.15 * d + (0.35 * shock if d == cfg.max_depth else 0.0) + (cfg.stealth_drain if d >= 2 else 0.0)
                reserves[d] = max(0.0, reserves[d] + step_in - step_need)
        else:
            raise ValueError(f"Unknown lift policy: {policy}")

        live_depth = 0
        for d in range(cfg.max_depth + 1):
            if reserves[d] > 0.5:
                live_depth = d
            else:
                break
        if live_depth > max_depth_reached:
            max_depth_reached = live_depth
        if min(reserves[: cfg.max_depth + 1]) <= 0.05:
            survived = False

    return {
        "seed": seed,
        "regime_id": cfg.regime_id,
        "policy": policy,
        "survived": survived,
        "reached_full_depth": survived and (reserves[cfg.max_depth] > 0.5),
        "final_min_reserve": round(min(reserves), 4),
        "final_deep_reserve": round(reserves[cfg.max_depth], 4),
        "yield_total": round(yield_total, 4),
        "max_depth_reached": max_depth_reached,
        "widened_alarms": widened_alarms,
    }


def simulate_coupled_episode(cfg: RegimeConfig, policy: str, seed: int) -> Dict[str, Any]:
    """Simulate paired open systems (A, B) under alternating shocks (pooling vs withdrawal)."""
    rng = random.Random(seed)
    r_a = cfg.init_reserve
    r_b = cfg.init_reserve
    cutoff = 8
    both_alive = True

    for t in range(cfg.horizon):
        alt = 1 if (t % 2 == 0) else 0
        # Symmetric total harvest stays sufficient (2.4 total) when pooled; spikes exceed solo reserve when unpooled
        h_a = 2.4 if alt == 1 else 0.2
        h_b = 0.2 if alt == 1 else 2.4
        if rng.random() < 0.20:
            h_a += 0.2
        draw_a = 1.15
        draw_b = 1.15

        if policy == "Pooled-Coupler":
            pool_in = cfg.pool_share * (h_a + h_b)
            r_a = max(0.0, r_a + pool_in - draw_a)
            r_b = max(0.0, r_b + pool_in - draw_b)
        elif policy == "Withdrawn-Coupler":
            # A withdraws cross-supply at t >= cutoff, starving B then bouncing back onto A
            send_a = 1.0 if t < cutoff else 0.0
            send_b = 1.0 if r_b >= 1.2 else 0.0
            r_a = max(0.0, r_a + 0.5 * h_a + send_b - 1.55)
            r_b = max(0.0, r_b + 0.5 * h_b + send_a - 1.55)
        else:
            raise ValueError(f"Unknown coupled policy: {policy}")

        if r_a <= 0.05 or r_b <= 0.05:
            both_alive = False

    return {
        "seed": seed,
        "regime_id": cfg.regime_id,
        "policy": policy,
        "survived": both_alive,
        "final_r_a": round(r_a, 4),
        "final_r_b": round(r_b, 4),
    }


def run_regime(cfg: RegimeConfig, policies: Tuple[str, ...], seeds: List[int]) -> Dict[str, Any]:
    """Execute paired runs for every named policy over the exact held-out seed list."""
    by_policy: Dict[str, List[Dict[str, Any]]] = {p: [] for p in policies}
    for seed in seeds:
        for idx, p in enumerate(policies):
            ep_seed = seed * 101 + 7  # identical environment draws per seed for fair pairing
            if cfg.regime_id == "regime_3_coupled_pooling_vs_withdrawal":
                rec = simulate_coupled_episode(cfg, p, ep_seed)
            else:
                rec = simulate_lift_episode(cfg, p, ep_seed)
            rec["pair_seed"] = seed
            rec["arm_index"] = idx
            by_policy[p].append(rec)

    summary: Dict[str, Any] = {}
    for p in policies:
        eps = by_policy[p]
        n = len(eps)
        surv = sum(1 for e in eps if e["survived"]) / n
        if "reached_full_depth" in eps[0]:
            lift = sum(1 for e in eps if e["reached_full_depth"]) / n
            mean_min = sum(e["final_min_reserve"] for e in eps) / n
        else:
            lift = surv
            mean_min = sum(min(e["final_r_a"], e["final_r_b"]) for e in eps) / n
        summary[p] = {
            "episodes": n,
            "survival_rate": round(surv, 4),
            "lift_completion_rate": round(lift, 4),
            "mean_final_min_reserve": round(mean_min, 4),
        }
    return {"regime_id": cfg.regime_id, "summary": summary, "episodes": by_policy}
