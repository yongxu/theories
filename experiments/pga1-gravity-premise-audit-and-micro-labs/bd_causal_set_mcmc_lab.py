#!/usr/bin/env python3
"""Real Benincasa-Dowker Causal-Set MCMC (`bd_causal_set_mcmc_lab.py`, `PGA1`).

Pure Python stdlib, `-B -O -W error`-safe, zero bare `assert`, zero literal home paths.
Uses an exact, symmetric, ergodic Metropolis-Hastings Markov chain over ALL labeled
strict partial orders on `{0, ..., N - 1}` (reversible single-Hasse-link add/remove move;
proposal probability q(C -> C') = q(C' -> C) = 1 / (N * (N - 1))).

Tests both:
  1. Unsmeared 2D Benincasa-Dowker action: S_BD = N - 2*N_0 + 4*N_1 - 2*N_2
  2. Smeared 2D Benincasa-Dowker action (epsilon = 0.25, Surya 2012 kernel)
and evaluates pre-registered predictions P_BD_1 and P_BD_2 honestly without tuning.
"""
from __future__ import annotations

import json
import math
import random
import sys
from typing import Any

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True


def _hasse_links_and_counts(rel: list[list[bool]]) -> tuple[int, int, int, int]:
    """Return (N_0, N_1, N_2, comparable_pairs) in O(N^3) via bitmask/list scan."""
    n = len(rel)
    n0 = 0
    n1 = 0
    n2 = 0
    comp = 0
    for u in range(n):
        row_u = rel[u]
        for v in range(n):
            if not row_u[v]:
                continue
            comp += 1
            k = 0
            for w in range(n):
                if row_u[w] and rel[w][v]:
                    k += 1
            if k == 0:
                n0 += 1
            elif k == 1:
                n1 += 1
            elif k == 2:
                n2 += 1
    return n0, n1, n2, comp


def bd_action_2d(rel: list[list[bool]]) -> float:
    """Exact 2D Benincasa-Dowker action S_BD = N - 2*N_0 + 4*N_1 - 2*N_2."""
    n = len(rel)
    n0, n1, n2, _ = _hasse_links_and_counts(rel)
    return float(n - 2 * n0 + 4 * n1 - 2 * n2)


def bd_action_2d_smeared(rel: list[list[bool]], eps: float = 0.25) -> float:
    """Surya (2012) epsilon-smeared 2D Benincasa-Dowker action."""
    n = len(rel)
    one_m = 1.0 - eps
    total = 0.0
    for u in range(n):
        row_u = rel[u]
        for v in range(n):
            if not row_u[v]:
                continue
            k = 0
            for w in range(n):
                if row_u[w] and rel[w][v]:
                    k += 1
            f_eps = (one_m ** k) * (
                1.0
                - 2.0 * eps * k / one_m
                + (eps * eps * k * (k - 1)) / (2.0 * one_m * one_m)
            )
            total += f_eps
    return 2.0 * eps * (n - 2.0 * eps * total)


def poset_height(rel: list[list[bool]]) -> int:
    """Exact chain height (number of elements in longest causal chain; antichain = 1)."""
    n = len(rel)
    if n == 0:
        return 0
    memo = [0] * n

    def longest_from(u: int) -> int:
        if memo[u] != 0:
            return memo[u]
        best = 1
        row_u = rel[u]
        for v in range(n):
            if row_u[v]:
                cand = 1 + longest_from(v)
                if cand > best:
                    best = cand
        memo[u] = best
        return best

    return max(longest_from(u) for u in range(n))


def myrheim_meyer_dim(ordering_fraction: float) -> float:
    """Invert f_2(d) = Gamma(d+1)*Gamma(d/2)/(2*Gamma(3d/2)) via bisection on d in [1, 8]."""
    if ordering_fraction >= 1.0:
        return 1.0
    if ordering_fraction <= 0.0:
        return 8.0

    def f2(d: float) -> float:
        return (math.gamma(d + 1.0) * math.gamma(0.5 * d)) / (2.0 * math.gamma(1.5 * d))

    lo, hi = 1.0, 8.0
    for _ in range(48):
        mid = 0.5 * (lo + hi)
        if f2(mid) > ordering_fraction:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _is_hasse_link(rel: list[list[bool]], u: int, v: int) -> bool:
    if not rel[u][v]:
        return False
    n = len(rel)
    for w in range(n):
        if rel[u][w] and rel[w][v]:
            return False
    return True


def _can_add_hasse_link(rel: list[list[bool]], u: int, v: int) -> bool:
    if u == v or rel[u][v] or rel[v][u]:
        return False
    n = len(rel)
    for w in range(n):
        if rel[w][u] and not rel[w][v]:
            return False
        if rel[v][w] and not rel[u][w]:
            return False
    return True


def _action(rel: list[list[bool]], smeared: bool, eps: float = 0.25) -> float:
    return bd_action_2d_smeared(rel, eps) if smeared else bd_action_2d(rel)


def run_bd_mcmc(
    n: int,
    beta: float,
    sweeps: int = 350,
    burn_in: int = 120,
    seed: int = 42,
    smeared: bool = False,
    eps: float = 0.25,
) -> dict[str, Any]:
    """Run exact symmetric Metropolis-Hastings MCMC on labeled N-element causal posets."""
    rng = random.Random(seed)
    rel = [[False] * n for _ in range(n)]
    cur_s = _action(rel, smeared=smeared, eps=eps)
    steps_per_sweep = n * (n - 1)
    total_pairs = n * (n - 1) // 2

    accepted = 0
    proposed = 0
    samples = 0
    sum_height = 0.0
    sum_kr = 0.0
    sum_f2 = 0.0
    sum_dmm = 0.0
    sum_s = 0.0

    for sweep in range(burn_in + sweeps):
        for _ in range(steps_per_sweep):
            u = rng.randrange(n)
            v = rng.randrange(n - 1)
            if v >= u:
                v += 1
            proposed += 1

            if rel[u][v]:
                if not _is_hasse_link(rel, u, v):
                    continue
                rel[u][v] = False
                new_s = _action(rel, smeared=smeared, eps=eps)
                delta_s = new_s - cur_s
                if delta_s <= 0.0 or rng.random() < math.exp(-beta * delta_s):
                    cur_s = new_s
                    accepted += 1
                else:
                    rel[u][v] = True
            else:
                if not _can_add_hasse_link(rel, u, v):
                    continue
                rel[u][v] = True
                new_s = _action(rel, smeared=smeared, eps=eps)
                delta_s = new_s - cur_s
                if delta_s <= 0.0 or rng.random() < math.exp(-beta * delta_s):
                    cur_s = new_s
                    accepted += 1
                else:
                    rel[u][v] = False

        if sweep >= burn_in and (sweep - burn_in) % 2 == 0:
            h = poset_height(rel)
            _, _, _, comp = _hasse_links_and_counts(rel)
            f2 = comp / total_pairs
            dmm = myrheim_meyer_dim(f2)
            samples += 1
            sum_height += h
            sum_kr += 1.0 if h <= 3 else 0.0
            sum_f2 += f2
            sum_dmm += dmm
            sum_s += cur_s

    return {
        "n": n,
        "beta": beta,
        "smeared": smeared,
        "samples": samples,
        "acceptance_rate": accepted / max(proposed, 1),
        "mean_height": sum_height / max(samples, 1),
        "kr_fraction": sum_kr / max(samples, 1),
        "mean_ordering_fraction": sum_f2 / max(samples, 1),
        "mean_d_mm": sum_dmm / max(samples, 1),
        "mean_action": sum_s / max(samples, 1),
    }


def run_all_bd_experiments() -> dict[str, Any]:
    betas = [0.0, 0.5, 1.0, 1.5, 2.0]
    unsmeared_10 = [run_bd_mcmc(10, b, sweeps=260, burn_in=100, seed=100 + int(b * 100), smeared=False) for b in betas]
    unsmeared_12 = [run_bd_mcmc(12, b, sweeps=220, burn_in=90, seed=200 + int(b * 100), smeared=False) for b in betas]
    smeared_10 = [run_bd_mcmc(10, b, sweeps=260, burn_in=100, seed=300 + int(b * 100), smeared=True, eps=0.25) for b in betas]

    b0_10 = unsmeared_10[0]
    b15_10 = unsmeared_10[3]
    b20_10 = unsmeared_10[4]
    b0_12 = unsmeared_12[0]
    b15_12 = unsmeared_12[3]
    b20_12 = unsmeared_12[4]

    p_bd_1_ok = (
        b15_10["kr_fraction"] < b0_10["kr_fraction"]
        and b15_12["kr_fraction"] < b0_12["kr_fraction"]
        and b15_10["acceptance_rate"] > 0.01
        and b15_12["acceptance_rate"] > 0.01
    )
    p_bd_2_ok = (
        1.6 <= b15_10["mean_d_mm"] <= 2.4
        and 1.6 <= b20_10["mean_d_mm"] <= 2.4
        and 1.6 <= b15_12["mean_d_mm"] <= 2.4
        and 1.6 <= b20_12["mean_d_mm"] <= 2.4
    )

    return {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "unsmeared_n10": unsmeared_10,
        "unsmeared_n12": unsmeared_12,
        "smeared_eps025_n10": smeared_10,
        "verdicts": {
            "P_BD_1": "SUPPORTED" if p_bd_1_ok else "DEFEATED",
            "P_BD_2": "SUPPORTED" if p_bd_2_ok else "DEFEATED",
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_all_bd_experiments(), indent=2))
