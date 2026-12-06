"""Pure-stdlib multi-generation Corpus <-> Model co-evolution simulator (`WM4`).

Zero external dependencies, zero `assert` statements in runtime paths (`python3 -B -O` safe).
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Any

NUM_CONCEPTS = 24
CORE_COUNT = 16
TAIL_START = 16
HORIZON = 50
SAMPLE_SIZE = 120

RESERVE_INIT = 12.0
RESERVE_FLOOR = 1.0
VIABLE_DELTA = 0.30
MODEL_EPS = 0.03
WORLD_VW = 0.03


def _normalize(vec: list[float]) -> list[float]:
    total = sum(max(0.0, v) for v in vec)
    if total <= 0.0:
        n = len(vec)
        return [1.0 / n for _ in range(n)]
    return [max(0.0, v) / total for v in vec]


def tv_distance(p: list[float], q: list[float]) -> float:
    return 0.5 * sum(abs(a - b) for a, b in zip(p, q))


def _world_distribution(gen: int) -> list[float]:
    """Non-stationary world distribution with fixed core + shifting emerging anomaly."""
    weights = [0.0 for _ in range(NUM_CONCEPTS)]
    # Core concepts carry base mass ~0.82 with gentle periodic drift (~0.03 TV/gen)
    phase = 0.08 * math.sin(0.45 * gen)
    for i in range(CORE_COUNT):
        base = 1.0 + (0.25 if i < 6 else -0.10)
        wave = phase if (i % 2 == 0) else -phase
        weights[i] = max(0.2, base + wave)
    core_norm = _normalize(weights[:CORE_COUNT])

    # Tail / emerging concepts carry ~0.18 mass, with one active critical anomaly rotating every 12 gens
    active_tail = TAIL_START + ((gen // 12) % (NUM_CONCEPTS - TAIL_START))
    tail_weights = [0.012 for _ in range(NUM_CONCEPTS - TAIL_START)]
    tail_weights[active_tail - TAIL_START] = 0.085
    tail_norm = _normalize(tail_weights)

    out = [0.82 * c for c in core_norm] + [0.18 * t for t in tail_norm]
    return _normalize(out)


def _active_anomaly_index(gen: int) -> int:
    return TAIL_START + ((gen // 12) % (NUM_CONCEPTS - TAIL_START))


def _model_operator(
    dist: list[float],
    rng: random.Random,
    protected_indices: set[int] | None = None,
) -> list[float]:
    """Single-generation Train->Generate operator Phi(C_n):
    1. Finite sample truncation (M = 120);
    2. Alignment/mode sharpening (alpha = 1.16) that favors high-frequency core & drops thin tails
       unless anchored in `protected_indices`;
    3. Bounded per-gen drift (~MODEL_EPS).
    """
    counts = [0 for _ in range(NUM_CONCEPTS)]
    cdf = []
    acc = 0.0
    for w in dist:
        acc += w
        cdf.append(acc)
    for _ in range(SAMPLE_SIZE):
        u = rng.random()
        idx = NUM_CONCEPTS - 1
        for i, c in enumerate(cdf):
            if u <= c:
                idx = i
                break
        counts[idx] += 1

    # Tail truncation + sharpening (anchored concepts retain gentle support)
    protected = protected_indices or set()
    sharpened = []
    for i, c in enumerate(counts):
        if c <= 1 and i >= TAIL_START and i not in protected:
            sharpened.append(0.0)
        elif i in protected:
            p_hat = max(dist[i], c / SAMPLE_SIZE)
            sharpened.append(p_hat)
        else:
            p_hat = c / SAMPLE_SIZE
            sharpened.append(p_hat ** 1.16)
    return _normalize(sharpened)


@dataclass(frozen=True)
class ArmConfig:
    arm_id: str
    rho: float
    static_archive_weight: float = 0.0
    noise_rate: float = 0.0
    surprise_routing: bool = False
    grounded_routing: bool = False
    receipt_lag: int = 0
    forged_receipt_rate: float = 0.0


def run_episode(cfg: ArmConfig, seed: int) -> dict[str, Any]:
    rng = random.Random(seed)
    p0 = _world_distribution(0)
    corpus = list(p0)
    reserve = RESERVE_INIT
    spurious_vocab = 0
    promoted_anomalies: set[int] = set()
    pending_receipts: list[tuple[int, int, bool]] = []  # (ready_gen, anomaly_idx, genuine)

    collapsed = False
    collapse_gen: int | None = None
    tv_series: list[float] = []
    reserve_series: list[float] = []
    tail_support_series: list[int] = []
    receipt_mismatch_steps: list[int] = []
    verified_promotions: list[dict[str, Any]] = []

    for gen in range(HORIZON):
        pw = _world_distribution(gen)
        active_anom = _active_anomaly_index(gen)
        tv_err = tv_distance(corpus, pw)
        tail_alive = sum(1 for i in range(TAIL_START, NUM_CONCEPTS) if corpus[i] > 0.004)

        # Deliver delayed receipts
        ready = [item for item in pending_receipts if item[0] <= gen]
        pending_receipts = [item for item in pending_receipts if item[0] > gen]
        for _rgen, a_idx, genuine in ready:
            if genuine:
                promoted_anomalies.add(a_idx)
                verified_promotions.append(
                    {"gen": gen, "anomaly_idx": a_idx, "glyph": f"异{a_idx}"}
                )
            else:
                spurious_vocab += 1

        # Compute drawdown at generation gen
        draw = max(0.0, tv_err - 0.10) * 1.45
        anom_covered = (corpus[active_anom] >= 0.025) or (active_anom in promoted_anomalies)
        if not anom_covered:
            draw += 0.32
        if spurious_vocab > 0:
            draw += 0.08 * spurious_vocab

        # Slight endogenous renewal inside viable tracking cone
        renewal = 0.08 if tv_err <= 0.15 else 0.0
        reserve = reserve - draw + renewal

        tv_series.append(round(tv_err, 6))
        reserve_series.append(round(reserve, 6))
        tail_support_series.append(tail_alive)
        receipt_mismatch_steps.append(1 if tv_err > VIABLE_DELTA else 0)

        if reserve < RESERVE_FLOOR and not collapsed:
            collapsed = True
            collapse_gen = gen

        # Construct next generation corpus C_{gen+1}
        protected = promoted_anomalies if cfg.grounded_routing else None
        phi_c = _model_operator(corpus, rng, protected_indices=protected)
        noise_vec = [0.0 for _ in range(NUM_CONCEPTS)]
        if cfg.noise_rate > 0.0:
            noise_idx = TAIL_START + rng.randrange(NUM_CONCEPTS - TAIL_START)
            noise_vec[noise_idx] = 1.0

        if cfg.static_archive_weight > 0.0:
            w_arch = cfg.static_archive_weight
            next_c = [
                w_arch * p0[i] + (1.0 - w_arch) * phi_c[i]
                for i in range(NUM_CONCEPTS)
            ]
        elif cfg.surprise_routing:
            # Amplifies rare tail tokens & noise without world provenance
            raw_mix = [
                cfg.rho * pw[i]
                + max(0.0, 1.0 - cfg.rho - cfg.noise_rate) * phi_c[i]
                + cfg.noise_rate * noise_vec[i]
                for i in range(NUM_CONCEPTS)
            ]
            # Upweight surprising rare bins (low corpus[i], nonzero raw_mix[i])
            boosted = []
            for i in range(NUM_CONCEPTS):
                if i >= TAIL_START and raw_mix[i] > 0.002:
                    surprise = 1.0 / max(0.008, corpus[i])
                    boosted.append(raw_mix[i] * min(8.0, 0.25 * surprise))
                    if noise_vec[i] > 0.0:
                        spurious_vocab += 1
                else:
                    boosted.append(raw_mix[i])
            next_c = _normalize(boosted)
        elif cfg.grounded_routing:
            # Provenance-isolated low-bandwidth counterexample routing + world receipt gate.
            # Strictly obeys `cfg.rho` fresh-world bandwidth budget (no extra world mass).
            residual_vec = [max(0.0, pw[i] - phi_c[i]) for i in range(NUM_CONCEPTS)]
            if active_anom not in promoted_anomalies:
                residual_vec[active_anom] = residual_vec[active_anom] + pw[active_anom]
            targeted_pw = _normalize(residual_vec)

            # Schedule receipt for observed world anomaly
            if cfg.forged_receipt_rate > 0.0 and rng.random() < cfg.forged_receipt_rate:
                # Forged receipt passes off spurious noise bin as genuine anomaly
                forged_idx = TAIL_START + rng.randrange(NUM_CONCEPTS - TAIL_START)
                pending_receipts.append((gen + cfg.receipt_lag, forged_idx, False))
            else:
                pending_receipts.append((gen + cfg.receipt_lag, active_anom, True))

            # Provenance filter strips unanchored noise_vec when genuine receipts dominate;
            # forged receipts leak into synthetic boost
            accepted_noise = 0.0
            if cfg.forged_receipt_rate > 0.0:
                accepted_noise = cfg.noise_rate * cfg.forged_receipt_rate

            mix = [
                cfg.rho * targeted_pw[i]
                + max(0.0, 1.0 - cfg.rho - accepted_noise) * phi_c[i]
                + accepted_noise * noise_vec[i]
                for i in range(NUM_CONCEPTS)
            ]
            next_c = _normalize(mix)
        else:
            # Standard uniform refresh + optional unflagged pool noise
            next_c = [
                cfg.rho * pw[i]
                + max(0.0, 1.0 - cfg.rho - cfg.noise_rate) * phi_c[i]
                + cfg.noise_rate * noise_vec[i]
                for i in range(NUM_CONCEPTS)
            ]
            next_c = _normalize(next_c)

        corpus = next_c

    return {
        "arm_id": cfg.arm_id,
        "seed": seed,
        "collapsed": collapsed,
        "collapse_gen": collapse_gen,
        "final_tv": tv_series[-1],
        "max_tv": max(tv_series),
        "final_reserve": reserve_series[-1],
        "min_reserve": min(reserve_series),
        "final_tail_support": tail_support_series[-1],
        "spurious_vocab": spurious_vocab,
        "promoted_count": len(promoted_anomalies),
        "mismatch_steps": receipt_mismatch_steps,
        "verified_promotions": verified_promotions[:4],
    }
