#!/usr/bin/env python3
"""Pure-stdlib simulation core for Row MC3 (`experiments/multi-level-codes-lab/`).

AI-written (3 December 2026). Implements three reproducible evolutionary/strategic
communication experiments without external dependencies:
  - Experiment A: Multi-community semantic decoupling phase transition & SharedCodes lock-in.
  - Experiment B: Iterated learning bottleneck & error-threshold collapse vs. compositionality.
  - Experiment C: Continuous [0, 1] Crawford-Sobel cheap-talk collapse & threshold-probe audit.
"""
from __future__ import annotations

from collections import Counter
import itertools
import math
import random
from typing import Any


def _mean(vals: list[float]) -> float:
    return sum(vals) / len(vals) if vals else 0.0


def _stdev(vals: list[float]) -> float:
    if len(vals) < 2:
        return 0.0
    m = _mean(vals)
    return math.sqrt(sum((x - m) ** 2 for x in vals) / (len(vals) - 1))


# ---------------------------------------------------------------------------
# Experiment A: Multi-Community Semantic Decoupling & Lock-In
# ---------------------------------------------------------------------------

def simulate_decoupling_trajectory(
    *,
    seed: int,
    communities: int,
    agents_per_community: int,
    generations: int,
    surf_init: float,
    sem_init: float,
    drift_loss: float,
    decoupled_step: float,
    cross_freq: float,
    coord_bonus: float,
    fermi_beta: float,
    mutation_rate: float,
    init_decoupled_frac: float,
) -> dict[str, Any]:
    """Run pairwise-Fermi multi-community evolutionary selection between surface-bound (0)
    and semantically decoupled (1) communication protocols."""
    rng = random.Random(seed)
    n_total = communities * agents_per_community
    # Each community starts with round(init * N_g) decoupled agents.
    k0 = round(init_decoupled_frac * agents_per_community)
    groups: list[list[int]] = []
    for _ in range(communities):
        pop = [1] * k0 + [0] * (agents_per_community - k0)
        rng.shuffle(pop)
        groups.append(pop)

    surf_burden = surf_init + cross_freq * drift_loss
    dec_burden = sem_init + cross_freq * decoupled_step

    for _gen in range(generations):
        # Compute per-community decoupled fractions for local coordination matching.
        comm_frac = [sum(g) / agents_per_community for g in groups]
        # Perform n_total asynchronous Fermi imitation updates + small mutation.
        for _step in range(n_total):
            gi = rng.randrange(communities)
            ai = rng.randrange(agents_per_community)
            pi = groups[gi][ai]

            # Model mostly intra-community imitation with occasional cross-community copying.
            gj = gi if rng.random() < 0.85 else rng.randrange(communities)
            aj = rng.randrange(agents_per_community)
            pj = groups[gj][aj]

            if pi != pj:
                fi_local = comm_frac[gi] if pi == 1 else (1.0 - comm_frac[gi])
                fj_local = comm_frac[gj] if pj == 1 else (1.0 - comm_frac[gj])
                ui = -(dec_burden if pi == 1 else surf_burden) + coord_bonus * fi_local
                uj = -(dec_burden if pj == 1 else surf_burden) + coord_bonus * fj_local
                diff = max(-40.0, min(40.0, fermi_beta * (uj - ui)))
                prob_copy = 1.0 / (1.0 + math.exp(-diff))
                if rng.random() < prob_copy:
                    # Update community fraction incrementally.
                    groups[gi][ai] = pj
                    comm_frac[gi] += (pj - pi) / agents_per_community

            if rng.random() < mutation_rate:
                old = groups[gi][ai]
                new = 1 - old
                groups[gi][ai] = new
                comm_frac[gi] += (new - old) / agents_per_community

    final_decoupled = sum(sum(g) for g in groups) / n_total
    return {
        "final_decoupled_share": final_decoupled,
        "surf_burden": surf_burden,
        "dec_burden": dec_burden,
    }


def run_exp_a_decoupling(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Run full grid + lock-in hysteresis stress test for Experiment A."""
    grid_summary: list[dict[str, Any]] = []
    lookup: dict[tuple[float, float], float] = {}

    for drift in cfg["drift_losses"]:
        for lam in cfg["cross_freqs"]:
            finals = [
                simulate_decoupling_trajectory(
                    seed=10000 * int(drift * 10) + 100 * int(lam * 10) + s,
                    communities=cfg["communities"],
                    agents_per_community=cfg["agents_per_community"],
                    generations=cfg["generations"],
                    surf_init=cfg["surf_init"],
                    sem_init=cfg["sem_init"],
                    drift_loss=drift,
                    decoupled_step=cfg["decoupled_step"],
                    cross_freq=lam,
                    coord_bonus=cfg["coord_bonus"],
                    fermi_beta=cfg["fermi_beta"],
                    mutation_rate=cfg["mutation_rate"],
                    init_decoupled_frac=0.5,
                )["final_decoupled_share"]
                for s in seeds
            ]
            m = _mean(finals)
            lookup[(drift, lam)] = m
            grid_summary.append(
                {
                    "drift_loss": drift,
                    "cross_freq": lam,
                    "mean_final_decoupled": m,
                    "std_final_decoupled": _stdev(finals),
                }
            )

    lt = cfg["lockin_test"]
    lock_results: dict[str, Any] = {}
    for label, init_val in (
        ("balanced", lt["init_balanced"]),
        ("locked_surface", lt["init_locked_surface"]),
    ):
        vals = [
            simulate_decoupling_trajectory(
                seed=90000 + (0 if label == "balanced" else 500) + s,
                communities=cfg["communities"],
                agents_per_community=cfg["agents_per_community"],
                generations=cfg["generations"],
                surf_init=cfg["surf_init"],
                sem_init=cfg["sem_init"],
                drift_loss=lt["drift_loss"],
                decoupled_step=cfg["decoupled_step"],
                cross_freq=lt["cross_freq"],
                coord_bonus=cfg["coord_bonus"],
                fermi_beta=cfg["fermi_beta"],
                mutation_rate=cfg["mutation_rate"],
                init_decoupled_frac=init_val,
            )["final_decoupled_share"]
            for s in seeds
        ]
        lock_results[label] = {
            "init_decoupled_frac": init_val,
            "mean_final_decoupled": _mean(vals),
            "std_final_decoupled": _stdev(vals),
        }

    return {
        "grid": grid_summary,
        "lookup": {f"{d}|{l}": v for (d, l), v in lookup.items()},
        "lockin_test": lock_results,
    }


# ---------------------------------------------------------------------------
# Experiment B: Iterated Learning Bottleneck & Error-Threshold Wall
# ---------------------------------------------------------------------------

def _noisy_channel(
    rng: random.Random, code: tuple[int, ...], alph_size: int, noise_rate: float
) -> tuple[int, ...]:
    out = []
    for sym in code:
        if rng.random() < noise_rate:
            choices = [c for c in range(alph_size) if c != sym]
            out.append(rng.choice(choices))
        else:
            out.append(sym)
    return tuple(out)


def simulate_iterated_learning(
    *,
    seed: int,
    depth_k: int,
    alph_size: int,
    generations: int,
    sample_cap: int,
    noise_rate: float,
) -> dict[str, float]:
    """Compare flat memorizer vs. compositional learner over T iterated generations."""
    rng = random.Random(seed)
    all_states = list(itertools.product(range(alph_size), repeat=depth_k))
    ground = {w: w for w in all_states}

    flat_teacher = dict(ground)
    # Compositional teacher encodes position-by-position atom map[pos][val] -> symbol
    comp_map: list[list[int]] = [list(range(alph_size)) for _ in range(depth_k)]

    last_flat_seen: set[tuple[int, ...]] = set()
    last_comp_seen: set[tuple[int, ...]] = set()

    for _gen in range(generations):
        # 1. Flat memorizer learns from sample_cap draws of flat_teacher
        flat_obs: dict[tuple[int, ...], Counter[tuple[int, ...]]] = {}
        global_counts: Counter[tuple[int, ...]] = Counter()
        last_flat_seen = set()
        for _ in range(sample_cap):
            w = rng.choice(all_states)
            y = _noisy_channel(rng, flat_teacher[w], alph_size, noise_rate)
            last_flat_seen.add(w)
            flat_obs.setdefault(w, Counter())[y] += 1
            global_counts[y] += 1
        fallback = global_counts.most_common(1)[0][0] if global_counts else (0,) * depth_k
        flat_student: dict[tuple[int, ...], tuple[int, ...]] = {}
        for w in all_states:
            if w in flat_obs:
                flat_student[w] = flat_obs[w].most_common(1)[0][0]
            else:
                flat_student[w] = fallback
        flat_teacher = flat_student

        # 2. Compositional learner learns per-position atomic map from sample_cap draws
        pos_obs: list[list[Counter[int]]] = [
            [Counter() for _ in range(alph_size)] for _ in range(depth_k)
        ]
        last_comp_seen = set()
        for _ in range(sample_cap):
            w = rng.choice(all_states)
            t_code = tuple(comp_map[pos][w[pos]] for pos in range(depth_k))
            y = _noisy_channel(rng, t_code, alph_size, noise_rate)
            last_comp_seen.add(w)
            for pos in range(depth_k):
                pos_obs[pos][w[pos]][y[pos]] += 1
        new_map: list[list[int]] = [[0] * alph_size for _ in range(depth_k)]
        for pos in range(depth_k):
            for val in range(alph_size):
                if pos_obs[pos][val]:
                    new_map[pos][val] = pos_obs[pos][val].most_common(1)[0][0]
                else:
                    # Unobserved atom falls back to default symbol 0
                    new_map[pos][val] = 0
        comp_map = new_map

    # Score generation-T alignment against ground truth (or preserved distinctiveness / exactness)
    # Note: ground is the inherited language; accuracy measures exact preservation from gen 0.
    flat_full = sum(1 for w in all_states if flat_teacher[w] == ground[w]) / len(all_states)
    flat_unseen_states = [w for w in all_states if w not in last_flat_seen]
    flat_unseen = (
        sum(1 for w in flat_unseen_states if flat_teacher[w] == ground[w]) / len(flat_unseen_states)
        if flat_unseen_states
        else flat_full
    )

    comp_teacher = {w: tuple(comp_map[pos][w[pos]] for pos in range(depth_k)) for w in all_states}
    comp_full = sum(1 for w in all_states if comp_teacher[w] == ground[w]) / len(all_states)
    comp_unseen_states = [w for w in all_states if w not in last_comp_seen]
    comp_unseen = (
        sum(1 for w in comp_unseen_states if comp_teacher[w] == ground[w]) / len(comp_unseen_states)
        if comp_unseen_states
        else comp_full
    )

    return {
        "flat_full_acc": flat_full,
        "flat_unseen_acc": flat_unseen,
        "comp_full_acc": comp_full,
        "comp_unseen_acc": comp_unseen,
    }


def run_exp_b_bottleneck(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Run sample_cap x noise_rate grid for Experiment B."""
    rows: list[dict[str, Any]] = []
    lookup: dict[str, dict[str, float]] = {}

    for cap in cfg["sample_caps"]:
        for noise in cfg["noise_rates"]:
            runs = [
                simulate_iterated_learning(
                    seed=20000 + 100 * cap + int(noise * 1000) + s,
                    depth_k=cfg["depth_k"],
                    alph_size=cfg["alphabet_m_plus_1"],
                    generations=cfg["generations"],
                    sample_cap=cap,
                    noise_rate=noise,
                )
                for s in seeds
            ]
            entry = {
                "sample_cap": cap,
                "noise_rate": noise,
                "flat_full_mean": _mean([r["flat_full_acc"] for r in runs]),
                "flat_unseen_mean": _mean([r["flat_unseen_acc"] for r in runs]),
                "comp_full_mean": _mean([r["comp_full_acc"] for r in runs]),
                "comp_unseen_mean": _mean([r["comp_unseen_acc"] for r in runs]),
                "comp_full_std": _stdev([r["comp_full_acc"] for r in runs]),
            }
            rows.append(entry)
            lookup[f"{cap}|{noise}"] = entry
    return {"grid": rows, "lookup": lookup}


# ---------------------------------------------------------------------------
# Experiment C: Continuous [0, 1] Strategic Cheap-Talk & Private Probe
# ---------------------------------------------------------------------------

def simulate_cheap_talk_game(
    *,
    seed: int,
    grid_size: int,
    num_symbols: int,
    max_iters: int,
    bias: float,
    probe_prob: float,
    probe_penalty: float,
) -> dict[str, float]:
    """Simulate iterative best-response cheap-talk equilibrium on [0, 1].

    When probe_prob > 0, each communication step includes an unannounced binary
    threshold check c ~ Uniform[0, 1] comparing true state s >= c against decoded
    action a(m) >= c (firing with probability |a(m) - s|), penalizing mismatch
    by probe_penalty (direct continuous realization of PerformativeRecognition).
    """
    rng = random.Random(seed)
    states = [(i + 0.5) / grid_size for i in range(grid_size)]
    # Initialize sender randomly across symbols to avoid degenerate single-symbol start.
    sender = [rng.randrange(num_symbols) for _ in range(grid_size)]

    for _it in range(max_iters):
        fibers: list[list[float]] = [[] for _ in range(num_symbols)]
        for i, m in enumerate(sender):
            fibers[m].append(states[i])
        active_actions = [_mean(f) for f in fibers if f]
        fallback_act = active_actions[0] if active_actions else 0.5
        actions = [_mean(f) if f else fallback_act for f in fibers]

        new_sender = list(sender)
        changed = False
        for i, s in enumerate(states):
            best_m = sender[i]
            best_loss = float("inf")
            # Evaluate unique active actions plus current choice to prevent uncalibrated off-path noise.
            candidate_msgs = [m for m in range(num_symbols) if fibers[m]]
            if best_m not in candidate_msgs:
                candidate_msgs.append(best_m)
            for m in candidate_msgs:
                a = actions[m]
                loss = (a - (s + bias)) ** 2
                if probe_prob > 0.0:
                    loss += probe_prob * probe_penalty * abs(a - s)
                if loss + 1e-12 < best_loss:
                    best_loss = loss
                    best_m = m
            if best_m != sender[i]:
                new_sender[i] = best_m
                changed = True
        sender = new_sender
        if not changed:
            break

    fibers = [[] for _ in range(num_symbols)]
    for i, m in enumerate(sender):
        fibers[m].append(states[i])
    actions = [_mean(f) if f else 0.5 for f in fibers]
    mse = _mean([(actions[sender[i]] - states[i]) ** 2 for i in range(grid_size)])
    active_count = sum(1 for f in fibers if f)
    return {"mse": mse, "active_symbols": float(active_count)}


def run_exp_c_strategic_collapse(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Run unprobed vs. probed strategic signaling across bias grid."""
    rows: list[dict[str, Any]] = []
    lookup: dict[str, dict[str, float]] = {}

    for b in cfg["biases"]:
        unprobed = [
            simulate_cheap_talk_game(
                seed=30000 + int(round(b * 1000)) + s,
                grid_size=cfg["grid_size"],
                num_symbols=cfg["num_symbols"],
                max_iters=cfg["max_iters"],
                bias=b,
                probe_prob=0.0,
                probe_penalty=0.0,
            )
            for s in seeds
        ]
        probed = [
            simulate_cheap_talk_game(
                seed=40000 + int(round(b * 1000)) + s,
                grid_size=cfg["grid_size"],
                num_symbols=cfg["num_symbols"],
                max_iters=cfg["max_iters"],
                bias=b,
                probe_prob=cfg["probe_prob"],
                probe_penalty=cfg["probe_penalty"],
            )
            for s in seeds
        ]
        entry = {
            "bias": b,
            "unprobed_mse_mean": _mean([r["mse"] for r in unprobed]),
            "unprobed_mse_std": _stdev([r["mse"] for r in unprobed]),
            "unprobed_active_mean": _mean([r["active_symbols"] for r in unprobed]),
            "probed_mse_mean": _mean([r["mse"] for r in probed]),
            "probed_mse_std": _stdev([r["mse"] for r in probed]),
            "probed_active_mean": _mean([r["active_symbols"] for r in probed]),
        }
        rows.append(entry)
        lookup[f"{b}"] = entry
    return {"grid": rows, "lookup": lookup}
