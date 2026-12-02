#!/usr/bin/env python3
"""Pure-stdlib Round-2 simulation core for `MC3-R2` (`experiments/multi-level-codes-lab/`).

Imports helpers from frozen Round-1 `sim_core.py` without modifying any Round-1 files.
"""
from __future__ import annotations

from collections import Counter
import itertools
import random
from typing import Any

import sim_core


def _run_iterated_mode(
    *,
    mode: str,
    seed: int,
    depth_k: int,
    alph_size: int,
    generations: int,
    sample_cap: int,
    primer_words: list[tuple[int, ...]],
    noise_rate: float,
) -> dict[str, float]:
    """Run one 40-generation iterated learning trajectory under one of three regimes:
    - `comp_pos_random`: position-specific atom tables, `sample_cap` uniform random draws;
    - `comp_pos_primer`: position-specific atom tables, `primer_words` + random draws (`cap` total);
    - `comp_shared_primer`: single position-shared `CompEncoder` nucleus, `primer_words` + random draws.
    """
    rng = random.Random(seed)
    all_states = list(itertools.product(range(alph_size), repeat=depth_k))
    ground = {w: w for w in all_states}

    if mode == "comp_shared_primer":
        shared_atom: list[int] = list(range(alph_size))
    else:
        pos_map: list[list[int]] = [list(range(alph_size)) for _ in range(depth_k)]

    use_primer = mode in ("comp_pos_primer", "comp_shared_primer")
    last_seen: set[tuple[int, ...]] = set()

    for _gen in range(generations):
        batch: list[tuple[int, ...]] = []
        if use_primer:
            batch.extend(primer_words[:sample_cap])
        while len(batch) < sample_cap:
            batch.append(rng.choice(all_states))
        last_seen = set(batch)

        if mode == "comp_shared_primer":
            shared_obs: list[Counter[int]] = [Counter() for _ in range(alph_size)]
            for w in batch:
                t_code = tuple(shared_atom[w[pos]] for pos in range(depth_k))
                y = sim_core._noisy_channel(rng, t_code, alph_size, noise_rate)
                for pos in range(depth_k):
                    shared_obs[w[pos]][y[pos]] += 1
            new_atom = [0] * alph_size
            for val in range(alph_size):
                if shared_obs[val]:
                    new_atom[val] = shared_obs[val].most_common(1)[0][0]
            shared_atom = new_atom
        else:
            pos_obs: list[list[Counter[int]]] = [
                [Counter() for _ in range(alph_size)] for _ in range(depth_k)
            ]
            for w in batch:
                t_code = tuple(pos_map[pos][w[pos]] for pos in range(depth_k))
                y = sim_core._noisy_channel(rng, t_code, alph_size, noise_rate)
                for pos in range(depth_k):
                    pos_obs[pos][w[pos]][y[pos]] += 1
            new_pos: list[list[int]] = [[0] * alph_size for _ in range(depth_k)]
            for pos in range(depth_k):
                for val in range(alph_size):
                    if pos_obs[pos][val]:
                        new_pos[pos][val] = pos_obs[pos][val].most_common(1)[0][0]
            pos_map = new_pos

    if mode == "comp_shared_primer":
        teacher = {w: tuple(shared_atom[w[pos]] for pos in range(depth_k)) for w in all_states}
    else:
        teacher = {w: tuple(pos_map[pos][w[pos]] for pos in range(depth_k)) for w in all_states}

    full_acc = sum(1 for w in all_states if teacher[w] == ground[w]) / len(all_states)
    unseen = [w for w in all_states if w not in last_seen]
    unseen_acc = (
        sum(1 for w in unseen if teacher[w] == ground[w]) / len(unseen) if unseen else full_acc
    )
    return {"full_acc": full_acc, "unseen_acc": unseen_acc}


def run_exp_b2_primer(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Compare random sampling vs. position-specific primer vs. position-shared nucleus."""
    primers = [tuple(w) for w in cfg["primer_words"]]
    modes = ("comp_pos_random", "comp_pos_primer", "comp_shared_primer")
    rows: list[dict[str, Any]] = []
    lookup: dict[str, dict[str, float]] = {}

    for noise in cfg["noise_rates"]:
        summary: dict[str, float] = {"noise_rate": noise, "sample_cap": cfg["sample_cap"]}
        for mi, mode in enumerate(modes):
            runs = [
                _run_iterated_mode(
                    mode=mode,
                    seed=50000 + 1000 * mi + int(round(noise * 1000)) + s,
                    depth_k=cfg["depth_k"],
                    alph_size=cfg["alphabet_m_plus_1"],
                    generations=cfg["generations"],
                    sample_cap=cfg["sample_cap"],
                    primer_words=primers,
                    noise_rate=noise,
                )
                for s in seeds
            ]
            summary[f"{mode}_full_mean"] = sim_core._mean([r["full_acc"] for r in runs])
            summary[f"{mode}_full_std"] = sim_core._stdev([r["full_acc"] for r in runs])
            summary[f"{mode}_unseen_mean"] = sim_core._mean([r["unseen_acc"] for r in runs])
        rows.append(summary)
        lookup[f"{noise}"] = summary

    return {"grid": rows, "lookup": lookup}


def run_exp_c2_probe_regimes(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Test all 3 probed regimes at fixed bias b = 0.35 + unprobed G=100 discrete knife-edge."""
    probe_rows: list[dict[str, Any]] = []
    probe_lookup: dict[str, dict[str, float]] = {}

    for kappa in cfg["probe_kappas"]:
        runs = [
            sim_core.simulate_cheap_talk_game(
                seed=60000 + int(round(kappa * 1000)) + s,
                grid_size=cfg["grid_size"],
                num_symbols=cfg["num_symbols"],
                max_iters=cfg["max_iters"],
                bias=cfg["fixed_bias"],
                probe_prob=kappa / cfg["probe_penalty"] if kappa > 0 else 0.0,
                probe_penalty=cfg["probe_penalty"] if kappa > 0 else 0.0,
            )
            for s in seeds
        ]
        entry = {
            "kappa": kappa,
            "mse_mean": sim_core._mean([r["mse"] for r in runs]),
            "mse_std": sim_core._stdev([r["mse"] for r in runs]),
            "active_mean": sim_core._mean([r["active_symbols"] for r in runs]),
            "active_std": sim_core._stdev([r["active_symbols"] for r in runs]),
        }
        probe_rows.append(entry)
        probe_lookup[f"{kappa}"] = entry

    knife_rows: list[dict[str, Any]] = []
    knife_lookup: dict[str, dict[str, float]] = {}
    for b in cfg["discrete_knife_edge_biases"]:
        runs = [
            sim_core.simulate_cheap_talk_game(
                seed=70000 + int(round(b * 1000)) + s,
                grid_size=cfg["grid_size"],
                num_symbols=cfg["num_symbols"],
                max_iters=cfg["max_iters"],
                bias=b,
                probe_prob=0.0,
                probe_penalty=0.0,
            )
            for s in seeds
        ]
        entry = {
            "bias": b,
            "mse_mean": sim_core._mean([r["mse"] for r in runs]),
            "mse_std": sim_core._stdev([r["mse"] for r in runs]),
            "active_mean": sim_core._mean([r["active_symbols"] for r in runs]),
            "active_std": sim_core._stdev([r["active_symbols"] for r in runs]),
        }
        knife_rows.append(entry)
        knife_lookup[f"{b}"] = entry

    return {
        "probe_sweep": {"grid": probe_rows, "lookup": probe_lookup},
        "knife_edge": {"grid": knife_rows, "lookup": knife_lookup},
    }
