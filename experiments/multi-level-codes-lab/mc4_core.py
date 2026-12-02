#!/usr/bin/env python3
"""Core intervention simulations and cross-domain real-world benchmarks for Row MC4.

Pure Python standard library (`-O`-safe, deterministic under explicit seeds). Implements:
1. Exp B Atomic-Basis Coverage Intervention (3 canonical orthogonal anchors within exact cap=9).
2. Exp C Probe-Strength Sweep Across 2b & Absorbing 1-Message Trap Escape.
3. Real-Bio: Exact Standard IUPAC 64-Codon Genetic Code Error-Minimization Test (2,000 nulls).
4. Real-Unicode-CJK: Official Unicode 18.0 Unihan_Variants Quotient + ISO 639-3 / ISO 15924 Ratio.
5. Real-AI-RL: Pure-Python REINFORCE Factored vs. Flat Generalization & Biased Cheap-Talk Probes.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import itertools
import math
from pathlib import Path
import random
from typing import Any

import sim_core


def _mean(xs: list[float]) -> float:
    return sum(xs) / len(xs)


def _stdev(xs: list[float]) -> float:
    if len(xs) < 2:
        return 0.0
    m = _mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / len(xs))


def _softmax(logits: list[float]) -> list[float]:
    mx = max(logits)
    exps = [math.exp(v - mx) for v in logits]
    s = sum(exps)
    return [e / s for e in exps]


def _sample_categorical(rng: random.Random, probs: list[float]) -> int:
    u = rng.random()
    acc = 0.0
    for idx, p in enumerate(probs):
        acc += p
        if u <= acc:
            return idx
    return len(probs) - 1


# ---------------------------------------------------------------------------
# 1. Exp B: Atomic-Basis Coverage Intervention (MC3 Failure Resolution)
# ---------------------------------------------------------------------------

def simulate_covered_iterated_learning(
    *,
    seed: int,
    depth_k: int,
    alph_size: int,
    generations: int,
    sample_cap: int,
    canonical_anchors: list[tuple[int, ...]],
    noise_rate: float,
) -> dict[str, float]:
    """Run 40-gen iterated learning with canonical orthogonal anchors inside sample_cap."""
    rng = random.Random(seed)
    all_states = list(itertools.product(range(alph_size), repeat=depth_k))
    ground = {w: w for w in all_states}
    comp_map: list[list[int]] = [list(range(alph_size)) for _ in range(depth_k)]
    random_slots = max(0, sample_cap - len(canonical_anchors))
    last_seen: set[tuple[int, ...]] = set()

    for _gen in range(generations):
        pos_obs: list[list[Counter[int]]] = [
            [Counter() for _ in range(alph_size)] for _ in range(depth_k)
        ]
        last_seen = set()
        batch = list(canonical_anchors) + [rng.choice(all_states) for _ in range(random_slots)]
        for w in batch:
            t_code = tuple(comp_map[pos][w[pos]] for pos in range(depth_k))
            y = sim_core._noisy_channel(rng, t_code, alph_size, noise_rate)
            last_seen.add(w)
            for pos in range(depth_k):
                pos_obs[pos][w[pos]][y[pos]] += 1
        new_map: list[list[int]] = [[0] * alph_size for _ in range(depth_k)]
        for pos in range(depth_k):
            for val in range(alph_size):
                if pos_obs[pos][val]:
                    new_map[pos][val] = pos_obs[pos][val].most_common(1)[0][0]
                else:
                    new_map[pos][val] = 0
        comp_map = new_map

    comp_teacher = {w: tuple(comp_map[pos][w[pos]] for pos in range(depth_k)) for w in all_states}
    comp_full = sum(1 for w in all_states if comp_teacher[w] == ground[w]) / len(all_states)
    unseen = [w for w in all_states if w not in last_seen]
    comp_unseen = (
        sum(1 for w in unseen if comp_teacher[w] == ground[w]) / len(unseen) if unseen else comp_full
    )
    comp_injectivity = len(set(comp_teacher.values())) / len(all_states)
    return {
        "comp_full_acc": comp_full,
        "comp_unseen_acc": comp_unseen,
        "comp_injectivity": comp_injectivity,
    }


def run_exp_b_coverage_intervention(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Sweep noise rates comparing uncovered MC3 vs. canonical atomic-covered MC4."""
    anchors = [tuple(a) for a in cfg["canonical_anchors"]]
    rows: list[dict[str, Any]] = []
    lookup: dict[str, dict[str, float]] = {}

    for noise in cfg["noise_rates"]:
        runs_cov = [
            simulate_covered_iterated_learning(
                seed=41000 + int(round(noise * 1000)) + s,
                depth_k=cfg["depth_k"],
                alph_size=cfg["alphabet_m_plus_1"],
                generations=cfg["generations"],
                sample_cap=cfg["sample_cap"],
                canonical_anchors=anchors,
                noise_rate=noise,
            )
            for s in seeds
        ]
        runs_uncov = [
            sim_core.simulate_iterated_learning(
                seed=41000 + int(round(noise * 1000)) + s,
                depth_k=cfg["depth_k"],
                alph_size=cfg["alphabet_m_plus_1"],
                generations=cfg["generations"],
                sample_cap=cfg["sample_cap"],
                noise_rate=noise,
            )
            for s in seeds
        ]
        row = {
            "sample_cap": cfg["sample_cap"],
            "noise_rate": noise,
            "uncovered_comp_full_mean": _mean([r["comp_full_acc"] for r in runs_uncov]),
            "covered_comp_full_mean": _mean([r["comp_full_acc"] for r in runs_cov]),
            "covered_comp_full_std": _stdev([r["comp_full_acc"] for r in runs_cov]),
            "covered_comp_unseen_mean": _mean([r["comp_unseen_acc"] for r in runs_cov]),
            "covered_injectivity_mean": _mean([r["comp_injectivity"] for r in runs_cov]),
        }
        rows.append(row)
        lookup[str(noise)] = row
    return {"grid": rows, "lookup": lookup}


# ---------------------------------------------------------------------------
# 2. Exp C: Probe Sweep Across 2b & Absorbing 1-Message Trap Escape
# ---------------------------------------------------------------------------

def simulate_cheap_talk_with_init(
    *,
    seed: int,
    grid_size: int,
    num_symbols: int,
    max_iters: int,
    bias: float,
    probe_eff: float,
    pooled_init: bool = False,
    explore_eps: float = 0.0,
) -> dict[str, float]:
    """Cheap-talk equilibrium sweep supporting random vs. pooled init and optional exploration."""
    rng = random.Random(seed)
    states = [(i + 0.5) / grid_size for i in range(grid_size)]
    sender = [0] * grid_size if pooled_init else [rng.randrange(num_symbols) for _ in range(grid_size)]

    for it in range(max_iters):
        if explore_eps > 0.0 and it < max_iters // 2:
            # Decreasing exploratory reassignment over first half of trajectory to break pooled traps.
            eps_now = explore_eps * (1.0 - it / max(1, max_iters // 2))
            for idx in range(grid_size):
                if rng.random() < eps_now:
                    sender[idx] = rng.randrange(num_symbols)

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
            candidate_msgs = [m for m in range(num_symbols) if fibers[m]]
            if best_m not in candidate_msgs:
                candidate_msgs.append(best_m)
            for m in candidate_msgs:
                a = actions[m]
                loss = (a - (s + bias)) ** 2 + probe_eff * abs(a - s)
                if loss + 1e-12 < best_loss:
                    best_loss = loss
                    best_m = m
            if best_m != sender[i]:
                new_sender[i] = best_m
                changed = True
        sender = new_sender
        if not changed and (explore_eps == 0.0 or it >= max_iters // 2):
            break

    fibers = [[] for _ in range(num_symbols)]
    for i, m in enumerate(sender):
        fibers[m].append(states[i])
    actions = [_mean(f) if f else 0.5 for f in fibers]
    mse = _mean([(actions[sender[i]] - states[i]) ** 2 for i in range(grid_size)])
    return {"mse": mse, "active_symbols": float(sum(1 for f in fibers if f))}


def run_exp_c_probe_sweep_and_escape(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    """Sweep probe strength p_eff across 2b = 0.70 and test pooled-trap escape."""
    rows: list[dict[str, Any]] = []
    lookup: dict[str, dict[str, float]] = {}

    for p_eff in cfg["probe_eff_sweep"]:
        rand_runs = [
            simulate_cheap_talk_with_init(
                seed=51000 + int(round(p_eff * 100)) + s,
                grid_size=cfg["grid_size"],
                num_symbols=cfg["num_symbols"],
                max_iters=cfg["max_iters"],
                bias=cfg["bias"],
                probe_eff=p_eff,
                pooled_init=False,
                explore_eps=0.0,
            )
            for s in seeds
        ]
        row = {
            "probe_eff": p_eff,
            "effective_bias_b_eff": cfg["bias"] - p_eff / 2.0,
            "probed_mse_mean": _mean([r["mse"] for r in rand_runs]),
            "probed_mse_std": _stdev([r["mse"] for r in rand_runs]),
            "probed_active_mean": _mean([r["active_symbols"] for r in rand_runs]),
        }
        rows.append(row)
        lookup[f"{p_eff:.2f}"] = row

    p_trap = cfg["trap_test_probe_eff"]
    trapped_runs = [
        simulate_cheap_talk_with_init(
            seed=52000 + s,
            grid_size=cfg["grid_size"],
            num_symbols=cfg["num_symbols"],
            max_iters=cfg["max_iters"],
            bias=cfg["bias"],
            probe_eff=p_trap,
            pooled_init=True,
            explore_eps=0.0,
        )
        for s in seeds
    ]
    escaped_runs = [
        simulate_cheap_talk_with_init(
            seed=53000 + s,
            grid_size=cfg["grid_size"],
            num_symbols=cfg["num_symbols"],
            max_iters=cfg["max_iters"],
            bias=cfg["bias"],
            probe_eff=p_trap,
            pooled_init=True,
            explore_eps=cfg["trap_escape_eps"],
        )
        for s in seeds
    ]
    return {
        "sweep_grid": rows,
        "lookup": lookup,
        "trap_test": {
            "probe_eff": p_trap,
            "trapped_active_mean": _mean([r["active_symbols"] for r in trapped_runs]),
            "trapped_mse_mean": _mean([r["mse"] for r in trapped_runs]),
            "escaped_active_mean": _mean([r["active_symbols"] for r in escaped_runs]),
            "escaped_mse_mean": _mean([r["mse"] for r in escaped_runs]),
        },
    }


# ---------------------------------------------------------------------------
# 3. Real-Bio: Standard IUPAC 64-Codon Genetic Code Optimality Test
# ---------------------------------------------------------------------------

IUPAC_STANDARD_CODE: dict[str, str] = {
    "TTT": "F", "TTC": "F", "TTA": "L", "TTG": "L",
    "CTT": "L", "CTC": "L", "CTA": "L", "CTG": "L",
    "ATT": "I", "ATC": "I", "ATA": "I", "ATG": "M",
    "GTT": "V", "GTC": "V", "GTA": "V", "GTG": "V",
    "TCT": "S", "TCC": "S", "TCA": "S", "TCG": "S",
    "CCT": "P", "CCC": "P", "CCA": "P", "CCG": "P",
    "ACT": "T", "ACC": "T", "ACA": "T", "ACG": "T",
    "GCT": "A", "GCC": "A", "GCA": "A", "GCG": "A",
    "TAT": "Y", "TAC": "Y", "TAA": "*", "TAG": "*",
    "CAT": "H", "CAC": "H", "CAA": "Q", "CAG": "Q",
    "AAT": "N", "AAC": "N", "AAA": "K", "AAG": "K",
    "GAT": "D", "GAC": "D", "GAA": "E", "GAG": "E",
    "TGT": "C", "TGC": "C", "TGA": "*", "TGG": "W",
    "CGT": "R", "CGC": "R", "CGA": "R", "CGG": "R",
    "AGT": "S", "AGC": "S", "AGA": "R", "AGG": "R",
    "GGT": "G", "GGC": "G", "GGA": "G", "GGG": "G",
}


def run_real_bio_genetic_code(cfg: dict[str, Any]) -> dict[str, Any]:
    """Compare Standard Genetic Code chemical-group single-base preservation vs. 2,000 null codes."""
    aa_to_group: dict[str, str] = {}
    for gname, aas in cfg["chemical_groups"].items():
        for aa in aas:
            aa_to_group[aa] = gname

    codons = sorted(IUPAC_STANDARD_CODE.keys())
    bases = ("A", "C", "G", "T")
    edges: list[tuple[int, int]] = []
    codon_idx = {c: i for i, c in enumerate(codons)}
    for i, c in enumerate(codons):
        for pos in range(3):
            for b in bases:
                if b != c[pos]:
                    nb = c[:pos] + b + c[pos + 1 :]
                    edges.append((i, codon_idx[nb]))

    # Group codons into natural degeneracy blocks by AA identity
    aa_blocks: dict[str, list[int]] = {}
    for i, c in enumerate(codons):
        aa_blocks.setdefault(IUPAC_STANDARD_CODE[c], []).append(i)
    block_list = list(aa_blocks.values())
    block_labels = [IUPAC_STANDARD_CODE[codons[blk[0]]] for blk in block_list]
    sense_indices = [idx for idx, lbl in enumerate(block_labels) if lbl != "*"]
    sense_aas = [block_labels[idx] for idx in sense_indices]

    def score_assignment(labels_by_codon: list[str]) -> tuple[float, float]:
        group_same = 0
        syn_same = 0
        for u, v in edges:
            au, av = labels_by_codon[u], labels_by_codon[v]
            if au == av:
                syn_same += 1
            if aa_to_group[au] == aa_to_group[av]:
                group_same += 1
        return group_same / len(edges), syn_same / len(edges)

    real_labels = [IUPAC_STANDARD_CODE[c] for c in codons]
    real_group_pres, real_syn_pres = score_assignment(real_labels)

    rng = random.Random(61000)
    null_scores: list[float] = []
    n_perm = cfg["null_permutations"]
    for _ in range(n_perm):
        perm_aas = list(sense_aas)
        rng.shuffle(perm_aas)
        labels = ["*"] * len(codons)
        for idx, aa in zip(sense_indices, perm_aas):
            for c_i in block_list[idx]:
                labels[c_i] = aa
        g_pres, _ = score_assignment(labels)
        null_scores.append(g_pres)

    strictly_below = sum(1 for sc in null_scores if sc < real_group_pres)
    equal = sum(1 for sc in null_scores if sc == real_group_pres)
    percentile = 100.0 * (strictly_below + 0.5 * equal) / len(null_scores)
    return {
        "codon_count": len(codons),
        "single_base_edges": len(edges),
        "real_chemical_group_preservation": real_group_pres,
        "real_synonymous_preservation": real_syn_pres,
        "null_permutations": n_perm,
        "null_mean_preservation": _mean(null_scores),
        "null_std_preservation": _stdev(null_scores),
        "null_max_preservation": max(null_scores),
        "preservation_percentile": percentile,
    }


# ---------------------------------------------------------------------------
# 4. Real-Unicode-CJK: Official Unihan_Variants Quotient & ISO Ratios
# ---------------------------------------------------------------------------

def run_real_unicode_cjk_quotient(repo_root: Path, datasets: dict[str, Any], cfg: dict[str, Any]) -> dict[str, Any]:
    """Compute exact union-find variant quotient over Unihan_Variants.txt + ISO 639-3 / 15924 ratios."""
    verified_shas: dict[str, str] = {}
    for key, meta in datasets.items():
        fpath = repo_root / meta["path"]
        actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if actual_sha != meta["sha256"]:
            raise RuntimeError(f"Dataset SHA mismatch for {key}: {actual_sha} != {meta['sha256']}")
        verified_shas[key] = actual_sha

    allowed_fields = set(cfg["variant_fields"])
    unihan_path = repo_root / datasets["unihan_variants"]["path"]
    parent: dict[str, str] = {}
    edge_count = 0

    def find(x: str) -> str:
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    def union(a: str, b: str) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    for raw in unihan_path.read_text(encoding="utf-8").splitlines():
        if not raw or raw.startswith("#"):
            continue
        parts = raw.split("\t")
        if len(parts) < 3 or parts[1] not in allowed_fields:
            continue
        src = parts[0].strip()
        parent.setdefault(src, src)
        for tok in parts[2].split():
            tgt = tok.split("<")[0].strip()
            if tgt.startswith("U+"):
                parent.setdefault(tgt, tgt)
                union(src, tgt)
                edge_count += 1

    roots = {find(cp) for cp in parent}
    num_cps = len(parent)
    num_comps = len(roots)
    compression_ratio = 1.0 - (num_comps / num_cps) if num_cps else 0.0

    # Parse official ISO 639-3 table
    iso_lang_path = repo_root / datasets["iso_639_3"]["path"]
    living_individual_langs = 0
    total_iso_langs = 0
    for idx, raw in enumerate(iso_lang_path.read_text(encoding="utf-8").splitlines()):
        if idx == 0 or not raw.strip():
            continue
        cols = raw.split("\t")
        if len(cols) >= 6:
            total_iso_langs += 1
            if cols[4] == "I" and cols[5] == "L":
                living_individual_langs += 1

    # Parse official ISO 15924 script registry
    iso_script_path = repo_root / datasets["iso_15924"]["path"]
    total_scripts = sum(
        1
        for raw in iso_script_path.read_text(encoding="utf-8").splitlines()
        if raw.strip() and not raw.startswith("#") and ";" in raw
    )
    ratio = living_individual_langs / total_scripts if total_scripts else 0.0

    return {
        "verified_dataset_sha256s": verified_shas,
        "unihan_variant_codepoints": num_cps,
        "unihan_variant_edges": edge_count,
        "unihan_quotient_classes": num_comps,
        "variant_compression_ratio": compression_ratio,
        "iso_639_3_total_entries": total_iso_langs,
        "iso_639_3_living_individual": living_individual_langs,
        "iso_15924_scripts": total_scripts,
        "living_lang_to_script_ratio": ratio,
    }


# ---------------------------------------------------------------------------
# 5. Real-AI-RL: Pure-Python REINFORCE Agents
# ---------------------------------------------------------------------------

def _reinforce_compositional_vs_flat_seed(
    *,
    seed: int,
    num_values: int,
    train_pairs: list[tuple[int, int]],
    test_pairs: list[tuple[int, int]],
    episodes: int,
    lr: float,
) -> dict[str, float]:
    rng = random.Random(seed)
    n_states = num_values * num_values
    # 1. Flat 9-state x 9-message REINFORCE sender & receiver
    flat_s = [[0.0] * n_states for _ in range(n_states)]
    flat_r = [[0.0] * n_states for _ in range(n_states)]
    flat_base = 0.0

    for _ in range(episodes):
        for a1, a2 in train_pairs:
            s_idx = a1 * num_values + a2
            ps = _softmax(flat_s[s_idx])
            m = _sample_categorical(rng, ps)
            pr = _softmax(flat_r[m])
            p_idx = _sample_categorical(rng, pr)
            reward = 1.0 if p_idx == s_idx else 0.0
            adv = reward - flat_base
            flat_base = 0.99 * flat_base + 0.01 * reward
            for j in range(n_states):
                flat_s[s_idx][j] += lr * adv * ((1.0 if j == m else 0.0) - ps[j])
                flat_r[m][j] += lr * adv * ((1.0 if j == p_idx else 0.0) - pr[j])

    def eval_flat(pairs: list[tuple[int, int]]) -> float:
        ok = 0
        for a1, a2 in pairs:
            s_idx = a1 * num_values + a2
            m = max(range(n_states), key=lambda j: flat_s[s_idx][j])
            p_idx = max(range(n_states), key=lambda j: flat_r[m][j])
            if p_idx == s_idx:
                ok += 1
        return ok / len(pairs)

    # 2. Factored compositional REINFORCE sender & receiver sharing per-slot heads
    comp_s = [[[0.0] * num_values for _ in range(num_values)] for _ in range(2)]
    comp_r = [[[0.0] * num_values for _ in range(num_values)] for _ in range(2)]
    comp_base = [0.0, 0.0]

    for _ in range(episodes):
        for pair in train_pairs:
            for slot in (0, 1):
                val = pair[slot]
                ps = _softmax(comp_s[slot][val])
                m = _sample_categorical(rng, ps)
                pr = _softmax(comp_r[slot][m])
                pred = _sample_categorical(rng, pr)
                rew = 1.0 if pred == val else 0.0
                adv = rew - comp_base[slot]
                comp_base[slot] = 0.99 * comp_base[slot] + 0.01 * rew
                for j in range(num_values):
                    comp_s[slot][val][j] += lr * adv * ((1.0 if j == m else 0.0) - ps[j])
                    comp_r[slot][m][j] += lr * adv * ((1.0 if j == pred else 0.0) - pr[j])

    def eval_comp(pairs: list[tuple[int, int]]) -> float:
        ok = 0
        for a1, a2 in pairs:
            m0 = max(range(num_values), key=lambda j: comp_s[0][a1][j])
            p0 = max(range(num_values), key=lambda j: comp_r[0][m0][j])
            m1 = max(range(num_values), key=lambda j: comp_s[1][a2][j])
            p1 = max(range(num_values), key=lambda j: comp_r[1][m1][j])
            if p0 == a1 and p1 == a2:
                ok += 1
        return ok / len(pairs)

    return {
        "flat_train_acc": eval_flat(train_pairs),
        "flat_unseen_acc": eval_flat(test_pairs),
        "comp_train_acc": eval_comp(train_pairs),
        "comp_unseen_acc": eval_comp(test_pairs),
    }


def run_real_ai_rl_compositional(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    train_pairs = [tuple(p) for p in cfg["train_pairs"]]
    test_pairs = [tuple(p) for p in cfg["test_pairs"]]
    runs = [
        _reinforce_compositional_vs_flat_seed(
            seed=71000 + s,
            num_values=cfg["num_values"],
            train_pairs=train_pairs,
            test_pairs=test_pairs,
            episodes=cfg["episodes"],
            lr=cfg["lr"],
        )
        for s in seeds
    ]
    return {
        "flat_train_mean": _mean([r["flat_train_acc"] for r in runs]),
        "flat_unseen_mean": _mean([r["flat_unseen_acc"] for r in runs]),
        "flat_unseen_std": _stdev([r["flat_unseen_acc"] for r in runs]),
        "comp_train_mean": _mean([r["comp_train_acc"] for r in runs]),
        "comp_unseen_mean": _mean([r["comp_unseen_acc"] for r in runs]),
        "comp_unseen_std": _stdev([r["comp_unseen_acc"] for r in runs]),
        "unseen_gain": _mean([r["comp_unseen_acc"] - r["flat_unseen_acc"] for r in runs]),
    }


def _reinforce_biased_cheaptalk_seed(
    *,
    seed: int,
    num_bins: int,
    num_messages: int,
    bias: float,
    probe_eff: float,
    episodes: int,
    lr: float,
) -> dict[str, float]:
    rng = random.Random(seed)
    vals = [(i + 0.5) / num_bins for i in range(num_bins)]
    # Random initial break symmetry
    s_logits = [[0.05 * (rng.random() - 0.5) for _ in range(num_messages)] for _ in range(num_bins)]
    r_logits = [[0.05 * (rng.random() - 0.5) for _ in range(num_bins)] for _ in range(num_messages)]
    base_s = -0.20
    base_r = -0.10

    for ep in range(episodes):
        # Slowly cool temperature implicitly through advantage accumulation; sweep all state bins
        order = list(range(num_bins))
        rng.shuffle(order)
        for s_bin in order:
            s = vals[s_bin]
            ps = _softmax(s_logits[s_bin])
            m = _sample_categorical(rng, ps)
            pr = _softmax(r_logits[m])
            a_bin = _sample_categorical(rng, pr)
            a = vals[a_bin]

            rew_r = -((a - s) ** 2)
            rew_s = -((a - (s + bias)) ** 2 + probe_eff * abs(a - s))
            adv_r = rew_r - base_r
            adv_s = rew_s - base_s
            base_r = 0.99 * base_r + 0.01 * rew_r
            base_s = 0.99 * base_s + 0.01 * rew_s

            for j in range(num_messages):
                s_logits[s_bin][j] += lr * adv_s * ((1.0 if j == m else 0.0) - ps[j])
            for k in range(num_bins):
                r_logits[m][k] += lr * adv_r * ((1.0 if k == a_bin else 0.0) - pr[k])

    sq_errs = []
    used_msgs = set()
    for s_bin, s in enumerate(vals):
        m = max(range(num_messages), key=lambda j: s_logits[s_bin][j])
        a_bin = max(range(num_bins), key=lambda k: r_logits[m][k])
        a = vals[a_bin]
        used_msgs.add(m)
        sq_errs.append((a - s) ** 2)
    return {"mse": _mean(sq_errs), "active_symbols": float(len(used_msgs))}


def run_real_ai_rl_biased_cheaptalk(cfg: dict[str, Any], seeds: list[int]) -> dict[str, Any]:
    unprobed = [
        _reinforce_biased_cheaptalk_seed(
            seed=72000 + s,
            num_bins=cfg["num_bins"],
            num_messages=cfg["num_messages"],
            bias=cfg["bias"],
            probe_eff=0.0,
            episodes=cfg["episodes"],
            lr=cfg["lr"],
        )
        for s in seeds
    ]
    probed = [
        _reinforce_biased_cheaptalk_seed(
            seed=73000 + s,
            num_bins=cfg["num_bins"],
            num_messages=cfg["num_messages"],
            bias=cfg["bias"],
            probe_eff=cfg["probe_eff"],
            episodes=cfg["episodes"],
            lr=cfg["lr"],
        )
        for s in seeds
    ]
    u_mse = _mean([r["mse"] for r in unprobed])
    p_mse = _mean([r["mse"] for r in probed])
    return {
        "unprobed_mse_mean": u_mse,
        "unprobed_mse_std": _stdev([r["mse"] for r in unprobed]),
        "unprobed_active_mean": _mean([r["active_symbols"] for r in unprobed]),
        "probed_mse_mean": p_mse,
        "probed_mse_std": _stdev([r["mse"] for r in probed]),
        "probed_active_mean": _mean([r["active_symbols"] for r in probed]),
        "mse_reduction": u_mse - p_mse,
    }
