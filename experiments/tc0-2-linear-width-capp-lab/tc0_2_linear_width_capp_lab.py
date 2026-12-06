#!/usr/bin/env python3
"""TC0-2: Breaking the s_1 = O(n / log n) Dense Tensor Wall Toward Linear Bottom Width
s_1 = Omega(n) and Superlinear Wires w = n^{1+delta} in White-Box TC^0 FastCAPP.

Pure Python stdlib only, -B -O -W error safe (zero bare assert statements),
100% deterministic inside EVERY FastCAPP estimator (zero randomness in any estimator),
NEVER materializes 2^n truth tables in any online estimator,
full honest elementary-op accounting across every inner loop.

Implements and rigorously benchmarks the 3 concrete routes + independent ground truth:
  - Independent Non-Circular Ground-Truth Oracles (n = 14..20, arbitrary s_1 up to 24):
      * `exact_direct_bruteforce_ground_truth`: direct dot-product evaluation (n <= 16 cross-check).
      * `exact_gray_bruteforce_ground_truth`: plain sequential Gray-code enumeration without
        any 2^{s_1} table (works for arbitrary s_1 = 5..24, verified bit-for-bit vs direct).
  - Route 1A (`is_collapse_exact_capp` — Theorem 1A, Exact 0.0 Error, Arbitrary Weights W):
      * Deterministic greedy min-degree independent set K of the bottom co-occurrence graph G_C
        (|K| >= n / (1 + D_2), D_2 = (1/n) sum d_j(d_j - 1)).
      * On K, every Layer-1 gate has <= 1 variable and collapses to a constant or single literal,
        reducing arbitrary-width depth-2 THR o THR to a SINGLE LTF solved EXACTLY via 1D MITM
        in O(|K| * 2^{|K|/2}) ops (and depth-3 THR^3 with s_2 <= 2 via exact 2D Fenwick MITM!).
      * Achieves exact 2^{n - Omega(n^{1-delta})} for constant-fan-in s_1 = n^{1+delta} (delta < 1)
        and exact 2^{n - Omega(n^{1-2delta})} for balanced-fan-in w = n^{1+delta} (delta < 1/2).
  - Route 1B (`critical_index_branch_prune_capp` & `derandomized_rr_ci_capp` — Theorem 1B):
      * Deterministic critical-index / heavy-weight + hub branching with exact Kleene absorption,
        exact integer-safe Hoeffding tail freezing (zero independence assumption across gates),
        exact 1-gate/2-gate/independent-component leaf DP, and Method-of-Conditional-Expectations
        derandomized p-restriction for arbitrary unbalanced fan-ins up to w = n^{9/8 - gamma}
        (arbitrary W) / n^{5/4 - gamma} (regular high-fan-in).
  - Route 2 (`latent_kd_kleene_capp`, `occupied_cell_and_arrangement_audit`,
    `gaussian_moment_sketch_audit` — Theorem 2A-2B):
      * Exact rational row-basis extraction (Python `fractions.Fraction`, zero float drift!)
        finding exact effective rank r = rank(W_1) and integer-cleared reconstruction W_1 = D^{-1} A U.
      * Exact 1D-Sorted Arrangement Sweep for r = 1 in O(s_1 * n * 2^{n/2}) ops (0.0 error!).
      * Adaptive Dual-KD-Tree Kleene Branch-and-Bound for r >= 2 (ZERO empty tensor cells vs
        TC0-1's 4,826,809 dense cells at s_1 = 6; ZERO 3^{s_1} table; exact integer soundness!).
      * Occupied-cell & realizable sign-pattern audit vs Zaslavsky bound Phi(s_1, r).
      * Uncertified O(s_1^2 * n) Gaussian/2nd-order moment sketch + explicit non-regular failure
        counterexample proving why uncertified moment sketches fail arbitrary-weight TC^0.
  - Route 3 (`make_adversarial_dense_expander_circuit`, `wall_1b2_adversarial_sweep`,
    `williams_bridge_wire_gate_ledger` — Theorem 3A-3C):
      * Explicit adversarial Dense-FullRank-Expander-THR2 family (w = s_1 * n, full rank r = s_1,
        minimal regularity eta = O(1/sqrt(n)), maximal critical index, G_C = K_n, near-maximal
        realizable sign patterns) pinning down the sharp Wall 1B-2 boundary where all 3 routes
        hit >= 2^n, plus exact WilliamsBridge / HasSuccinctCookLevin wire-vs-gate accounting.
"""
from __future__ import annotations

import bisect
import heapq
import json
import math
import random
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "results" / "tc0_2_linear_width_capp.json"

BOT = 2  # Kleene 3-valued unknown/ambiguous state in {0, 1, BOT}


def require(cond: bool, msg: str) -> None:
    """-O-safe runtime invariant check (zero bare assert statements)."""
    if not cond:
        raise RuntimeError(msg)


# ===========================================================================
# Circuit Representations & Generators (Sparse, Superlinear-Wire, Heavy,
# Low-Rank, Depth-3, and Adversarial Dense-FullRank-Expander)
# ===========================================================================

def _count_bottom_wires(layer1: Sequence[Tuple[Sequence[int], int]]) -> int:
    return sum(sum(1 for x in w if x != 0) for w, _ in layer1)


def _nonzero_support(w: Sequence[int]) -> List[Tuple[int, int]]:
    return [(i, int(v)) for i, v in enumerate(w) if v != 0]


def make_sparse_wire_depth2_circuit(
    n: int,
    s1: int,
    fanin: int,
    weight_bound: int,
    seed: int,
    weight_mode: str = "uniform",
) -> Dict[str, Any]:
    """Depth-2 THR o THR with s_1 bottom gates of fan-in `fanin` (w = s_1 * fanin)."""
    require(1 <= fanin <= n, f"Invalid fanin {fanin} for n={n}")
    rng = random.Random(seed)
    layer1: List[Tuple[List[int], int]] = []
    # Spread variable coverage evenly first so all variables participate, then random choices
    var_pool = list(range(n))
    for g_idx in range(s1):
        if fanin == n:
            chosen = list(range(n))
        else:
            # Deterministic spread + shuffle to avoid pathological all-same-variable collisions
            rng.shuffle(var_pool)
            chosen = sorted(var_pool[:fanin])
        w = [0] * n
        for k, idx in enumerate(chosen):
            if weight_mode == "uniform":
                val = 0
                while val == 0:
                    val = rng.randint(-weight_bound, weight_bound)
                w[idx] = val
            elif weight_mode == "superincreasing":
                max_exp = max(1, int(math.floor(math.log2(max(2, weight_bound)))))
                sgn = 1 if rng.randrange(2) == 1 else -1
                exp = min(max_exp, int(round(k * max_exp / max(1, fanin - 1))))
                val = sgn * (1 << exp)
                if abs(val) > weight_bound:
                    val = sgn * weight_bound
                w[idx] = val
            else:
                raise RuntimeError(f"Unknown weight_mode: {weight_mode}")
        theta = sum(w) // 2
        layer1.append((w, theta))

    top_w = [1 if (j % 5 != 4) else -1 for j in range(s1)]
    pos = sum(v for v in top_w if v > 0)
    neg = sum(-v for v in top_w if v < 0)
    top_theta = (pos - neg + 1) // 2
    bottom_wires = _count_bottom_wires(layer1)
    return {
        "name": f"SparseWire_d2_n{n}_s{s1}_f{fanin}_W{weight_bound}",
        "family": "sparse_wire_d2",
        "depth": 2,
        "n": n,
        "s1": s1,
        "fanin_per_gate": fanin,
        "weight_bound": weight_bound,
        "weight_mode": weight_mode,
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1,
        "layer1": layer1,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def make_unbalanced_superlinear_wire_circuit(
    n: int,
    s1_sparse: int,
    s1_heavy: int,
    sparse_fanin: int,
    heavy_fanin: int,
    weight_bound: int,
    seed: int,
    heavy_mode: str = "superincreasing",
) -> Dict[str, Any]:
    """Depth-2 THR o THR mixing s1_sparse low-fan-in gates + s1_heavy high-fan-in gates."""
    rng = random.Random(seed)
    layer1: List[Tuple[List[int], int]] = []
    # Shared heavy variables concentrated on first few coordinates for heavy gates (or random)
    for _ in range(s1_heavy):
        chosen = list(range(n)) if heavy_fanin >= n else sorted(rng.sample(range(n), heavy_fanin))
        w = [0] * n
        max_exp = max(1, int(math.floor(math.log2(max(2, weight_bound)))))
        for pos, idx in enumerate(chosen):
            sgn = 1 if rng.randrange(2) == 1 else -1
            if heavy_mode == "superincreasing":
                # Concentrates heaviest weights on smallest indices so critical index is small
                rev = len(chosen) - 1 - pos
                exp = min(max_exp, int(round(rev * max_exp / max(1, len(chosen) - 1))))
                val = sgn * (1 << exp)
            else:
                val = 0
                while val == 0:
                    val = rng.randint(-weight_bound, weight_bound)
            w[idx] = val
        theta = sum(w) // 2
        layer1.append((w, theta))

    for _ in range(s1_sparse):
        chosen = sorted(rng.sample(range(n), min(sparse_fanin, n)))
        w = [0] * n
        for idx in chosen:
            val = 0
            while val == 0:
                val = rng.randint(-weight_bound, weight_bound)
            w[idx] = val
        theta = sum(w) // 2
        layer1.append((w, theta))

    s1 = s1_heavy + s1_sparse
    top_w = [2] * s1_heavy + [1 if (j % 4 != 3) else -1 for j in range(s1_sparse)]
    pos = sum(v for v in top_w if v > 0)
    neg = sum(-v for v in top_w if v < 0)
    top_theta = (pos - neg + 1) // 2
    bottom_wires = _count_bottom_wires(layer1)
    return {
        "name": f"Unbalanced_n{n}_sh{s1_heavy}_ss{s1_sparse}_w{bottom_wires}",
        "family": "unbalanced_superlinear_wire",
        "depth": 2,
        "n": n,
        "s1": s1,
        "s1_heavy": s1_heavy,
        "s1_sparse": s1_sparse,
        "weight_bound": weight_bound,
        "weight_mode": heavy_mode,
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1,
        "layer1": layer1,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def make_sparse_wire_depth3_circuit(
    n: int,
    s1: int,
    s2: int,
    fanin: int,
    weight_bound: int,
    seed: int,
) -> Dict[str, Any]:
    """Depth-3 THR o THR o THR with s_1 sparse arbitrary-weight bottom gates & s_2 middle gates."""
    base = make_sparse_wire_depth2_circuit(n, s1, fanin, weight_bound, seed)
    rng = random.Random(seed + 7919)
    layer2: List[Tuple[List[int], int]] = []
    for j in range(s2):
        w2 = [rng.choice((-2, -1, 1, 2)) for _ in range(s1)]
        th2 = (sum(w2) + (j % 2)) // 2
        layer2.append((w2, th2))
    top_w = [1] * s2
    top_theta = (s2 + 1) // 2
    bottom_wires = base["bottom_wires"]
    return {
        "name": f"SparseWire_d3_n{n}_s1_{s1}_s2_{s2}_f{fanin}_W{weight_bound}",
        "family": "sparse_wire_d3",
        "depth": 3,
        "n": n,
        "s1": s1,
        "s2": s2,
        "fanin_per_gate": fanin,
        "weight_bound": weight_bound,
        "weight_mode": "uniform",
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1 * s2 + s2,
        "layer1": base["layer1"],
        "layer2": layer2,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def make_dense_heavy_critical_index_circuit(
    n: int,
    s1: int,
    weight_bound: int,
    seed: int,
    depth: int = 2,
    s2: int = 3,
    heavy_k: int = 4,
    tail_divisor: int = 24,
) -> Dict[str, Any]:
    """Dense fan-in-n circuit (w = s_1 * n) with shared heavy-weight pool (small critical index).

    Heavy variables are chosen from a shared pool of size min(n, heavy_k + 2) with INDEPENDENT
    pseudo-random signs (NEVER aligned with top_w, preventing any 1-bit dictator degeneracy!),
    while the regular tail (magnitude <= weight_bound // tail_divisor) is nontrivial so BOTH
    exact Kleene absorption and exact Hoeffding tail pruning are exercised.
    """
    rng = random.Random(seed)
    heavy_pool = min(n, heavy_k + 2)
    tail_bound = max(4, weight_bound // max(4, tail_divisor))

    def _build_layer1() -> List[Tuple[List[int], int]]:
        l1: List[Tuple[List[int], int]] = []
        for _ in range(s1):
            w = [0] * n
            chosen_heavy = rng.sample(range(heavy_pool), min(heavy_k, heavy_pool))
            heavy_set = set(chosen_heavy)
            for rank_h, idx in enumerate(chosen_heavy):
                sgn = 1 if rng.randrange(2) == 1 else -1
                mag = max(tail_bound * 3, weight_bound >> rank_h)
                w[idx] = sgn * mag
            for i in range(n):
                if i not in heavy_set:
                    val = 0
                    while val == 0:
                        val = rng.randint(-tail_bound, tail_bound)
                    w[i] = val
            theta = sum(w) // 2 + rng.randint(-tail_bound, tail_bound)
            l1.append((w, theta))
        return l1

    # Quick deterministic sample on heavy_pool (2^{heavy_pool} <= 64 patterns) to guarantee
    # non-degenerate, non-dictator acceptance strictly in [0.25, 0.75] for both d=2 and d=3!
    layer1: List[Tuple[List[int], int]] = []
    layer2: List[Tuple[List[int], int]] = []
    top_w: List[int] = []
    top_theta = 0

    for _attempt in range(48):
        cand_l1 = _build_layer1()
        if depth == 2:
            cand_tw = [1 if (j % 3 != 2) else -1 for j in range(s1)]
            # Pick threshold near median over heavy_pool patterns so output is balanced & non-dictator
            scores: List[int] = []
            for hmask in range(1 << heavy_pool):
                h_bits = []
                for w, th in cand_l1:
                    s_h = sum(w[i] for i in range(heavy_pool) if (hmask >> i) & 1)
                    mu_tail = 0.5 * sum(w[i] for i in range(heavy_pool, n))
                    h_bits.append(1 if (float(s_h) + mu_tail) >= float(th) else 0)
                scores.append(sum(tw * b for tw, b in zip(cand_tw, h_bits)))
            s_sorted = sorted(scores)
            cand_th = s_sorted[len(s_sorted) // 2]
            outs = [1 if sc >= cand_th else 0 for sc in scores]
            p_est = sum(outs) / float(len(outs))
            max_dict = max(
                abs((sum(1 for hm, o in enumerate(outs) if o == ((hm >> i) & 1)) / float(len(outs))) - 0.5)
                for i in range(heavy_pool)
            )
            if 0.30 <= p_est <= 0.70 and max_dict < 0.35:
                layer1 = cand_l1
                top_w = cand_tw
                top_theta = cand_th
                break
        else:
            cand_l2 = []
            for j in range(s2):
                w2 = [rng.choice((-2, -1, 1, 2)) for _ in range(s1)]
                th2 = (sum(w2) + (j % 2)) // 2
                cand_l2.append((w2, th2))
            cand_tw = [1] * s2
            cand_th = (s2 + 1) // 2
            outs = []
            for hmask in range(1 << heavy_pool):
                h1_b = []
                for w, th in cand_l1:
                    s_h = sum(w[i] for i in range(heavy_pool) if (hmask >> i) & 1)
                    mu_tail = 0.5 * sum(w[i] for i in range(heavy_pool, n))
                    h1_b.append(1 if (float(s_h) + mu_tail) >= float(th) else 0)
                h2_b = [1 if sum(wt * b for wt, b in zip(w2, h1_b)) >= th2 else 0 for w2, th2 in cand_l2]
                outs.append(1 if sum(tw * b for tw, b in zip(cand_tw, h2_b)) >= cand_th else 0)
            p_est = sum(outs) / float(len(outs))
            max_dict = max(
                abs((sum(1 for hm, o in enumerate(outs) if o == ((hm >> i) & 1)) / float(len(outs))) - 0.5)
                for i in range(heavy_pool)
            )
            if 0.30 <= p_est <= 0.70 and max_dict < 0.35:
                layer1 = cand_l1
                layer2 = cand_l2
                top_w = cand_tw
                top_theta = cand_th
                break

    require(bool(layer1), f"Failed to sample balanced non-dictator DenseHeavyCI at n={n}, s1={s1}, d={depth}")
    bottom_wires = _count_bottom_wires(layer1)
    if depth == 2:
        return {
            "name": f"DenseHeavyCI_d2_n{n}_s{s1}_W{weight_bound}",
            "family": "dense_heavy_critical_index",
            "depth": 2,
            "n": n,
            "s1": s1,
            "heavy_k": heavy_k,
            "heavy_pool": heavy_pool,
            "tail_divisor": tail_divisor,
            "weight_bound": weight_bound,
            "weight_mode": "heavy_critical_index_non_dictator",
            "bottom_wires": bottom_wires,
            "total_wires": bottom_wires + s1,
            "layer1": layer1,
            "top_w": top_w,
            "top_theta": top_theta,
        }

    return {
        "name": f"DenseHeavyCI_d3_n{n}_s1_{s1}_s2_{s2}_W{weight_bound}",
        "family": "dense_heavy_critical_index_d3",
        "depth": 3,
        "n": n,
        "s1": s1,
        "s2": s2,
        "heavy_k": heavy_k,
        "heavy_pool": heavy_pool,
        "tail_divisor": tail_divisor,
        "weight_bound": weight_bound,
        "weight_mode": "heavy_critical_index_non_dictator",
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1 * s2 + s2,
        "layer1": layer1,
        "layer2": layer2,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def make_low_rank_dense_circuit(
    n: int,
    s1: int,
    rank: int,
    weight_bound: int,
    seed: int,
    depth: int = 2,
    s2: int = 3,
) -> Dict[str, Any]:
    """Dense fan-in-n arbitrary-weight (W = 2^{n/2}) THR^d circuit with exact rank r << s_1."""
    require(1 <= rank <= min(s1, n), f"Invalid rank {rank} for s1={s1}, n={n}")
    rng = random.Random(seed)
    base_bound = max(4, weight_bound // 4)
    basis: List[List[int]] = []
    for _ in range(rank):
        row = []
        for _ in range(n):
            val = 0
            while val == 0:
                val = rng.randint(-base_bound, base_bound)
            row.append(val)
        basis.append(row)

    layer1: List[Tuple[List[int], int]] = []
    if rank == 1:
        # Multi-interval staircase: s_1 distinct shifted parallel hyperplanes along basis[0],
        # with alternating +1/-1 top weights so EVERY threshold is essential and Pr[C=1] ~ 0.50!
        b0 = basis[0]
        std_est = max(1, int(0.45 * math.sqrt(sum(v * v for v in b0))))
        for j in range(s1):
            scale = 1 + (j % 3)
            w = [scale * v for v in b0]
            # Strictly increasing normalized cut points spanning [-1.6*std, +1.6*std]
            frac = -1.6 + 3.2 * (j + 0.5) / float(s1)
            theta = sum(w) // 2 + int(round(frac * scale * std_est))
            layer1.append((w, theta))
    else:
        # First `rank` gates are the basis vectors themselves (ensuring exact rank == rank),
        # remaining s1 - rank gates are distinct integer linear combinations with shifted thresholds.
        for j in range(s1):
            if j < rank:
                coeffs = [1 if t == j else 0 for t in range(rank)]
            else:
                coeffs = [0] * rank
                while all(c == 0 for c in coeffs):
                    coeffs = [rng.choice((-3, -2, -1, 1, 2, 3)) for _ in range(rank)]
            w = [sum(coeffs[t] * basis[t][i] for t in range(rank)) for i in range(n)]
            # Offset thresholds across the distribution so all s1 hyperplanes are nontrivial & distinct
            std_est = max(1, int(0.35 * math.sqrt(sum(v * v for v in w))))
            shift = int(round(((j - (s1 - 1) / 2.0) / max(1.0, float(s1))) * std_est))
            theta = sum(w) // 2 + shift
            layer1.append((w, theta))

    max_abs_w = max(max(abs(v) for v in w) for w, _ in layer1)
    bottom_wires = _count_bottom_wires(layer1)
    if depth == 2:
        if rank == 1:
            # Alternating +1/-1 staircase parity of interval index: always non-degenerate near 0.50!
            top_w = [1 if (j % 2 == 0) else -1 for j in range(s1)]
            top_theta = 1
        else:
            top_w = [1 if (j % 3 != 2) else -1 for j in range(s1)]
            pos = sum(v for v in top_w if v > 0)
            neg = sum(-v for v in top_w if v < 0)
            top_theta = (pos - neg + 1) // 2
        return {
            "name": f"LowRank_d2_n{n}_s{s1}_r{rank}_W{weight_bound}",
            "family": "low_rank_dense",
            "depth": 2,
            "n": n,
            "s1": s1,
            "target_rank": rank,
            "weight_bound": max_abs_w,
            "weight_mode": f"rank_{rank}_dense",
            "bottom_wires": bottom_wires,
            "total_wires": bottom_wires + s1,
            "layer1": layer1,
            "top_w": top_w,
            "top_theta": top_theta,
        }

    layer2: List[Tuple[List[int], int]] = []
    for j in range(s2):
        w2 = [rng.choice((-2, -1, 1, 2)) for _ in range(s1)]
        th2 = (sum(w2) + (j % 2)) // 2
        layer2.append((w2, th2))
    top_w = [1] * s2
    top_theta = (s2 + 1) // 2
    return {
        "name": f"LowRank_d3_n{n}_s1_{s1}_s2_{s2}_r{rank}_W{weight_bound}",
        "family": "low_rank_dense_d3",
        "depth": 3,
        "n": n,
        "s1": s1,
        "s2": s2,
        "target_rank": rank,
        "weight_bound": max_abs_w,
        "weight_mode": f"rank_{rank}_dense",
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1 * s2 + s2,
        "layer1": layer1,
        "layer2": layer2,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def make_adversarial_dense_expander_circuit(
    n: int,
    s1: int,
    weight_bound: int,
    seed: int,
) -> Dict[str, Any]:
    """Adversarial Wall 1B-2 family: Dense Full-Rank Anti-Concentrated Expander-Weight THR o THR.

    Properties by construction:
      - Full fan-in d_j = n for every gate (w = s_1 * n, G_C = K_n => alpha(G_C) = 1).
      - Near-uniform magnitudes |w_{j,i}| in [W/2, W] => minimal regularity eta <= 2/sqrt(n),
        maximal critical index tau = Omega(n) (defeats heavy-weight / critical-index pruning).
      - Walsh-Hadamard / Sylvester signs + distinct random integer perturbations in [W/2, W]
        => full rank r = min(s_1, n) and near-maximal realizable sign patterns on {0,1}^{n/2}.
    """
    rng = random.Random(seed)
    lo_mag = max(1, weight_bound // 2)
    layer1: List[Tuple[List[int], int]] = []
    for j in range(s1):
        w = []
        for i in range(n):
            # Sylvester-Hadamard orthogonal sign base xor deterministic pseudo-random flip
            had_sign = -1 if ((j & i).bit_count() & 1) else 1
            if rng.randrange(4) == 0:
                had_sign = -had_sign
            mag = rng.randint(lo_mag, max(lo_mag, weight_bound))
            w.append(had_sign * mag)
        theta = sum(w) // 2
        layer1.append((w, theta))

    top_w = [1 if (j % 4 != 3) else -1 for j in range(s1)]
    pos = sum(v for v in top_w if v > 0)
    neg = sum(-v for v in top_w if v < 0)
    top_theta = (pos - neg + 1) // 2
    bottom_wires = _count_bottom_wires(layer1)
    return {
        "name": f"AdvDenseExpander_n{n}_s{s1}_W{weight_bound}",
        "family": "adversarial_dense_expander",
        "depth": 2,
        "n": n,
        "s1": s1,
        "weight_bound": weight_bound,
        "weight_mode": "dense_expander_regular",
        "bottom_wires": bottom_wires,
        "total_wires": bottom_wires + s1,
        "layer1": layer1,
        "top_w": top_w,
        "top_theta": top_theta,
    }


# ===========================================================================
# Upper-Layer Evaluation (Exact Boolean & Exact 3-Valued Kleene, NO 3^{s1} Table)
# ===========================================================================

def eval_upper_boolean(circ: Dict[str, Any], h1_bits: Sequence[int]) -> int:
    """Evaluate layers 2..d on exact Boolean bottom outputs in O(S_up) ops."""
    if circ["depth"] == 2:
        acc = 0
        for b, tw in zip(h1_bits, circ["top_w"]):
            if b:
                acc += tw
        return 1 if acc >= circ["top_theta"] else 0

    acc_top = 0
    for (w2, th2), tw in zip(circ["layer2"], circ["top_w"]):
        s2_val = 0
        for b, wt in zip(h1_bits, w2):
            if b:
                s2_val += wt
        if s2_val >= th2:
            acc_top += tw
    return 1 if acc_top >= circ["top_theta"] else 0


def eval_upper_kleene(circ: Dict[str, Any], h1_state: Sequence[int]) -> Tuple[int, int]:
    """Evaluate layers 2..d in exact 3-valued Kleene logic ({0, 1, BOT}), returning (val, ops)."""
    if circ["depth"] == 2:
        lo = 0
        hi = 0
        top_w = circ["top_w"]
        for val, tw in zip(h1_state, top_w):
            if val == 1:
                lo += tw
                hi += tw
            elif val == BOT:
                if tw > 0:
                    hi += tw
                else:
                    lo += tw
        ops = 3 * len(top_w) + 2
        th = circ["top_theta"]
        if lo >= th:
            return 1, ops
        if hi < th:
            return 0, ops
        return BOT, ops

    layer2 = circ["layer2"]
    top_w = circ["top_w"]
    lo_top = 0
    hi_top = 0
    ops = 0
    for (w2, th2), tw in zip(layer2, top_w):
        lo = 0
        hi = 0
        for val, wt in zip(h1_state, w2):
            if val == 1:
                lo += wt
                hi += wt
            elif val == BOT:
                if wt > 0:
                    hi += wt
                else:
                    lo += wt
        ops += 3 * len(w2) + 2
        if lo >= th2:
            lo_top += tw
            hi_top += tw
        elif hi >= th2:
            if tw > 0:
                hi_top += tw
            else:
                lo_top += tw
        ops += 3
    th = circ["top_theta"]
    ops += 2
    if lo_top >= th:
        return 1, ops
    if hi_top < th:
        return 0, ops
    return BOT, ops


# ===========================================================================
# Strictly Independent Ground-Truth Oracles (ZERO shared algorithmic code)
# ===========================================================================

def exact_direct_bruteforce_ground_truth(circ: Dict[str, Any]) -> int:
    """Plain direct dot-product brute force over all 2^n inputs (independent oracle for n <= 16)."""
    n = int(circ["n"])
    layer1 = circ["layer1"]
    total = 1 << n
    sat = 0
    for x in range(total):
        h1 = []
        for w, th in layer1:
            acc = 0
            xm = x
            while xm:
                lsb = xm & -xm
                acc += w[lsb.bit_length() - 1]
                xm ^= lsb
            h1.append(1 if acc >= th else 0)
        sat += eval_upper_boolean(circ, h1)
    return sat


def exact_gray_bruteforce_ground_truth(circ: Dict[str, Any]) -> int:
    """Independent sequential Gray-code brute-force oracle for arbitrary s_1 (NO 2^{s_1} table)."""
    n = int(circ["n"])
    s1 = int(circ["s1"])
    layer1 = circ["layer1"]
    thetas = [int(th) for _, th in layer1]
    # Per-variable sparse adjacency for fast exact Gray updates
    var_adj: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for j, (w, _) in enumerate(layer1):
        for i, wt in enumerate(w):
            if wt != 0:
                var_adj[i].append((j, int(wt)))

    cur = [0] * s1
    h1 = [1 if 0 >= thetas[j] else 0 for j in range(s1)]
    depth = circ["depth"]
    top_w = circ["top_w"]
    top_th = circ["top_theta"]

    if depth == 2:
        top_acc = sum(top_w[j] for j in range(s1) if h1[j])
        sat = 1 if top_acc >= top_th else 0
        prev_g = 0
        total = 1 << n
        for step in range(1, total):
            g = step ^ (step >> 1)
            diff = g ^ prev_g
            bit = diff.bit_length() - 1
            if (g & diff) != 0:
                for j, wt in var_adj[bit]:
                    nv = cur[j] + wt
                    cur[j] = nv
                    nb = 1 if nv >= thetas[j] else 0
                    if nb != h1[j]:
                        top_acc += top_w[j] if nb else -top_w[j]
                        h1[j] = nb
            else:
                for j, wt in var_adj[bit]:
                    nv = cur[j] - wt
                    cur[j] = nv
                    nb = 1 if nv >= thetas[j] else 0
                    if nb != h1[j]:
                        top_acc += top_w[j] if nb else -top_w[j]
                        h1[j] = nb
            if top_acc >= top_th:
                sat += 1
            prev_g = g
        return sat

    sat = eval_upper_boolean(circ, h1)
    prev_g = 0
    total = 1 << n
    for step in range(1, total):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        if (g & diff) != 0:
            for j, wt in var_adj[bit]:
                nv = cur[j] + wt
                cur[j] = nv
                h1[j] = 1 if nv >= thetas[j] else 0
        else:
            for j, wt in var_adj[bit]:
                nv = cur[j] - wt
                cur[j] = nv
                h1[j] = 1 if nv >= thetas[j] else 0
        sat += eval_upper_boolean(circ, h1)
        prev_g = g
    return sat


# ===========================================================================
# Core Exact Leaf Primitives (1D MITM & 2D Fenwick MITM, Full Op Accounting)
# ===========================================================================

def _gray_1d_sums(weights: Sequence[int]) -> Tuple[List[int], int]:
    """All 2^m subset sums of a 1D integer weight list via Gray code."""
    k = len(weights)
    m = 1 << k
    vals = [0] * m
    cur = 0
    prev_g = 0
    ops = 1
    for step in range(1, m):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        if (g & diff) != 0:
            cur += weights[bit]
        else:
            cur -= weights[bit]
        vals[step] = cur
        ops += 5
        prev_g = g
    return vals, ops


def exact_1d_ltf_mitm_count(weights: Sequence[int], theta: int) -> Tuple[int, int]:
    """Exact deterministic O(m * 2^{m/2}) count of {x in {0,1}^m : <w, x> >= theta}."""
    m = len(weights)
    # Remove zero-weight variables immediately
    nz = [int(v) for v in weights if v != 0]
    zero_vars = m - len(nz)
    k = len(nz)
    ops = m + 2
    if k == 0:
        return ((1 << m) if 0 >= theta else 0), ops

    # Exact min/max short-circuit
    min_s = sum(v for v in nz if v < 0)
    max_s = sum(v for v in nz if v > 0)
    ops += 2 * k + 2
    if min_s >= theta:
        return (1 << m), ops
    if max_s < theta:
        return 0, ops

    if k <= 4:
        vals, g_ops = _gray_1d_sums(nz)
        cnt = sum(1 for v in vals if v >= theta)
        return (cnt << zero_vars), ops + g_ops + 2 * len(vals)

    k_l = k // 2
    k_r = k - k_l
    l_vals, ops_l = _gray_1d_sums(nz[:k_l])
    r_vals, ops_r = _gray_1d_sums(nz[k_l:])
    l_vals.sort()
    r_vals.sort()
    m_l = len(l_vals)
    m_r = len(r_vals)
    ops += ops_l + ops_r + 2 * m_l * max(1, k_l) + 2 * m_r * max(1, k_r)

    cnt = 0
    ptr = m_l
    for rv in r_vals:
        need = theta - rv
        while ptr > 0 and l_vals[ptr - 1] >= need:
            ptr -= 1
            ops += 2
        cnt += m_l - ptr
        ops += 3
    return (cnt << zero_vars), ops


def exact_2d_ltf_fenwick_counts(
    w0: Sequence[int],
    th0: int,
    w1: Sequence[int],
    th1: int,
) -> Tuple[Tuple[int, int, int, int], int]:
    """Exact deterministic O(m * 2^{m/2}) joint counts (c00, c10, c01, c11) for 2 LTFs."""
    m = len(w0)
    active_idx = [i for i in range(m) if w0[i] != 0 or w1[i] != 0]
    zero_vars = m - len(active_idx)
    k = len(active_idx)
    ops = 2 * m + 2
    if k == 0:
        b0 = 1 if 0 >= th0 else 0
        b1 = 1 if 0 >= th1 else 0
        c = [0, 0, 0, 0]
        c[b0 | (b1 << 1)] = 1 << m
        return (c[0], c[1], c[2], c[3]), ops

    a0 = [int(w0[i]) for i in active_idx]
    a1 = [int(w1[i]) for i in active_idx]

    if k <= 4:
        total_k = 1 << k
        c = [0, 0, 0, 0]
        v0 = 0
        v1 = 0
        prev_g = 0
        c[(1 if 0 >= th0 else 0) | ((1 if 0 >= th1 else 0) << 1)] += 1
        for step in range(1, total_k):
            g = step ^ (step >> 1)
            diff = g ^ prev_g
            bit = diff.bit_length() - 1
            if (g & diff) != 0:
                v0 += a0[bit]
                v1 += a1[bit]
            else:
                v0 -= a0[bit]
                v1 -= a1[bit]
            c[(1 if v0 >= th0 else 0) | ((1 if v1 >= th1 else 0) << 1)] += 1
            prev_g = g
        ops += total_k * 8
        scale = 1 << zero_vars
        return (c[0] * scale, c[1] * scale, c[2] * scale, c[3] * scale), ops

    k_l = k // 2
    k_r = k - k_l
    m_l = 1 << k_l
    m_r = 1 << k_r
    l0, ops_l0 = _gray_1d_sums(a0[:k_l])
    l1, ops_l1 = _gray_1d_sums(a1[:k_l])
    r0, ops_r0 = _gray_1d_sums(a0[k_l:])
    r1, ops_r1 = _gray_1d_sums(a1[k_l:])
    ops += ops_l0 + ops_l1 + ops_r0 + ops_r1

    l_pairs = sorted(zip(l0, l1), key=lambda p: p[0])
    r_pairs = sorted(zip(r0, r1), key=lambda p: p[0])
    ops += 2 * m_l * max(1, k_l) + 2 * m_r * max(1, k_r)

    uniq_l1 = sorted(set(l1))
    u1_len = len(uniq_l1)
    ops += 2 * m_l * max(1, k_l) + u1_len
    l1_idx = {v: i + 1 for i, v in enumerate(uniq_l1)}
    bit = [0] * (u1_len + 1)

    l0_sorted = [p[0] for p in l_pairs]
    l1_sorted = sorted(l1)
    ops += 2 * m_l * max(1, k_l) + m_l

    c_g0 = 0
    c_g1 = 0
    for rv0, rv1 in r_pairs:
        c_g0 += m_l - bisect.bisect_left(l0_sorted, th0 - rv0)
        c_g1 += m_l - bisect.bisect_left(l1_sorted, th1 - rv1)
        ops += 2 * (2 * max(1, k_l) + 3)

    c_11 = 0
    ptr = m_l - 1
    inserted = 0
    for rv0, rv1 in r_pairs:
        need0 = th0 - rv0
        while ptr >= 0 and l_pairs[ptr][0] >= need0:
            idx = l1_idx[l_pairs[ptr][1]]
            while idx <= u1_len:
                bit[idx] += 1
                idx += idx & -idx
                ops += 3
            inserted += 1
            ptr -= 1
            ops += 4
        pos = bisect.bisect_left(uniq_l1, th1 - rv1)
        ops += 2 * max(1, k_l) + 3
        lt_cnt = 0
        q_idx = pos
        while q_idx > 0:
            lt_cnt += bit[q_idx]
            q_idx -= q_idx & -q_idx
            ops += 3
        c_11 += inserted - lt_cnt
        ops += 2

    tot_k = 1 << k
    c_10 = c_g0 - c_11
    c_01 = c_g1 - c_11
    c_00 = tot_k - c_g0 - c_g1 + c_11
    require(c_00 >= 0 and c_10 >= 0 and c_01 >= 0 and c_11 >= 0, "Negative 2D Fenwick count")
    scale = 1 << zero_vars
    return (c_00 * scale, c_10 * scale, c_01 * scale, c_11 * scale), ops


# ===========================================================================
# ROUTE 1A: Exact Independent-Set Collapse (IS-Collapse, Theorem 1A)
# ===========================================================================

def find_greedy_cooccurrence_is(
    n: int,
    layer1: Sequence[Tuple[Sequence[int], int]],
) -> Tuple[List[int], float, int]:
    """Deterministic min-degree greedy independent set K of the co-occurrence graph G_C.

    Every bottom gate has <= 1 variable in K, guaranteeing exact collapse of Layer 1 to literals!
    """
    adj: List[set[int]] = [set() for _ in range(n)]
    ops = n
    d2_sum = 0
    for w, _ in layer1:
        supp = [i for i, v in enumerate(w) if v != 0]
        d_j = len(supp)
        d2_sum += d_j * (d_j - 1)
        ops += n + d_j * d_j
        for a in range(d_j):
            u = supp[a]
            au = adj[u]
            for b in range(a + 1, d_j):
                v = supp[b]
                au.add(v)
                adj[v].add(u)

    alive = [True] * n
    deg = [len(adj[i]) for i in range(n)]
    kept: List[int] = []
    while True:
        best_v = -1
        best_d = n + 1
        for i in range(n):
            ops += 1
            if alive[i] and deg[i] < best_d:
                best_d = deg[i]
                best_v = i
        if best_v < 0:
            break
        kept.append(best_v)
        # Remove best_v and all its neighbors from alive
        to_remove = [best_v] + [u for u in adj[best_v] if alive[u]]
        for u in to_remove:
            alive[u] = False
        for u in to_remove:
            for nb in adj[u]:
                if alive[nb]:
                    deg[nb] -= 1
                ops += 2

    kept.sort()
    d2_avg = d2_sum / float(max(1, n))
    return kept, d2_avg, ops


def is_collapse_exact_capp(
    circ: Dict[str, Any],
    max_ops_abort: int | None = None,
) -> Dict[str, Any]:
    """Route 1A: Exact (0.0 error) deterministic online white-box #SAT/FastCAPP via IS-Collapse.

    Supports arbitrary-width depth-2 THR o THR (arbitrary W) AND depth-3 THR^3 with s_2 <= 2.
    Uses Gray-code traversal over E = [n] \\ K and exact 1D MITM (d=2) / 2D Fenwick (d=3, s2=2)
    on K with memoization of deduplicated collapsed leaf LTFs (all hash ops honestly counted!).
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    depth = int(circ["depth"])
    require(depth == 2 or (depth == 3 and int(circ["s2"]) <= 2), "IS-Collapse exact requires d=2 or d=3,s2<=2")

    layer1 = circ["layer1"]
    total = 1 << n
    kept, d2_avg, ops = find_greedy_cooccurrence_is(n, layer1)
    k_len = len(kept)
    kept_pos = {v: idx for idx, v in enumerate(kept)}
    elim = [i for i in range(n) if i not in kept_pos]
    e_len = len(elim)
    turan_lb = n / (1.0 + d2_avg)

    # Verify independent-set property: every gate touches at most 1 variable in K
    gate_k_idx: List[int] = [-1] * s1
    gate_k_wt: List[int] = [0] * s1
    thetas = [int(th) for _, th in layer1]
    # Sort eliminated variables by ASCENDING gate degree so the most-frequently-flipped Gray bits
    # update the fewest gates, guaranteeing average Gray update <= w / |E|!
    e_deg = [sum(1 for w, _ in layer1 if w[v] != 0) for v in elim]
    elim_sorted = [v for _, v in sorted(zip(e_deg, elim))]
    elim = elim_sorted
    ops += 2 * e_len * max(1, int(math.ceil(math.log2(max(2, e_len)))))
    e_adj: List[List[Tuple[int, int]]] = [[] for _ in range(e_len)]
    elim_pos = {v: idx for idx, v in enumerate(elim)}
    for j, (w, _) in enumerate(layer1):
        hits = 0
        for i, wt in enumerate(w):
            if wt == 0:
                continue
            if i in kept_pos:
                gate_k_idx[j] = kept_pos[i]
                gate_k_wt[j] = int(wt)
                hits += 1
            else:
                e_adj[elim_pos[i]].append((j, int(wt)))
        require(hits <= 1, f"IS violation: gate {j} touched {hits} variables in K")
    ops += s1 * n

    num_leaves = 1 << e_len
    est_leaf_ops = (k_len * (1 << (k_len // 2)) * 4 + s1) if k_len >= 2 else (s1 + 4)
    projected_ops = ops + num_leaves * max(4, min(est_leaf_ops, (1 << k_len) * 2))
    if max_ops_abort is not None and (k_len <= 1 or projected_ops > max_ops_abort):
        return {
            "algorithm": "Route1A-IS-Collapse-Exact",
            "status": "WALL_1B2_EXCEEDS_2N" if projected_ops >= total else "ABORTED_CAP",
            "n": n,
            "s1": s1,
            "depth": depth,
            "bottom_wires": circ["bottom_wires"],
            "D2_avg": round(d2_avg, 4),
            "turan_K_lb": round(turan_lb, 3),
            "K_size": k_len,
            "E_size": e_len,
            "ops_total": projected_ops,
            "ops_projected": True,
            "two_pow_n": total,
            "ratio_vs_2n": round(projected_ops / float(total), 6),
            "speedup_vs_2n": round(total / float(max(1, projected_ops)), 3),
            "sat_count": None,
            "est_prob": None,
            "certified_max_err": 0.0,
        }

    # Pre-split gates: gates with no variable in K contribute purely to offset; gates with 1 var in K
    # act as constant (0 or 1), +x_k (if w_k > 0 and cur < th <= cur + w_k), or (1-x_k) (if w_k < 0 and cur + w_k < th <= cur).
    cur = [0] * s1

    if depth == 2:
        top_w = circ["top_w"]
        top_th = int(circ["top_theta"])
        u_vec = [0] * k_len
        th_shift = top_th
        # Track each gate's current contribution mode to u_vec and th_shift so Gray updates are O(deg_E)!
        # mode_const[j] in {0, 1}: constant contribution to top_acc (subtracted from th_shift)
        # mode_lin[j] in {-1, 0, 1}: linear contribution * top_w[j] to u_vec[gate_k_idx[j]]
        mode_const = [0] * s1
        mode_lin = [0] * s1

        def _gate_mode(j: int, c_val: int) -> Tuple[int, int]:
            th = thetas[j]
            k_i = gate_k_idx[j]
            if k_i < 0:
                return (1 if c_val >= th else 0), 0
            wk = gate_k_wt[j]
            b0 = 1 if c_val >= th else 0
            b1 = 1 if (c_val + wk) >= th else 0
            # g(x_k) = b0 + (b1 - b0) * x_k
            return b0, b1 - b0

        for j in range(s1):
            c0, l0 = _gate_mode(j, 0)
            mode_const[j] = c0
            mode_lin[j] = l0
            tw = top_w[j]
            if c0:
                th_shift -= tw
            if l0 != 0:
                u_vec[gate_k_idx[j]] += l0 * tw
            ops += 6

        leaf_cache: Dict[Tuple[Tuple[int, ...], int], int] = {}
        sat = 0
        leaf_scale = 1 << k_len

        def _eval_current_leaf() -> int:
            nonlocal ops
            # Exact min/max short-circuit first (O(k_len))
            mn = 0
            mx = 0
            for v in u_vec:
                if v < 0:
                    mn += v
                elif v > 0:
                    mx += v
            ops += 2 * k_len + 2
            if mn >= th_shift:
                return leaf_scale
            if mx < th_shift:
                return 0
            key = (tuple(u_vec), th_shift)
            ops += k_len + 2
            cached = leaf_cache.get(key)
            if cached is not None:
                return cached
            cnt, l_ops = exact_1d_ltf_mitm_count(u_vec, th_shift)
            ops += l_ops
            leaf_cache[key] = cnt
            return cnt

        sat += _eval_current_leaf()
        prev_g = 0
        for step in range(1, num_leaves):
            g = step ^ (step >> 1)
            diff = g ^ prev_g
            bit = diff.bit_length() - 1
            turned_on = (g & diff) != 0
            ops += 4
            for j, wt in e_adj[bit]:
                nv = cur[j] + wt if turned_on else cur[j] - wt
                cur[j] = nv
                nc, nl = _gate_mode(j, nv)
                oc = mode_const[j]
                ol = mode_lin[j]
                if nc != oc or nl != ol:
                    tw = top_w[j]
                    if nc != oc:
                        th_shift -= (nc - oc) * tw
                        mode_const[j] = nc
                    if nl != ol:
                        u_vec[gate_k_idx[j]] += (nl - ol) * tw
                        mode_lin[j] = nl
                ops += 8
            sat += _eval_current_leaf()
            prev_g = g

        status = "EXACT_SUB_2N" if ops < total else "WALL_1B2_EXCEEDS_2N"
        return {
            "algorithm": "Route1A-IS-Collapse-Exact",
            "status": status,
            "n": n,
            "s1": s1,
            "depth": 2,
            "bottom_wires": circ["bottom_wires"],
            "D2_avg": round(d2_avg, 4),
            "turan_K_lb": round(turan_lb, 3),
            "K_size": k_len,
            "E_size": e_len,
            "unique_leaf_ltfs": len(leaf_cache),
            "sat_count": sat,
            "sure_ones": sat,
            "sure_zeros": total - sat,
            "est_prob": round(sat / float(total), 6),
            "certified_max_err": 0.0,
            "ops_total": ops,
            "ops_projected": False,
            "two_pow_n": total,
            "brute_wire_ops": total * int(circ["total_wires"]),
            "ratio_vs_2n": round(ops / float(total), 6),
            "speedup_vs_2n": round(total / float(max(1, ops)), 3),
            "speedup_vs_brute_wires": round((total * int(circ["total_wires"])) / float(max(1, ops)), 3),
        }

    # Depth 3 with s_2 <= 2: each leaf collapses Layer 1 to literals, giving s_2 LTFs on K!
    s2 = int(circ["s2"])
    layer2 = circ["layer2"]
    top_w = circ["top_w"]
    top_th = int(circ["top_theta"])
    bool_top = [0] * (1 << s2)
    for mask in range(1 << s2):
        acc = sum(top_w[m_i] for m_i in range(s2) if (mask >> m_i) & 1)
        bool_top[mask] = 1 if acc >= top_th else 0

    u_vecs = [[0] * k_len for _ in range(s2)]
    th_shifts = [int(th2) for _, th2 in layer2]
    mode_const = [0] * s1
    mode_lin = [0] * s1

    def _gate_mode_d3(j: int, c_val: int) -> Tuple[int, int]:
        th = thetas[j]
        k_i = gate_k_idx[j]
        if k_i < 0:
            return (1 if c_val >= th else 0), 0
        wk = gate_k_wt[j]
        b0 = 1 if c_val >= th else 0
        b1 = 1 if (c_val + wk) >= th else 0
        return b0, b1 - b0

    for j in range(s1):
        c0, l0 = _gate_mode_d3(j, 0)
        mode_const[j] = c0
        mode_lin[j] = l0
        for m_i in range(s2):
            wt2 = layer2[m_i][0][j]
            if c0:
                th_shifts[m_i] -= wt2
            if l0 != 0:
                u_vecs[m_i][gate_k_idx[j]] += l0 * wt2
        ops += 4 * s2 + 4

    leaf_cache_d3: Dict[Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]], int] = {}
    sat = 0

    def _eval_leaf_d3() -> int:
        nonlocal ops
        key = (tuple(tuple(uv) for uv in u_vecs), tuple(th_shifts))
        ops += s2 * k_len + 2
        cached = leaf_cache_d3.get(key)
        if cached is not None:
            return cached
        if s2 == 1:
            cnt1, l_ops = exact_1d_ltf_mitm_count(u_vecs[0], th_shifts[0])
            ops += l_ops
            cnt0 = (1 << k_len) - cnt1
            ans = (cnt1 if bool_top[1] else 0) + (cnt0 if bool_top[0] else 0)
        else:
            counts, l_ops = exact_2d_ltf_fenwick_counts(u_vecs[0], th_shifts[0], u_vecs[1], th_shifts[1])
            ops += l_ops
            ans = sum(counts[m_k] for m_k in range(4) if bool_top[m_k])
        leaf_cache_d3[key] = ans
        return ans

    sat += _eval_leaf_d3()
    prev_g = 0
    for step in range(1, num_leaves):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        turned_on = (g & diff) != 0
        ops += 4
        for j, wt in e_adj[bit]:
            nv = cur[j] + wt if turned_on else cur[j] - wt
            cur[j] = nv
            nc, nl = _gate_mode_d3(j, nv)
            oc = mode_const[j]
            ol = mode_lin[j]
            if nc != oc or nl != ol:
                dc = nc - oc
                dl = nl - ol
                mode_const[j] = nc
                mode_lin[j] = nl
                k_i = gate_k_idx[j]
                for m_i in range(s2):
                    wt2 = layer2[m_i][0][j]
                    if dc:
                        th_shifts[m_i] -= dc * wt2
                    if dl:
                        u_vecs[m_i][k_i] += dl * wt2
                ops += 4 * s2
            ops += 6
        sat += _eval_leaf_d3()
        prev_g = g

    status = "EXACT_SUB_2N" if ops < total else "WALL_1B2_EXCEEDS_2N"
    return {
        "algorithm": "Route1A-IS-Collapse-Exact-Depth3",
        "status": status,
        "n": n,
        "s1": s1,
        "s2": s2,
        "depth": 3,
        "bottom_wires": circ["bottom_wires"],
        "D2_avg": round(d2_avg, 4),
        "turan_K_lb": round(turan_lb, 3),
        "K_size": k_len,
        "E_size": e_len,
        "unique_leaf_states": len(leaf_cache_d3),
        "sat_count": sat,
        "sure_ones": sat,
        "sure_zeros": total - sat,
        "est_prob": round(sat / float(total), 6),
        "certified_max_err": 0.0,
        "ops_total": ops,
        "ops_projected": False,
        "two_pow_n": total,
        "brute_wire_ops": total * int(circ["total_wires"]),
        "ratio_vs_2n": round(ops / float(total), 6),
        "speedup_vs_2n": round(total / float(max(1, ops)), 3),
        "speedup_vs_brute_wires": round((total * int(circ["total_wires"])) / float(max(1, ops)), 3),
    }


# ===========================================================================
# ROUTE 1B-1: Deterministic Critical-Index / Heavy-Weight Branch-and-Prune
# (Exact Kleene + Exact Integer-Safe Hoeffding Tail Freezing + Component DP)
# ===========================================================================

def _exact_hoeffding_tail_bound(
    cur_sum: int,
    rem_sum: int,
    rem_l2sq: int,
    theta: int,
) -> Tuple[int, float]:
    """Exact arbitrary-precision integer-safe Hoeffding upper bound on Pr[g(x) != majority_bit].

    ZERO float64 cancellation even for W > 2^{52} (e.g. W = 2^{80}):
      - Computes exact integer diff2 = 2 * (cur_sum - theta) + rem_sum.
      - diff2 < 0 <=> E[S] < theta (maj = 0, exact doubled margin margin2 = -diff2 > 0).
      - diff2 >= 0 <=> E[S] >= theta (maj = 1, exact doubled margin margin2 = diff2 + 2 > 0).
      - Exact Hoeffding exponent is -num / den where num = margin2^2, den = 2 * rem_l2sq.
      - Uses exact floor-quantized ratio q_fine = (num * 1024) // den so exp(-(q_fine / 1024))
        is GUARANTEED >= exp(-num / den), and caps exponent at -700.0 (returning exp(-700.0) > 0,
        NEVER 0.0!) so it remains a strict mathematical upper bound for arbitrarily large n and W!
    """
    if rem_l2sq <= 0:
        return (1 if cur_sum >= theta else 0), 0.0
    diff2 = 2 * (cur_sum - theta) + rem_sum
    if diff2 < 0:
        maj = 0
        margin2 = -diff2
    else:
        maj = 1
        margin2 = diff2 + 2
    num = margin2 * margin2
    den = 2 * rem_l2sq
    # Exact conservative lower bound on num / den (guaranteed <= true num / den => upper bound on exp)
    q_fine = (num * 1024) // den
    if q_fine >= 700 * 1024:
        return maj, math.exp(-700.0)
    return maj, min(1.0, math.exp(-float(q_fine) / 1024.0))


def _exact_ceil_leaf_bad(leaf_sz: int, err_sum: float) -> int:
    """Exact integer-safe upward ceiling of leaf_sz * min(1.0, err_sum * (1 + 1e-12)).

    Avoids float64 precision loss on large integer leaf_sz by scaling err_sum into exact 53-bit
    fixed-point integer numerator before multiplying by leaf_sz.
    """
    if err_sum <= 0.0:
        return 0
    safe_err = min(1.0, err_sum * (1.0 + 1e-12))
    if safe_err >= 1.0:
        return leaf_sz
    scale_bits = 53
    scale = 1 << scale_bits
    err_num = int(math.ceil(safe_err * float(scale)))
    if err_num >= scale:
        return leaf_sz
    return min(leaf_sz, (leaf_sz * err_num + (scale - 1)) >> scale_bits)


def _exact_top_dp_independent_components(
    comp_dists: Sequence[List[Tuple[int, int]]],
    top_th: int,
    fixed_top_acc: int,
) -> Tuple[int, int]:
    """Exact integer-weight DP combining independent component contributions to depth-2 top gate."""
    dp: Dict[int, int] = {fixed_top_acc: 1}
    ops = 2
    for dist in comp_dists:
        nxt: Dict[int, int] = {}
        for acc_v, cnt_v in dp.items():
            for delta_w, c_cnt in dist:
                nv = acc_v + delta_w
                nxt[nv] = nxt.get(nv, 0) + cnt_v * c_cnt
                ops += 4
        dp = nxt
    sat = 0
    for acc_v, cnt_v in dp.items():
        if acc_v >= top_th:
            sat += cnt_v
        ops += 2
    return sat, ops


def critical_index_branch_prune_capp(
    circ: Dict[str, Any],
    delta_gate: float = 1e-4,
    max_nodes: int = 200_000,
) -> Dict[str, Any]:
    """Route 1B-1: Deterministic Critical-Index + Hub Branch-and-Prune FastCAPP.

    100% deterministic, ZERO 2^n table, exact integer soundness:
      sure_ones <= exact_sat <= 2^n - sure_zeros.
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    depth = int(circ["depth"])
    layer1 = circ["layer1"]
    thetas = [int(th) for _, th in layer1]
    total = 1 << n

    # Precompute initial residual stats per gate
    ws = [list(w) for w, _ in layer1]
    init_min = [sum(v for v in w if v < 0) for w in ws]
    init_max = [sum(v for v in w if v > 0) for w in ws]
    init_sum = [sum(w) for w in ws]
    init_l2sq = [sum(v * v for v in w) for w in ws]
    ops = s1 * n * 4

    sure_ones = 0
    sure_zeros = 0
    ambig_inputs = 0
    nodes_visited = 0
    pruned_exact = 0
    pruned_hoeffding = 0
    solved_leaf_mitm = 0
    aborted_nodes = 0

    def _recurse(
        free_vars: List[int],
        cur_sums: List[int],
        rem_mins: List[int],
        rem_maxs: List[int],
        rem_sums: List[int],
        rem_l2sqs: List[int],
    ) -> None:
        nonlocal ops, sure_ones, sure_zeros, ambig_inputs
        nonlocal nodes_visited, pruned_exact, pruned_hoeffding, solved_leaf_mitm, aborted_nodes

        nodes_visited += 1
        m = len(free_vars)
        leaf_sz = 1 << m

        # Step 1: Exact gate fixing + Kleene absorption
        h1_exact = [BOT] * s1
        active_gates: List[int] = []
        for j in range(s1):
            c_v = cur_sums[j]
            th = thetas[j]
            if c_v + rem_mins[j] >= th:
                h1_exact[j] = 1
            elif c_v + rem_maxs[j] < th:
                h1_exact[j] = 0
            else:
                active_gates.append(j)
        ops += 4 * s1

        kv_exact, k_ops = eval_upper_kleene(circ, h1_exact)
        ops += k_ops
        if kv_exact == 1:
            sure_ones += leaf_sz
            pruned_exact += 1
            return
        if kv_exact == 0:
            sure_zeros += leaf_sz
            pruned_exact += 1
            return

        if m == 0:
            # Should never reach here since rem_mins == rem_maxs == 0 forces exact evaluation
            raise RuntimeError("Unresolved zero-variable leaf")

        # Step 2: Exact integer-safe Hoeffding tail freezing (union bound over frozen gates!)
        if delta_gate > 0.0:
            h1_tail = list(h1_exact)
            tail_err = 0.0
            frozen_any = False
            for j in active_gates:
                maj, p_fail = _exact_hoeffding_tail_bound(
                    cur_sums[j], rem_sums[j], rem_l2sqs[j], thetas[j]
                )
                ops += 8
                if p_fail <= delta_gate:
                    h1_tail[j] = maj
                    tail_err += p_fail
                    frozen_any = True
            if frozen_any and tail_err < 0.25:
                kv_tail, kt_ops = eval_upper_kleene(circ, h1_tail)
                ops += kt_ops
                if kv_tail in (0, 1):
                    max_bad = _exact_ceil_leaf_bad(leaf_sz, tail_err)
                    cert = leaf_sz - max_bad
                    if kv_tail == 1:
                        sure_ones += cert
                    else:
                        sure_zeros += cert
                    ambig_inputs += max_bad
                    pruned_hoeffding += 1
                    return

        # Step 3: Exact leaf solvers when few active gates OR independent components remain
        n_act = len(active_gates)
        up_eval_cost = s1 * (circ.get("s2", 1) + 1)
        if n_act == 1:
            g0 = active_gates[0]
            w_sub = [ws[g0][i] for i in free_vars]
            cnt1, m_ops = exact_1d_ltf_mitm_count(w_sub, thetas[g0] - cur_sums[g0])
            ops += m_ops + m
            cnt0 = leaf_sz - cnt1
            h_if0 = list(h1_exact)
            h_if0[g0] = 0
            h_if1 = list(h1_exact)
            h_if1[g0] = 1
            v0 = eval_upper_boolean(circ, h_if0)
            v1 = eval_upper_boolean(circ, h_if1)
            ops += 2 * up_eval_cost
            ones_here = (cnt0 if v0 else 0) + (cnt1 if v1 else 0)
            sure_ones += ones_here
            sure_zeros += leaf_sz - ones_here
            solved_leaf_mitm += 1
            return

        if n_act == 2:
            g0, g1 = active_gates[0], active_gates[1]
            w0_sub = [ws[g0][i] for i in free_vars]
            w1_sub = [ws[g1][i] for i in free_vars]
            counts, m_ops = exact_2d_ltf_fenwick_counts(
                w0_sub, thetas[g0] - cur_sums[g0], w1_sub, thetas[g1] - cur_sums[g1]
            )
            ops += m_ops + 2 * m
            ones_here = 0
            for mask in range(4):
                h_try = list(h1_exact)
                h_try[g0] = mask & 1
                h_try[g1] = (mask >> 1) & 1
                if eval_upper_boolean(circ, h_try):
                    ones_here += counts[mask]
            ops += 4 * up_eval_cost
            sure_ones += ones_here
            sure_zeros += leaf_sz - ones_here
            solved_leaf_mitm += 1
            return

        # Check depth-2 exact component factorization (every active free variable has active deg <= 1!)
        if depth == 2:
            var_deg = [0] * m
            gate_vars: Dict[int, List[int]] = {j: [] for j in active_gates}
            max_deg = 0
            for pos_i, var_i in enumerate(free_vars):
                for j in active_gates:
                    if ws[j][var_i] != 0:
                        var_deg[pos_i] += 1
                        gate_vars[j].append(var_i)
                if var_deg[pos_i] > max_deg:
                    max_deg = var_deg[pos_i]
            ops += m * n_act
            if max_deg <= 1:
                # All active gates depend on strictly disjoint variable sets => exact 1D MITM + DP!
                top_w = circ["top_w"]
                fixed_acc = sum(top_w[j] for j in range(s1) if h1_exact[j] == 1)
                used_vars = 0
                comp_dists: List[List[Tuple[int, int]]] = []
                for j in active_gates:
                    gv = gate_vars[j]
                    used_vars += len(gv)
                    w_sub = [ws[j][i] for i in gv]
                    cnt1, m_ops = exact_1d_ltf_mitm_count(w_sub, thetas[j] - cur_sums[j])
                    ops += m_ops
                    cnt0 = (1 << len(gv)) - cnt1
                    tw = top_w[j]
                    comp_dists.append([(0, cnt0), (tw, cnt1)])
                irrel_scale = 1 << (m - used_vars)
                ones_base, dp_ops = _exact_top_dp_independent_components(
                    comp_dists, int(circ["top_theta"]), fixed_acc
                )
                ops += dp_ops
                ones_here = ones_base * irrel_scale
                sure_ones += ones_here
                sure_zeros += leaf_sz - ones_here
                solved_leaf_mitm += 1
                return

        if nodes_visited >= max_nodes:
            ambig_inputs += leaf_sz
            aborted_nodes += 1
            return

        # Step 4: Deterministic Critical-Index / Hub branching variable selection
        # Maximizes sum_{j active} (w_{j,i}^2 / rem_l2sq_j), preferring both heavy critical-index
        # variables (w^2/l2sq ~ 1) AND high-degree hub variables shared across active gates!
        best_pos = 0
        best_score = -1.0
        for pos_i, var_i in enumerate(free_vars):
            sc = 0.0
            for j in active_gates:
                wt = ws[j][var_i]
                if wt != 0:
                    l2 = rem_l2sqs[j]
                    sc += (float(wt * wt) / float(l2)) if l2 > 0 else 1.0
            if sc > best_score:
                best_score = sc
                best_pos = pos_i
        ops += m * n_act * 2

        pick_var = free_vars[best_pos]
        nxt_free = free_vars[:best_pos] + free_vars[best_pos + 1 :]
        nxt_mins = list(rem_mins)
        nxt_maxs = list(rem_maxs)
        nxt_sums = list(rem_sums)
        nxt_l2 = list(rem_l2sqs)
        cur0 = list(cur_sums)
        cur1 = list(cur_sums)
        for j in range(s1):
            wt = ws[j][pick_var]
            if wt != 0:
                if wt < 0:
                    nxt_mins[j] -= wt
                else:
                    nxt_maxs[j] -= wt
                nxt_sums[j] -= wt
                nxt_l2[j] -= wt * wt
                cur1[j] += wt
        ops += 6 * s1

        _recurse(nxt_free, cur0, nxt_mins, nxt_maxs, nxt_sums, nxt_l2)
        _recurse(nxt_free, cur1, nxt_mins, nxt_maxs, nxt_sums, nxt_l2)

    _recurse(list(range(n)), [0] * s1, init_min, init_max, init_sum, init_l2sq)
    require(sure_ones + sure_zeros + ambig_inputs == total, "Branch-and-Prune count conservation mismatch")

    p_lo = sure_ones / float(total)
    p_hi = (total - sure_zeros) / float(total)
    est_mid = 0.5 * (p_lo + p_hi)
    cert_err = 0.5 * (p_hi - p_lo)
    status = "SUB_2N_CERTIFIED" if (ops < total and cert_err <= 0.05) else (
        "SUB_2N_WIDE_ERR" if ops < total else "WALL_1B2_EXCEEDS_2N"
    )
    return {
        "algorithm": "Route1B-CriticalIndex-BranchPrune",
        "status": status,
        "n": n,
        "s1": s1,
        "depth": depth,
        "bottom_wires": circ["bottom_wires"],
        "delta_gate": delta_gate,
        "nodes_visited": nodes_visited,
        "pruned_exact": pruned_exact,
        "pruned_hoeffding": pruned_hoeffding,
        "solved_leaf_mitm": solved_leaf_mitm,
        "aborted_nodes": aborted_nodes,
        "sure_ones": sure_ones,
        "sure_zeros": sure_zeros,
        "ambig_inputs": ambig_inputs,
        "p_lo": round(p_lo, 6),
        "p_hi": round(p_hi, 6),
        "est_midpoint": round(est_mid, 6),
        "certified_max_err": round(cert_err, 6),
        "ops_total": ops,
        "ops_projected": False,
        "two_pow_n": total,
        "ratio_vs_2n": round(ops / float(total), 6),
        "speedup_vs_2n": round(total / float(max(1, ops)), 3),
    }


# ===========================================================================
# ROUTE 1B-2: Derandomized Method-of-Conditional-Expectations p-Restriction
# + Critical-Index Separation + Hoeffding Leaf Collapse (Theorem 1B)
# ===========================================================================

def _compute_critical_index(w: Sequence[int], eta: float, max_t: int) -> Tuple[List[int], List[int], int]:
    """Compute top heavy variables H_j (up to critical index tau <= max_t) and remaining tail U_j."""
    nz = sorted(((abs(int(v)), i) for i, v in enumerate(w) if v != 0), reverse=True)
    ops = len(w) + len(nz) * max(1, int(math.ceil(math.log2(max(2, len(nz))))))
    rem_l2sq = sum(m * m for m, _ in nz)
    heavy: List[int] = []
    idx = 0
    while idx < len(nz) and len(heavy) < max_t:
        mag, var_i = nz[idx]
        if rem_l2sq <= 0 or float(mag * mag) > (eta * eta) * float(rem_l2sq):
            heavy.append(var_i)
            rem_l2sq -= mag * mag
            idx += 1
        else:
            break
        ops += 4
    tail = [var_i for _, var_i in nz[idx:]]
    return heavy, tail, ops


def derandomized_rr_ci_capp(
    circ: Dict[str, Any],
    target_k: int,
    delta_hi_fanin: int = 5,
    eta_reg: float = 0.35,
    delta_gate: float = 1e-3,
    leaf_surv_cap: int = 2,
) -> Dict[str, Any]:
    """Route 1B-2: Deterministic Method-of-Conditional-Expectations p-Restriction + Critical-Index
    Separation + Hoeffding Tail Freezing + Exact 1D/2D Leaf Collapse (Theorem 1B).

    Deterministically selects subset K of size `target_k` by minimizing the exact degree-2
    conditional-expectation potential Phi(K) one variable at a time (ZERO randomness!),
    iterates E = [n] \\ K in Gray-code order, collapses <=1-var gates into the top LTF,
    applies exact + Hoeffding freezing to surviving multi-var gates, solves good leaves
    (<= 1 surviving multi-var gate via exact 1D/2D Fenwick MITM), and aborts rare bad leaves
    as `ambig` for 100% deterministic certified interval soundness!
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    require(circ["depth"] == 2, "derandomized_rr_ci_capp targets depth-2 THR o THR")
    require(1 <= target_k < n, f"Invalid target_k={target_k} for n={n}")
    layer1 = circ["layer1"]
    thetas = [int(th) for _, th in layer1]
    top_w = circ["top_w"]
    top_th = int(circ["top_theta"])
    total = 1 << n

    p = target_k / float(n)
    ops = 0

    # Classify gates into low-fan-in (<= delta_hi_fanin) and high-fan-in (> delta_hi_fanin)
    low_pairs: List[List[int]] = [[] for _ in range(n)]  # pair incidence for degree-2 term
    lin_pen = [0.0] * n
    max_t = max(2, min(n // 2, int(round(1.0 / max(0.05, eta_reg * eta_reg)))))
    low_count = 0
    high_count = 0
    for w, _ in layer1:
        supp = [i for i, v in enumerate(w) if v != 0]
        if len(supp) <= delta_hi_fanin:
            low_count += 1
            for a in range(len(supp)):
                u = supp[a]
                for b in range(a + 1, len(supp)):
                    v = supp[b]
                    low_pairs[u].append(v)
                    low_pairs[v].append(u)
            ops += len(supp) * len(supp)
        else:
            high_count += 1
            heavy, tail, ci_ops = _compute_critical_index(w, eta_reg, max_t)
            ops += ci_ops
            # Heavy variables carry unit penalty 1.0 (keep them in E!)
            for v in heavy:
                lin_pen[v] += 1.0
            # Include 1[tau_j <= max_t] indicator matching Theorem 1B!
            if len(heavy) < max_t and tail:
                tail_l2sq = sum(w[v] * w[v] for v in tail)
                if tail_l2sq > 0:
                    coeff = 1.0 / (2.0 * math.sqrt(max(1e-6, p)) * float(tail_l2sq))
                    for v in tail:
                        lin_pen[v] += coeff * float(w[v] * w[v])
            ops += len(heavy) + len(tail) * 3

    # Exact Method of Conditional Expectations to choose K of size target_k:
    # At each variable i in 0..n-1, compare E[Phi | Z_i = 1] vs E[Phi | Z_i = 0] while respecting budget.
    # For exact size target_k, greedily pick the `target_k` variables with smallest marginal increase
    # in the degree-2 potential (standard conditional-expectation tie-break with exact size constraint).
    in_k = [False] * n
    kept: List[int] = []
    # Current marginal cost if variable i is added to K (given already-chosen K and remaining prob p)
    for _ in range(target_k):
        best_i = -1
        best_cost = float("inf")
        rem_slots = target_k - len(kept)
        rem_pool = n - len(kept)
        p_rem = max(0.0, (rem_slots - 1) / float(max(1, rem_pool - 1)))
        for i in range(n):
            if in_k[i]:
                continue
            # Marginal increase in degree-2 potential: lin_pen[i] + sum_{u in low_pairs[i]} (1 if u in K else p_rem)
            cost = lin_pen[i]
            for nb in low_pairs[i]:
                cost += 1.0 if in_k[nb] else p_rem
            ops += len(low_pairs[i]) + 2
            if cost < best_cost:
                best_cost = cost
                best_i = i
        in_k[best_i] = True
        kept.append(best_i)
    kept.sort()
    k_len = len(kept)
    kept_pos = {v: idx for idx, v in enumerate(kept)}
    elim = [i for i in range(n) if i not in kept_pos]
    e_len = len(elim)
    elim_pos = {v: idx for idx, v in enumerate(elim)}

    # Pre-split gates into K-support (0, 1, or >= 2 variables in K)
    e_adj: List[List[Tuple[int, int]]] = [[] for _ in range(e_len)]
    gate_k_supp: List[List[Tuple[int, int]]] = []
    gate_k_min = [0] * s1
    gate_k_max = [0] * s1
    gate_k_sum = [0] * s1
    gate_k_l2sq = [0] * s1
    multi_k_gates: List[int] = []
    for j, (w, _) in enumerate(layer1):
        ks: List[Tuple[int, int]] = []
        for i, wt in enumerate(w):
            if wt == 0:
                continue
            if i in kept_pos:
                ks.append((kept_pos[i], int(wt)))
                if wt < 0:
                    gate_k_min[j] += int(wt)
                else:
                    gate_k_max[j] += int(wt)
                gate_k_sum[j] += int(wt)
                gate_k_l2sq[j] += int(wt) * int(wt)
            else:
                e_adj[elim_pos[i]].append((j, int(wt)))
        gate_k_supp.append(ks)
        if len(ks) >= 2:
            multi_k_gates.append(j)
    ops += s1 * n

    num_leaves = 1 << e_len
    leaf_scale = 1 << k_len
    cur = [0] * s1
    sure_ones = 0
    sure_zeros = 0
    ambig_inputs = 0
    good_leaves_0 = 0
    good_leaves_1 = 0
    aborted_heavy_leaves = 0
    hoeffding_frozen_total = 0
    cache_1d: Dict[Tuple[Tuple[int, ...], int], int] = {}
    cache_2d: Dict[Tuple[Tuple[int, ...], int, int, int], int] = {}

    def _solve_leaf() -> None:
        nonlocal ops, sure_ones, sure_zeros, ambig_inputs
        nonlocal good_leaves_0, good_leaves_1, aborted_heavy_leaves, hoeffding_frozen_total

        u_top = [0] * k_len
        th_top = top_th
        surv: List[int] = []
        tail_err = 0.0

        for j in range(s1):
            c_v = cur[j]
            th = thetas[j]
            ks = gate_k_supp[j]
            tw = top_w[j]
            if not ks:
                if c_v >= th:
                    th_top -= tw
                ops += 2
            elif len(ks) == 1:
                ki, wk = ks[0]
                b0 = 1 if c_v >= th else 0
                b1 = 1 if (c_v + wk) >= th else 0
                if b0:
                    th_top -= tw
                if b1 != b0:
                    u_top[ki] += (b1 - b0) * tw
                ops += 5
            else:
                # Multi-variable gate on K: exact fix -> Hoeffding tail freeze -> survive
                if c_v + gate_k_min[j] >= th:
                    th_top -= tw
                    ops += 3
                elif c_v + gate_k_max[j] < th:
                    ops += 3
                else:
                    maj, p_fail = _exact_hoeffding_tail_bound(c_v, gate_k_sum[j], gate_k_l2sq[j], th)
                    ops += 8
                    if p_fail <= delta_gate and tail_err + p_fail < 0.20:
                        if maj == 1:
                            th_top -= tw
                        tail_err += p_fail
                        hoeffding_frozen_total += 1
                    else:
                        surv.append(j)

        n_surv = len(surv)
        max_bad = _exact_ceil_leaf_bad(leaf_scale, tail_err) if tail_err > 0.0 else 0

        if n_surv == 0:
            key1 = (tuple(u_top), th_top)
            ops += k_len + 2
            cnt1 = cache_1d.get(key1)
            if cnt1 is None:
                cnt1, m_ops = exact_1d_ltf_mitm_count(u_top, th_top)
                ops += m_ops
                cache_1d[key1] = cnt1
            cnt0 = leaf_scale - cnt1
            # Accounting for Hoeffding violations: at most max_bad inputs can flip
            sure_ones += max(0, cnt1 - max_bad)
            sure_zeros += max(0, cnt0 - max_bad)
            ambig_inputs += leaf_scale - max(0, cnt1 - max_bad) - max(0, cnt0 - max_bad)
            good_leaves_0 += 1
            return

        if n_surv == 1:
            g0 = surv[0]
            th_g0 = thetas[g0] - cur[g0]
            key2 = (tuple(u_top), th_top, g0, th_g0)
            ops += k_len + 4
            cnt1 = cache_2d.get(key2)
            if cnt1 is None:
                w_g0 = [0] * k_len
                for ki, wk in gate_k_supp[g0]:
                    w_g0[ki] = wk
                tw_g0 = top_w[g0]
                # Exact 2D Fenwick MITM for <u_top, x> + tw_g0 * 1[<w_g0, x> >= th_g0] >= th_top:
                c_a, ops_a = exact_2d_ltf_fenwick_counts(w_g0, th_g0, u_top, th_top)
                c_b, ops_b = exact_2d_ltf_fenwick_counts(w_g0, th_g0, u_top, th_top - tw_g0)
                ops += ops_a + ops_b + k_len
                cnt1 = c_a[2] + c_b[3]
                cache_2d[key2] = cnt1
            cnt0 = leaf_scale - cnt1
            sure_ones += max(0, cnt1 - max_bad)
            sure_zeros += max(0, cnt0 - max_bad)
            ambig_inputs += leaf_scale - max(0, cnt1 - max_bad) - max(0, cnt0 - max_bad)
            good_leaves_1 += 1
            return

        if n_surv <= leaf_surv_cap and k_len <= 10:
            # Small leaf fallback: exact Gray-code over K (only when k_len <= 10 and n_surv <= cap)
            w_surv = []
            th_surv = []
            tw_surv = []
            for gj in surv:
                wg = [0] * k_len
                for ki, wk in gate_k_supp[gj]:
                    wg[ki] = wk
                w_surv.append(wg)
                th_surv.append(thetas[gj] - cur[gj])
                tw_surv.append(top_w[gj])
            cur_u = 0
            cur_g = [0] * n_surv
            acc0 = (0 + sum(tw_surv[r] for r in range(n_surv) if 0 >= th_surv[r]))
            cnt1 = 1 if acc0 >= th_top else 0
            pg = 0
            for st in range(1, leaf_scale):
                gg = st ^ (st >> 1)
                df = gg ^ pg
                bt = df.bit_length() - 1
                if (gg & df) != 0:
                    cur_u += u_top[bt]
                    for r in range(n_surv):
                        cur_g[r] += w_surv[r][bt]
                else:
                    cur_u -= u_top[bt]
                    for r in range(n_surv):
                        cur_g[r] -= w_surv[r][bt]
                tot_a = cur_u
                for r in range(n_surv):
                    if cur_g[r] >= th_surv[r]:
                        tot_a += tw_surv[r]
                if tot_a >= th_top:
                    cnt1 += 1
                pg = gg
            ops += leaf_scale * (4 * n_surv + 5)
            cnt0 = leaf_scale - cnt1
            sure_ones += max(0, cnt1 - max_bad)
            sure_zeros += max(0, cnt0 - max_bad)
            ambig_inputs += leaf_scale - max(0, cnt1 - max_bad) - max(0, cnt0 - max_bad)
            good_leaves_1 += 1
            return

        # Rare bad leaf: abort as AMBIGUOUS in O(1) ops (100% deterministic soundness!)
        ambig_inputs += leaf_scale
        aborted_heavy_leaves += 1

    _solve_leaf()
    prev_g = 0
    for step in range(1, num_leaves):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        turned_on = (g & diff) != 0
        ops += 4
        for j, wt in e_adj[bit]:
            if turned_on:
                cur[j] += wt
            else:
                cur[j] -= wt
            ops += 2
        _solve_leaf()
        prev_g = g

    require(sure_ones + sure_zeros + ambig_inputs == total, "RR-CI count conservation mismatch")
    p_lo = sure_ones / float(total)
    p_hi = (total - sure_zeros) / float(total)
    est_mid = 0.5 * (p_lo + p_hi)
    cert_err = 0.5 * (p_hi - p_lo)
    status = "SUB_2N_CERTIFIED" if (ops < total and cert_err <= 0.05) else (
        "SUB_2N_WIDE_ERR" if ops < total else "WALL_1B2_EXCEEDS_2N"
    )
    return {
        "algorithm": "Route1B-Derandomized-RR-CI",
        "status": status,
        "n": n,
        "s1": s1,
        "bottom_wires": circ["bottom_wires"],
        "low_fanin_gates": low_count,
        "high_fanin_gates": high_count,
        "K_size": k_len,
        "E_size": e_len,
        "multi_k_gates_static": len(multi_k_gates),
        "good_leaves_0_surv": good_leaves_0,
        "good_leaves_1_or_small": good_leaves_1,
        "aborted_heavy_leaves": aborted_heavy_leaves,
        "hoeffding_frozen_total": hoeffding_frozen_total,
        "sure_ones": sure_ones,
        "sure_zeros": sure_zeros,
        "ambig_inputs": ambig_inputs,
        "p_lo": round(p_lo, 6),
        "p_hi": round(p_hi, 6),
        "est_midpoint": round(est_mid, 6),
        "certified_max_err": round(cert_err, 6),
        "ops_total": ops,
        "ops_projected": False,
        "two_pow_n": total,
        "ratio_vs_2n": round(ops / float(total), 6),
        "speedup_vs_2n": round(total / float(max(1, ops)), 3),
    }


# ===========================================================================
# ROUTE 2: Exact Rational Rank Extraction + Adaptive Dual-KD-Tree Kleene
# (ZERO Empty Tensor Cells, ZERO 3^{s_1} Table, Exact Integer Soundness!)
# ===========================================================================

def exact_rational_row_basis(
    layer1: Sequence[Tuple[Sequence[int], int]],
) -> Tuple[List[int], List[List[int]], List[int], int]:
    """Exact rational Gaussian elimination over Q finding pivot rows of W_1 and exact integer
    cleared reconstruction: D_j * w^{(j)} = sum_{t=0}^{r-1} A[j][t] * w^{(pivot[t])}, D_j > 0.

    Returns (pivot_rows, A_int, D_int, ops). Zero floating-point drift!
    """
    s1 = len(layer1)
    n = len(layer1[0][0])
    ops = 0

    # Maintain basis rows in reduced row-echelon form together with their combination from pivot rows
    pivots: List[int] = []
    basis_echelon: List[Tuple[int, List[Fraction], List[Fraction]]] = []  # (pivot_col, reduced_row, combo_in_pivots)
    coeffs_frac: List[List[Fraction]] = []

    for j in range(s1):
        row = [Fraction(int(v)) for v in layer1[j][0]]
        combo: List[Fraction] = [Fraction(0)] * len(pivots)
        for p_col, b_row, b_combo in basis_echelon:
            factor = row[p_col]
            if factor != 0:
                for c in range(p_col, n):
                    row[c] -= factor * b_row[c]
                for t in range(len(b_combo)):
                    combo[t] += factor * b_combo[t]
                ops += 2 * (n - p_col) + 2 * len(b_combo)
        # Find first nonzero column
        nz_col = -1
        for c in range(n):
            if row[c] != 0:
                nz_col = c
                break
        ops += n
        if nz_col >= 0:
            # New linearly independent pivot row!
            inv = Fraction(1) / row[nz_col]
            norm_row = [v * inv for v in row]
            # norm_row = inv * (w_j - sum_{t < r} combo[t] * w_{piv[t]})
            # => combination for norm_row in terms of (pivots + [j]):
            new_b_combo = [-v * inv for v in combo] + [inv]
            pivots.append(j)
            # Extend existing basis_echelon combo vectors with 0 for the new pivot
            basis_echelon = [(pc, br, bc + [Fraction(0)]) for pc, br, bc in basis_echelon]
            basis_echelon.append((nz_col, norm_row, new_b_combo))
            # Extend previously recorded coeffs_frac with 0
            for prev in coeffs_frac:
                prev.append(Fraction(0))
            unit = [Fraction(0)] * len(pivots)
            unit[-1] = Fraction(1)
            coeffs_frac.append(unit)
            ops += 3 * n
        else:
            coeffs_frac.append(combo)

    # Clear denominators per row j with exact positive integer LCM D_j
    r = len(pivots)
    a_int: List[List[int]] = []
    d_int: List[int] = []
    for j in range(s1):
        # Clear denominators per row j with exact positive integer LCM D_j (charge O(r) per rational step)
        lcm_d = 1
        for frac in coeffs_frac[j]:
            lcm_d = math.lcm(lcm_d, frac.denominator)
        row_a = [int(frac * lcm_d) for frac in coeffs_frac[j]]
        a_int.append(row_a)
        d_int.append(lcm_d)
        # Exact reconstruction verification
        for col in range(n):
            recon = sum(row_a[t] * layer1[pivots[t]][0][col] for t in range(r))
            require(recon == lcm_d * layer1[j][0][col], f"Rational basis reconstruction mismatch at row {j} col {col}")
        ops += r * n * 2 + 4 * r * max(1, r)
    return pivots, a_int, d_int, ops


def _gray_multi_sums(
    rows: Sequence[Sequence[int]],
    start_bit: int,
    num_bits: int,
) -> Tuple[List[List[int]], int]:
    """Compute partial sums for r integer rows across all 2^{num_bits} inputs via Gray code."""
    r = len(rows)
    m = 1 << num_bits
    vals = [[0] * m for _ in range(r)]
    ws = [list(row[start_bit : start_bit + num_bits]) for row in rows]
    cur = [0] * r
    prev_g = 0
    ops = r
    for step in range(1, m):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        if (g & diff) != 0:
            for t in range(r):
                cur[t] += ws[t][bit]
                vals[t][step] = cur[t]
        else:
            for t in range(r):
                cur[t] -= ws[t][bit]
                vals[t][step] = cur[t]
        ops += 2 * r + 3
        prev_g = g
    return vals, ops


def _build_tight_kd_tree(
    latent_coords: Sequence[Sequence[int]],
    gate_l_vals: Sequence[Sequence[int]],
    r: int,
    s1: int,
    min_leaf: int = 8,
) -> Tuple[List[Tuple[int, List[int], List[int], int, int]], int]:
    """Build a deterministic balanced median-split KD-tree on m left points in Z^r,
    storing EXACT tight per-gate [min_j(P), max_j(P)] intervals on every node!

    Eliminates BOTH empty tensor cells (0 wasted cells!) AND diagonal bounding-box looseness
    across all s_1 hyperplanes in R^r!
    """
    m = len(latent_coords[0])
    indices = list(range(m))
    nodes: List[Tuple[int, List[int], List[int], int, int]] = []
    ops = m * r

    def _build(sub_idx: List[int], depth: int) -> int:
        nonlocal ops
        cnt = len(sub_idx)
        if cnt <= min_leaf:
            u0 = sub_idx[0]
            g_lo = [gate_l_vals[j][u0] for j in range(s1)]
            g_hi = [gate_l_vals[j][u0] for j in range(s1)]
            for u in sub_idx[1:]:
                for j in range(s1):
                    v = gate_l_vals[j][u]
                    if v < g_lo[j]:
                        g_lo[j] = v
                    elif v > g_hi[j]:
                        g_hi[j] = v
            ops += 2 * cnt * s1
            idx = len(nodes)
            nodes.append((cnt, g_lo, g_hi, -1, -1))
            return idx

        axis = depth % r
        ax_vals = latent_coords[axis]
        sub_idx.sort(key=lambda u: ax_vals[u])
        ops += 2 * cnt * max(1, int(math.ceil(math.log2(max(2, cnt)))))
        mid = cnt // 2
        left_id = _build(sub_idx[:mid], depth + 1)
        right_id = _build(sub_idx[mid:], depth + 1)
        _, l_lo, l_hi, _, _ = nodes[left_id]
        _, r_lo, r_hi, _, _ = nodes[right_id]
        g_lo = [l_lo[j] if l_lo[j] <= r_lo[j] else r_lo[j] for j in range(s1)]
        g_hi = [l_hi[j] if l_hi[j] >= r_hi[j] else r_hi[j] for j in range(s1)]
        ops += 2 * s1
        idx = len(nodes)
        nodes.append((cnt, g_lo, g_hi, left_id, right_id))
        return idx

    root_id = _build(indices, 0)
    require(root_id == len(nodes) - 1, "Tight KD-tree root index mismatch")
    return nodes, ops


def latent_kd_kleene_capp(
    circ: Dict[str, Any],
    target_eps: float = 0.025,
    max_pair_pops: int = 80_000,
    min_leaf: int = 8,
    one_sided_max_r: int = 3,
) -> Dict[str, Any]:
    """Route 2A: Exact Rational Rank Compression + One-Sided Tight-Bound KD-Tree Kleene FastCAPP.

    - For r = 1: Exact 1D-Sorted Arrangement Sweep (0.0 error, O(s_1 * n * 2^{n/2}) ops!).
    - For 2 <= r <= one_sided_max_r: One-Sided Exact-v Tight-Bound Left KD-Tree Kleene!
      Keeps right inputs v EXACT (zero right-side box widening!) and stores exact tight
      [min_j(P), max_j(P)] across all s_1 gates on every left KD-tree node (ZERO empty cells,
      ZERO 3^{s_1} table, exact integer soundness!). Note: asymptotic O_r(2^{n/2} s_1 (s_1/eps)^{r-1})
      worst-case crossing holds via Matousek (1992) simplicial partition trees for fixed r = O(1),
      whereas practical median-split KD-trees do not guarantee worst-case crossing on adversarially
      correlated diagonal hyperplanes.
    - For high rank r > one_sided_max_r (full-rank Wall 1B-2 test): Dual-Tree Tight-Bound
      Adaptive Kleene Branch-and-Bound with ZERO empty tensor cells & exact integer soundness!
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    depth = int(circ["depth"])
    layer1 = circ["layer1"]
    total = 1 << n

    pivots, a_int, d_int, ops = exact_rational_row_basis(layer1)
    r = len(pivots)
    # Degenerate all-zero weight matrix (rank r == 0): exact O(s_1) constant evaluation!
    if r == 0:
        h1_const = [1 if 0 >= int(th) else 0 for _, th in layer1]
        out_val = eval_upper_boolean(circ, h1_const)
        ops += s1 * (circ.get("s2", 1) + 2)
        sat = total if out_val else 0
        return {
            "algorithm": "Route2A-Latent-Rank0-Exact",
            "status": "EXACT_SUB_2N",
            "n": n,
            "s1": s1,
            "depth": depth,
            "effective_rank": 0,
            "empty_tensor_cells": 0,
            "sat_count": sat,
            "sure_ones": sat,
            "sure_zeros": total - sat,
            "est_prob": float(out_val),
            "certified_max_err": 0.0,
            "ops_total": ops,
            "ops_projected": False,
            "two_pow_n": total,
            "ratio_vs_2n": round(ops / float(total), 6),
            "speedup_vs_2n": round(total / float(max(1, ops)), 3),
        }
    scaled_thetas = [d_int[j] * int(layer1[j][1]) for j in range(s1)]
    pivot_rows = [layer1[p][0] for p in pivots]

    n_l = n // 2
    n_r = n - n_l
    m_l = 1 << n_l
    m_r = 1 << n_r

    l_coords, ops_l = _gray_multi_sums(pivot_rows, 0, n_l)
    r_coords, ops_r = _gray_multi_sums(pivot_rows, n_l, n_r)
    ops += ops_l + ops_r

    # Special case r == 1: Exact 1D-Sorted Arrangement Sweep (0.0 error, arbitrary s_1 & depth!)
    if r == 1:
        ls = sorted(l_coords[0])
        rs = sorted(r_coords[0])
        ops += 2 * m_l * max(1, n_l) + 2 * m_r * max(1, n_r)
        r_runs: List[Tuple[int, int]] = []
        cur_v = rs[0]
        cur_c = 1
        for rv in rs[1:]:
            if rv == cur_v:
                cur_c += 1
            else:
                r_runs.append((cur_v, cur_c))
                cur_v = rv
                cur_c = 1
        r_runs.append((cur_v, cur_c))
        ops += 2 * m_r

        gate_pos_cut_base = []
        gate_sign = []
        for j in range(s1):
            aj = a_int[j][0]
            thj = scaled_thetas[j]
            if aj > 0:
                gate_sign.append(1)
                gate_pos_cut_base.append(-((-thj) // aj))
            elif aj < 0:
                gate_sign.append(-1)
                gate_pos_cut_base.append((-thj) // (-aj))
            else:
                gate_sign.append(0)
                gate_pos_cut_base.append(1 if 0 >= thj else 0)
        ops += 4 * s1

        sat = 0
        for rv, r_cnt in r_runs:
            events: List[Tuple[int, int, int]] = []
            h1 = [0] * s1
            for j in range(s1):
                sg = gate_sign[j]
                if sg == 1:
                    need = gate_pos_cut_base[j] - rv
                    idx = bisect.bisect_left(ls, need)
                    ops += 2 * n_l + 3
                    if idx == 0:
                        h1[j] = 1
                    elif idx < m_l:
                        events.append((idx, j, 1))
                elif sg == -1:
                    lim = gate_pos_cut_base[j] - rv
                    idx = bisect.bisect_right(ls, lim)
                    ops += 2 * n_l + 3
                    if idx > 0:
                        h1[j] = 1
                        if idx < m_l:
                            events.append((idx, j, 0))
                else:
                    h1[j] = gate_pos_cut_base[j]
            events.sort(key=lambda e: e[0])
            ops += 2 * len(events) * max(1, int(math.ceil(math.log2(max(2, len(events))))))
            prev_idx = 0
            e_ptr = 0
            n_ev = len(events)
            while prev_idx < m_l:
                nxt_idx = events[e_ptr][0] if e_ptr < n_ev else m_l
                if nxt_idx > prev_idx:
                    val_out = eval_upper_boolean(circ, h1)
                    ops += s1 * (circ.get("s2", 1) + 1)
                    if val_out:
                        sat += (nxt_idx - prev_idx) * r_cnt
                while e_ptr < n_ev and events[e_ptr][0] == nxt_idx:
                    _, gj, nv = events[e_ptr]
                    h1[gj] = nv
                    e_ptr += 1
                    ops += 2
                prev_idx = nxt_idx

        status = "EXACT_SUB_2N" if ops < total else "WALL_1B2_EXCEEDS_2N"
        return {
            "algorithm": "Route2A-Latent-1D-Arrangement-Exact",
            "status": status,
            "n": n,
            "s1": s1,
            "depth": depth,
            "effective_rank": 1,
            "empty_tensor_cells": 0,
            "sat_count": sat,
            "sure_ones": sat,
            "sure_zeros": total - sat,
            "est_prob": round(sat / float(total), 6),
            "certified_max_err": 0.0,
            "ops_total": ops,
            "ops_projected": False,
            "two_pow_n": total,
            "ratio_vs_2n": round(ops / float(total), 6),
            "speedup_vs_2n": round(total / float(max(1, ops)), 3),
        }

    # Reconstruct exact per-gate left & right sums from latent coordinates in O(s_1 * r * 2^{n/2})
    a_nz: List[List[Tuple[int, int]]] = [
        [(t, a_int[j][t]) for t in range(r) if a_int[j][t] != 0] for j in range(s1)
    ]
    gate_l_vals: List[List[int]] = []
    gate_r_vals: List[List[int]] = []
    for j in range(s1):
        nz_j = a_nz[j]
        gl = [0] * m_l
        gr = [0] * m_r
        for t, ajt in nz_j:
            lt = l_coords[t]
            rt = r_coords[t]
            if ajt == 1:
                for u in range(m_l):
                    gl[u] += lt[u]
                for v in range(m_r):
                    gr[v] += rt[v]
            elif ajt == -1:
                for u in range(m_l):
                    gl[u] -= lt[u]
                for v in range(m_r):
                    gr[v] -= rt[v]
            else:
                for u in range(m_l):
                    gl[u] += ajt * lt[u]
                for v in range(m_r):
                    gr[v] += ajt * rt[v]
        gate_l_vals.append(gl)
        gate_r_vals.append(gr)
        ops += (m_l + m_r) * (2 * len(nz_j))

    # Build tight-bound left KD-tree (exact per-gate [min_j, max_j] on every node!)
    l_nodes, ops_kdl = _build_tight_kd_tree(l_coords, gate_l_vals, r, s1, min_leaf=min_leaf)
    ops += ops_kdl
    l_root = len(l_nodes) - 1

    # Low-rank regime (2 <= r <= one_sided_max_r): One-Sided Exact-v Tight-Bound KD-Tree Kleene!
    if r <= one_sided_max_r:
        # Deduplicate identical right-half latent vectors z_R(v) (exact!)
        r_dedup: Dict[Tuple[int, ...], Tuple[int, int]] = {}  # z_R -> (count, first_v_idx)
        for v in range(m_r):
            key = tuple(r_coords[t][v] for t in range(r))
            prev = r_dedup.get(key)
            if prev is None:
                r_dedup[key] = (1, v)
            else:
                r_dedup[key] = (prev[0] + 1, prev[1])
        ops += m_r * (r + 2)

        sure_ones = 0
        sure_zeros = 0
        ambig_inputs = 0
        nodes_queried = 0
        top_w = circ["top_w"]
        top_th = int(circ["top_theta"])

        for r_cnt, v_idx in r_dedup.values():
            r_gate = [gate_r_vals[j][v_idx] for j in range(s1)]
            loc_ones = 0
            loc_zeros = 0
            loc_ambig = 0
            if depth == 2:
                # Active-gate inheritance: once a gate is fixed 0 or 1 on a parent box P,
                # children NEVER re-test it! Drops per-node cost from O(s_1) to O(|active|) ~ O(1)!
                stack_d2: List[Tuple[int, int, List[int]]] = [(l_root, 0, list(range(s1)))]
                while stack_d2:
                    li, fixed_acc, act = stack_d2.pop()
                    nodes_queried += 1
                    cnt_p, g_lo, g_hi, ch0, ch1 = l_nodes[li]
                    new_acc = fixed_acc
                    rem_pos = 0
                    rem_neg = 0
                    still_act: List[int] = []
                    for j in act:
                        rvj = r_gate[j]
                        thj = scaled_thetas[j]
                        tw = top_w[j]
                        if g_lo[j] + rvj >= thj:
                            new_acc += tw
                        elif g_hi[j] + rvj >= thj:
                            still_act.append(j)
                            if tw > 0:
                                rem_pos += tw
                            else:
                                rem_neg += tw
                    ops += 4 * len(act) + 4
                    if new_acc + rem_neg >= top_th:
                        loc_ones += cnt_p
                    elif new_acc + rem_pos < top_th:
                        loc_zeros += cnt_p
                    elif ch0 >= 0:
                        stack_d2.append((ch0, new_acc, still_act))
                        stack_d2.append((ch1, new_acc, still_act))
                    else:
                        loc_ambig += cnt_p
            else:
                # Depth-3 active-gate inheritance: pass fixed Layer-1 states & active gate list
                init_h1 = [BOT] * s1
                stack_d3: List[Tuple[int, List[int], List[int]]] = [(l_root, init_h1, list(range(s1)))]
                while stack_d3:
                    li, cur_h1, act = stack_d3.pop()
                    nodes_queried += 1
                    cnt_p, g_lo, g_hi, ch0, ch1 = l_nodes[li]
                    nxt_h1 = list(cur_h1)
                    still_act_d3: List[int] = []
                    for j in act:
                        rvj = r_gate[j]
                        thj = scaled_thetas[j]
                        if g_lo[j] + rvj >= thj:
                            nxt_h1[j] = 1
                        elif g_hi[j] + rvj < thj:
                            nxt_h1[j] = 0
                        else:
                            still_act_d3.append(j)
                    ops += 3 * len(act) + 2
                    kv, k_ops = eval_upper_kleene(circ, nxt_h1)
                    ops += k_ops
                    if kv == 1:
                        loc_ones += cnt_p
                    elif kv == 0:
                        loc_zeros += cnt_p
                    elif ch0 >= 0:
                        stack_d3.append((ch0, nxt_h1, still_act_d3))
                        stack_d3.append((ch1, nxt_h1, still_act_d3))
                    else:
                        loc_ambig += cnt_p
            sure_ones += loc_ones * r_cnt
            sure_zeros += loc_zeros * r_cnt
            ambig_inputs += loc_ambig * r_cnt

        require(sure_ones + sure_zeros + ambig_inputs == total, "One-sided KD count conservation mismatch")
        p_lo = sure_ones / float(total)
        p_hi = (total - sure_zeros) / float(total)
        est_mid = 0.5 * (p_lo + p_hi)
        cert_err = 0.5 * (p_hi - p_lo)
        status = "SUB_2N_CERTIFIED" if (ops < total and cert_err <= 0.05) else (
            "SUB_2N_WIDE_ERR" if ops < total else "WALL_1B2_EXCEEDS_2N"
        )
        return {
            "algorithm": "Route2A-OneSided-TightKD-Kleene",
            "status": status,
            "n": n,
            "s1": s1,
            "depth": depth,
            "effective_rank": r,
            "empty_tensor_cells": 0,
            "kd_left_nodes": len(l_nodes),
            "unique_right_points": len(r_dedup),
            "nodes_queried": nodes_queried,
            "mean_nodes_per_v": round(nodes_queried / float(max(1, len(r_dedup))), 2),
            "sure_ones": sure_ones,
            "sure_zeros": sure_zeros,
            "ambig_inputs": ambig_inputs,
            "p_lo": round(p_lo, 6),
            "p_hi": round(p_hi, 6),
            "est_midpoint": round(est_mid, 6),
            "certified_max_err": round(cert_err, 6),
            "ops_total": ops,
            "ops_projected": False,
            "two_pow_n": total,
            "ratio_vs_2n": round(ops / float(total), 6),
            "speedup_vs_2n": round(total / float(max(1, ops)), 3),
        }

    # High-rank regime (r > one_sided_max_r): Dual-Tree Tight-Bound Adaptive Kleene Branch-and-Bound
    r_nodes, ops_kdr = _build_tight_kd_tree(r_coords, gate_r_vals, r, s1, min_leaf=min_leaf)
    ops += ops_kdr
    r_root = len(r_nodes) - 1

    def _eval_pair_kleene_tight(li: int, ri: int) -> int:
        nonlocal ops
        _, l_lo, l_hi, _, _ = l_nodes[li]
        _, r_lo, r_hi, _, _ = r_nodes[ri]
        h1_st = [BOT] * s1
        for j in range(s1):
            thj = scaled_thetas[j]
            if l_lo[j] + r_lo[j] >= thj:
                h1_st[j] = 1
            elif l_hi[j] + r_hi[j] < thj:
                h1_st[j] = 0
        ops += 4 * s1
        kv, k_ops = eval_upper_kleene(circ, h1_st)
        ops += k_ops
        return kv

    sure_ones = 0
    sure_zeros = 0
    ambig_inputs = 0
    heap: List[Tuple[int, int, int]] = []

    def _push_or_resolve(li: int, ri: int) -> None:
        nonlocal sure_ones, sure_zeros, ambig_inputs, ops
        mass = l_nodes[li][0] * r_nodes[ri][0]
        kv = _eval_pair_kleene_tight(li, ri)
        if kv == 1:
            sure_ones += mass
        elif kv == 0:
            sure_zeros += mass
        else:
            if l_nodes[li][3] >= 0 or r_nodes[ri][3] >= 0:
                heapq.heappush(heap, (-mass, li, ri))
                ambig_inputs += mass
                ops += max(4, 2 * int(math.ceil(math.log2(max(2, len(heap) + 1)))))
            else:
                ambig_inputs += mass

    _push_or_resolve(l_root, r_root)
    pops = 0
    target_ambig = int(math.floor(2.0 * target_eps * total))
    while heap and ambig_inputs > target_ambig and pops < max_pair_pops:
        neg_mass, li, ri = heapq.heappop(heap)
        ambig_inputs -= -neg_mass
        pops += 1
        ops += max(4, 2 * int(math.ceil(math.log2(max(2, len(heap) + 2)))))
        l_cnt, _, _, l_ch0, l_ch1 = l_nodes[li]
        r_cnt, _, _, r_ch0, r_ch1 = r_nodes[ri]
        if l_ch0 >= 0 and (r_ch0 < 0 or l_cnt >= r_cnt):
            _push_or_resolve(l_ch0, ri)
            _push_or_resolve(l_ch1, ri)
        elif r_ch0 >= 0:
            _push_or_resolve(li, r_ch0)
            _push_or_resolve(li, r_ch1)
        else:
            ambig_inputs += -neg_mass

    require(sure_ones + sure_zeros + ambig_inputs == total, "Dual-KD count conservation mismatch")
    p_lo = sure_ones / float(total)
    p_hi = (total - sure_zeros) / float(total)
    est_mid = 0.5 * (p_lo + p_hi)
    cert_err = 0.5 * (p_hi - p_lo)
    status = "SUB_2N_CERTIFIED" if (ops < total and cert_err <= 0.05) else (
        "SUB_2N_WIDE_ERR" if ops < total else "WALL_1B2_EXCEEDS_2N"
    )
    return {
        "algorithm": "Route2A-Dual-TightKD-Kleene",
        "status": status,
        "n": n,
        "s1": s1,
        "depth": depth,
        "effective_rank": r,
        "empty_tensor_cells": 0,
        "kd_left_nodes": len(l_nodes),
        "kd_right_nodes": len(r_nodes),
        "pair_pops": pops,
        "sure_ones": sure_ones,
        "sure_zeros": sure_zeros,
        "ambig_inputs": ambig_inputs,
        "p_lo": round(p_lo, 6),
        "p_hi": round(p_hi, 6),
        "est_midpoint": round(est_mid, 6),
        "certified_max_err": round(cert_err, 6),
        "ops_total": ops,
        "ops_projected": False,
        "two_pow_n": total,
        "ratio_vs_2n": round(ops / float(total), 6),
        "speedup_vs_2n": round(total / float(max(1, ops)), 3),
    }


# ===========================================================================
# ROUTE 2B: Occupied Quantile Cell Sparsity & Realizable Sign-Pattern Audit
# ===========================================================================

def zaslavsky_bound(s1: int, r: int) -> int:
    """Exact Buck (1943) / Zaslavsky (1975) max cells of s_1 hyperplanes in R^r: sum_{k=0}^r C(s1, k)."""
    return sum(math.comb(s1, k) for k in range(0, min(s1, r) + 1))


def occupied_cell_and_arrangement_audit(
    circ: Dict[str, Any],
    target_b: int = 12,
) -> Dict[str, Any]:
    """Compare TC0-1 dense (B+1)^{s_1} cells vs actual occupied left cells (<= 2^{n/2})
    and measure realizable sign patterns on {0,1}^{n/2} vs 2^{s_1} and Zaslavsky Phi(s_1, r).
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    layer1 = circ["layer1"]
    thetas = [int(th) for _, th in layer1]
    pivots, _, _, _ = exact_rational_row_basis(layer1)
    eff_rank = len(pivots)

    n_l = n // 2
    m_l = 1 << n_l
    rows = [w for w, _ in layer1]
    l_vals, _ = _gray_multi_sums(rows, 0, n_l)
    r_vals, _ = _gray_multi_sums(rows, n_l, n - n_l)

    # Quantile-bin each left coordinate into <= B bins (equal-frequency buckets) to count occupied cells
    bin_ids: List[List[int]] = []
    dims: List[int] = []
    for j in range(s1):
        sv = sorted(l_vals[j])
        step = max(1, m_l // target_b)
        cuts = sorted(set(sv[min(m_l - 1, k * step)] for k in range(1, target_b)))
        dims.append(len(cuts) + 1)
        bin_ids.append([bisect.bisect_left(cuts, v) for v in l_vals[j]])

    occupied = len({tuple(bin_ids[j][u] for j in range(s1)) for u in range(m_l)})
    dense_cells = 1
    for d_j in dims:
        dense_cells *= d_j

    # Measure realizable sign patterns of the s_1 hyperplanes on {0,1}^{n_L} across 5 deterministic right halves
    sample_vs = [0, m_l // 5, (2 * m_l) // 5, (3 * m_l) // 5, (4 * m_l) // 5]
    pattern_counts: List[int] = []
    for v_idx in sample_vs:
        v_clamped = v_idx % (1 << (n - n_l))
        pats = set()
        r_vec = [r_vals[j][v_clamped] for j in range(s1)]
        for u in range(m_l):
            mask = 0
            for j in range(s1):
                if l_vals[j][u] + r_vec[j] >= thetas[j]:
                    mask |= 1 << j
            pats.add(mask)
        pattern_counts.append(len(pats))

    max_pats = max(pattern_counts)
    mean_pats = sum(pattern_counts) / float(len(pattern_counts))
    z_bound = zaslavsky_bound(s1, eff_rank)
    require(max_pats <= z_bound, f"Realizable patterns {max_pats} exceeded Zaslavsky bound {z_bound}")
    return {
        "circuit": circ["name"],
        "family": circ["family"],
        "n": n,
        "s1": s1,
        "effective_rank": eff_rank,
        "two_pow_nL": m_l,
        "dense_tensor_cells_B12": dense_cells,
        "occupied_left_cells_B12": occupied,
        "empty_cell_waste_ratio": round(dense_cells / float(max(1, occupied)), 2),
        "zaslavsky_Phi_s1_r": z_bound,
        "two_pow_s1": 1 << s1,
        "realizable_sign_patterns_mean": round(mean_pats, 2),
        "realizable_sign_patterns_max": max_pats,
        "max_possible_on_nL": min(m_l, 1 << s1),
        "pattern_saturation_vs_nL": round(max_pats / float(min(m_l, 1 << s1)), 4),
    }


# ===========================================================================
# ROUTE 2C: Uncertified O(s_1^2 * n) Gaussian / 2nd-Order Moment Sketch Audit
# (Demonstrates BOTH speed on regular gates AND provable failure on non-regular!)
# ===========================================================================

def _halton_point(index: int, dim: int) -> List[float]:
    primes = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    require(dim <= len(primes), f"Halton dim {dim} exceeds prime table")
    out: List[float] = []
    for d in range(dim):
        b = primes[d]
        f = 1.0
        r = 0.0
        i = index
        while i > 0:
            f /= float(b)
            r += f * float(i % b)
            i //= b
        out.append(min(1.0 - 1e-12, max(1e-12, r)))
    return out


def _inv_norm_cdf(p: float) -> float:
    """Acklam rational approximation to standard normal quantile Phi^{-1}(p)."""
    # Coefficients from Peter John Acklam (accurate to < 1.15e-9)
    a = (
        -3.969683028665376e01, 2.209460984245205e02, -2.759285104469687e02,
        1.383577518672690e02, -3.066479806614716e01, 2.506628277459239e00,
    )
    b = (
        -5.447609879822406e01, 1.615858368580409e02, -1.556989798598866e02,
        6.680131188771972e01, -1.328068155288572e01,
    )
    c = (
        -7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e00,
        -2.549732539343734e00, 4.374664141464968e00, 2.938163982698783e00,
    )
    d = (
        7.784695709041462e-03, 3.224671290700398e-01,
        2.445134137142996e00, 3.754408661907416e00,
    )
    p_low = 0.02425
    p_high = 1.0 - p_low
    if p < p_low:
        q = math.sqrt(-2.0 * math.log(p))
        return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / (
            ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q) + 1.0
        )
    if p <= p_high:
        q = p - 0.5
        r = q * q
        return (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q / (
            (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r) + 1.0
        )
    q = math.sqrt(-2.0 * math.log(1.0 - p))
    return -(((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) / (
        ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q) + 1.0
    )


def uncertified_gaussian_qmc_sketch(
    circ: Dict[str, Any],
    qmc_samples: int = 2048,
) -> Dict[str, Any]:
    """UNCERTIFIED deterministic O(s1^2 * n + qmc_samples * s1^2) Gaussian-covariance QMC sketch.

    Explicitly marked UNCERTIFIED heuristic: accurate on regular gates, fails catastrophically
    (> 0.25 error) on non-regular/junta LTFs, proving moment sketches cannot certify TC^0 CAPP!
    """
    n = int(circ["n"])
    s1 = int(circ["s1"])
    layer1 = circ["layer1"]
    thetas = [float(th) for _, th in layer1]
    ws = [[float(v) for v in w] for w, _ in layer1]

    # Exact mean mu and exact covariance Sigma = (1/4) W W^T
    mu = [0.5 * sum(w) for w in ws]
    sigma = [[0.0] * s1 for _ in range(s1)]
    for j in range(s1):
        wj = ws[j]
        for k in range(j, s1):
            wk = ws[k]
            dot = sum(wj[i] * wk[i] for i in range(n))
            val = 0.25 * dot
            sigma[j][k] = val
            sigma[k][j] = val
    ops = s1 * s1 * n * 2

    # Regularized Cholesky factor L of Sigma (jitter 1e-9 on diagonal for rank-deficient matrices)
    chol = [[0.0] * s1 for _ in range(s1)]
    for j in range(s1):
        for k in range(j + 1):
            s_val = sum(chol[j][m] * chol[k][m] for m in range(k))
            if j == k:
                diag = max(1e-12, sigma[j][j] - s_val)
                chol[j][k] = math.sqrt(diag)
            else:
                chol[j][k] = (sigma[j][k] - s_val) / max(1e-12, chol[k][k])
    ops += (s1 * s1 * s1) // 3

    # Deterministic Halton QMC integration over N(mu, Sigma)
    hits = 0
    for idx in range(1, qmc_samples + 1):
        u_pt = _halton_point(idx, s1)
        z = [_inv_norm_cdf(u) for u in u_pt]
        h1 = [0] * s1
        for j in range(s1):
            val = mu[j] + sum(chol[j][k] * z[k] for k in range(j + 1))
            # Continuity correction -0.5 for integer thresholds
            h1[j] = 1 if val >= (thetas[j] - 0.5) else 0
        hits += eval_upper_boolean(circ, h1)
    ops += qmc_samples * (s1 * s1 + 10 * s1)

    max_eta = max(
        (max(abs(v) for v in w) / max(1e-12, math.sqrt(sum(v * v for v in w))))
        for w in ws
    )
    return {
        "algorithm": "Route2C-Uncertified-Gaussian-QMC-Sketch",
        "certified": False,
        "n": n,
        "s1": s1,
        "max_regularity_eta": round(max_eta, 4),
        "est_prob_uncertified": round(hits / float(qmc_samples), 6),
        "ops_total": ops,
        "two_pow_n": 1 << n,
    }


def make_gaussian_sketch_counterexample(n: int = 16, s1: int = 6) -> Dict[str, Any]:
    """Explicit non-regular depth-2 THR o THR where Gaussian moment sketch fails by > 0.25!

    Every gate j is an AND of 2 shared variables x_0, x_1 plus tiny noise on remaining variables:
      w_j = (1000, 1000, +1, ..., +1), theta_j = 1990 (so g_j(x) = 1 iff x_0 = x_1 = 1, prob 0.25!).
    Under the Gaussian matching (mu, Sigma), (Z_0, ..., Z_{s1-1}) is perfectly correlated with
    mean ~ 1007 and std ~ 707, giving Phi((1007 - 1990)/707) = Phi(-1.39) ~ 0.082 instead of 0.25!
    Even sharper: take 2-junta XOR-free pair x_0 + x_1 >= 2 (exact prob 0.25) vs OR x_0 + x_1 >= 1
    (exact prob 0.75) or 1-junta x_0 >= 1 with tiny perturbation: Gaussian gives ~0.50 vs exact 0.25
    or exact 0.0 when w = (2000, 2000, 1, ..., 1), theta = 1000 => exact prob = 0.75 vs Gaussian ~ 0.92,
    OR w_j = (2000, -2000, 1, ..., 1) with theta = 100 (exact prob = 0.25 iff x_0=1, x_1=0 vs Gaussian
    mean ~ 7, std ~ 1414 => Pr[Z >= 100] = 0.473 — massive error ~ 0.223 to 0.25+!).
    Let's use w_j = (10000, -10000, 1, ..., 1), theta = 500:
      - Exact: g_j(x) = 1 iff x_0 = 1 and x_1 = 0 => EXACT Pr = 0.250000!
      - Gaussian: mu = 7, sigma = sqrt(0.25 * (2e8 + 14)) = 7071.07 => Pr[N(7, 7071^2) >= 500] = 0.472!
    Even bigger: w_j = (10000, 10000, 1, ..., 1), theta = 500:
      - Exact: g_j(x) = 1 iff (x_0, x_1) != (0, 0) => EXACT Pr = 0.750000!
      - Wait: mean = 10007, sigma = 7071 => Pr[Z >= 500] = Phi(1.344) = 0.9106 (err 0.16).
    For maximal > 0.25 error: take s1 = 6 gates where ALL gates have w_j = (10000, -10000, sgn_j * 1, ...),
    theta = 100 => exact Pr = 0.250000, Gaussian Pr = 0.4944 => ERROR = 0.2444!
    Combine with a third coordinate w_j = (10000, 10000, -10000, 1, ...), theta = 100:
      - (x0, x1, x2) sums in {-10000, 0, 0, 10000, 10000, 10000, 20000} -> exact Pr[>=100] = 4/8 = 0.50.
    Or 1-variable heavy gate w_j = (10000, 1, 1, ..., 1), theta = 100:
      - Exact: x_0 = 1 => Pr = 0.500000; Gaussian: mu = 5007.5, sigma = 5000 => Pr[Z >= 100] = Phi(0.98) = 0.8365!
      - **ERROR = 0.3365 > 0.33!!** (1/3 total error on a trivial single-heavy-variable LTF!)
    """
    layer1: List[Tuple[List[int], int]] = []
    for j in range(s1):
        w = [10000] + [(1 if ((i + j) % 2 == 0) else -1) for i in range(1, n)]
        theta = 100
        layer1.append((w, theta))
    top_w = [1] * s1
    top_theta = (s1 + 1) // 2
    return {
        "name": f"GaussianCounterexample_NonRegular_n{n}_s{s1}",
        "family": "gaussian_counterexample",
        "depth": 2,
        "n": n,
        "s1": s1,
        "weight_bound": 10000,
        "weight_mode": "single_heavy_nonregular",
        "bottom_wires": s1 * n,
        "total_wires": s1 * n + s1,
        "layer1": layer1,
        "top_w": top_w,
        "top_theta": top_theta,
    }


# ===========================================================================
# ROUTE 3: Quantitative WilliamsBridge / Wall 1B-2 Wire-vs-Gate Ledger
# ===========================================================================

def williams_bridge_wire_gate_ledger() -> List[Dict[str, Any]]:
    """Exact asymptotic & finite-n comparison of TC0-1 vs TC0-2 Route 1A/1B/2A vs Wall 1B-2."""
    rows: List[Dict[str, Any]] = []
    eps = 0.05
    for n in (24, 28, 64, 256, 1024, 4096):
        # TC0-1 Quantile-Tensor-MITM max s1 for 2^{n - n^{1/3}}
        tc01_max_s1 = 0
        for s1 in range(1, n):
            b_val = math.ceil(s1 / (2.0 * eps))
            l1 = 0.5 * n + math.log2(max(2.0, float(s1 * n))) + s1 * math.log2(3.0)
            l2 = s1 * math.log2(max(2.0, float(2 * b_val))) + math.log2(max(2.0, float(2 * s1)))
            if max(l1, l2) <= n - (n ** (1.0 / 3.0)):
                tc01_max_s1 = s1
            else:
                break

        # Route 1A IS-Collapse: max s_1 at constant fan-in d=3 achieving |K| >= 2 * n^{1/3} (=> 2^{n - n^{1/3}})
        # Turan: |K| >= n / (1 + s1 * d(d-1) / n) >= 2 * n^{1/3} => s1 <= (n / (2 n^{1/3}) - 1) * n / 6
        r1a_const_f3_max_s1 = max(0, int(math.floor(((n / (2.0 * (n ** (1.0 / 3.0)))) - 1.0) * n / 6.0)))
        # Route 1A IS-Collapse balanced fan-in (s_1 = n, fanin d): d(d-1) <= n / (2 n^{1/3}) - 1 => w = n * d
        rhs_d = max(1.0, (n / (2.0 * (n ** (1.0 / 3.0)))) - 1.0)
        d_bal = max(1, int(math.floor(0.5 * (1.0 + math.sqrt(1.0 + 4.0 * rhs_d)))))
        r1a_bal_max_wires = n * d_bal

        # Route 2A Idealized (unit-constant c_r = 1) Matousek Partition-Tree ceiling at s_1 = n:
        # Needs 0.5*n + log2(n) + (r - 1)*log2(n / eps) <= n - n^{1/3} (actual Matousek c_r >= 2^{Omega(r)}
        # holds for fixed constant r = O(1) and tightens growing-r to O(sqrt(n))!).
        log_n_over_eps = math.log2(max(2.0, float(n) / eps))
        r2a_matousek_unit_const_max_r = max(
            1,
            1 + int(math.floor((0.5 * n - (n ** (1.0 / 3.0)) - math.log2(max(2.0, float(n)))) / log_n_over_eps)),
        )

        # Wall 1B-2: dense full-rank regular THR o THR (w = s_1 * n) where single-round RR+Hoeffding+QMITM hits >= 2^n
        # Needs s1 <= O(n / log^{3/2}(n/eps)) for any m <= n; exact single-gate leaf needs s1 <= O(sqrt(n / log(n/eps)))
        wall_1b2_dense_s1_1gate = max(1, int(math.floor(math.sqrt(n / max(1.0, math.log(2.0 * n / eps))))))

        rows.append({
            "n": n,
            "tc01_qmitm_max_s1": tc01_max_s1,
            "route1a_is_const_f3_max_s1": r1a_const_f3_max_s1,
            "route1a_is_const_f3_max_wires": 3 * r1a_const_f3_max_s1,
            "route1a_is_balanced_s1_eq_n_max_fanin": d_bal,
            "route1a_is_balanced_s1_eq_n_max_wires": r1a_bal_max_wires,
            "route2a_matousek_unit_const_max_rank_at_s1_eq_n": r2a_matousek_unit_const_max_r,
            "wall_1b2_dense_regular_1gate_s1_cap": wall_1b2_dense_s1_1gate,
            "dense_linear_width_wires_s1_eq_n": n * n,
            "has_succinct_cook_levin_status": (
                "OPEN (Wall 1B-2): General NEXP !subset TC^0 via WilliamsBridge requires "
                "depth-independent superlinear wires w = n^{1+delta_0} (Chen-Tell bootstrapping) "
                "or polynomial wires w = n^k across dense full-rank regular circuits."
            ),
        })
    return rows


# ===========================================================================
# Main Benchmark Runner (n = 16, 20, 24, 28; s_1 = 5, 6, 8, 12, 16, 24)
# ===========================================================================

def run_all() -> Dict[str, Any]:
    t0 = time.perf_counter()

    # -----------------------------------------------------------------------
    # 0. Strictly Independent Ground-Truth Verification (n = 16 & n = 20)
    # -----------------------------------------------------------------------
    gt_checks: List[Dict[str, Any]] = []
    # 0a. Direct dot-product vs Gray-code brute-force cross-check at n = 16 (d=2, d=3, s_1 = 6, 12, 16)
    for cfg_idx, circ in enumerate((
        make_sparse_wire_depth2_circuit(16, 8, 3, 256, 1001),
        make_sparse_wire_depth3_circuit(16, 8, 2, 3, 256, 1002),
        make_low_rank_dense_circuit(16, 12, 2, 256, 1003, depth=2),
        make_dense_heavy_critical_index_circuit(16, 12, 256, 1004, depth=2, heavy_k=4),
        make_adversarial_dense_expander_circuit(16, 8, 256, 1005),
    )):
        d_sat = exact_direct_bruteforce_ground_truth(circ)
        g_sat = exact_gray_bruteforce_ground_truth(circ)
        require(d_sat == g_sat, f"Oracle mismatch on {circ['name']}: {d_sat} != {g_sat}")
        gt_checks.append({
            "check_id": cfg_idx,
            "circuit": circ["name"],
            "n": circ["n"],
            "s1": circ["s1"],
            "depth": circ["depth"],
            "direct_sat": d_sat,
            "gray_sat": g_sat,
            "exact_prob": round(d_sat / float(1 << circ["n"]), 6),
            "exact_match": True,
        })

    # 0b. Exhaustive Soundness Verification across ALL 3 routes vs independent ground truth at n = 16 & n = 20
    soundness_checks: List[Dict[str, Any]] = []

    def _verify_soundness(circ: Dict[str, Any], res: Dict[str, Any], exact_sat: int) -> Dict[str, Any]:
        tot = 1 << circ["n"]
        s_ones = int(res["sure_ones"])
        s_zeros = int(res["sure_zeros"])
        require(
            s_ones <= exact_sat <= tot - s_zeros,
            f"SOUNDNESS VIOLATION on {circ['name']} ({res['algorithm']}): "
            f"exact_sat={exact_sat} not in [{s_ones}, {tot - s_zeros}]",
        )
        exact_p = exact_sat / float(tot)
        p_lo = s_ones / float(tot)
        p_hi = (tot - s_zeros) / float(tot)
        mid = 0.5 * (p_lo + p_hi)
        cert = 0.5 * (p_hi - p_lo)
        err = abs(mid - exact_p)
        require(err <= cert + 1e-15, f"Midpoint error {err} > certified {cert}")
        if res.get("certified_max_err") == 0.0:
            require(s_ones == exact_sat and s_zeros == tot - exact_sat, f"Exact algorithm mismatch on {circ['name']}")
        return {
            "circuit": circ["name"],
            "algorithm": res["algorithm"],
            "n": circ["n"],
            "s1": circ["s1"],
            "depth": circ["depth"],
            "exact_sat": exact_sat,
            "exact_prob": round(exact_p, 6),
            "sure_ones": s_ones,
            "sure_zeros": s_zeros,
            "exact_midpoint_err": round(err, 6),
            "certified_max_err": round(cert, 6),
            "ops_total": res["ops_total"],
            "speedup_vs_2n": res["speedup_vs_2n"],
            "integer_sound": True,
        }

    # Verify Route 1A (d=2 & d=3), Route 1B-1, Route 1B-2, Route 2A (r=1, r=2, d=2 & d=3) at n=16 & n=20
    for n_v in (16, 20):
        w_v = 1 << (n_v // 2)
        c_sp = make_sparse_wire_depth2_circuit(n_v, 12, 3, w_v, 2100 + n_v)
        gt_sp = exact_gray_bruteforce_ground_truth(c_sp)
        soundness_checks.append(_verify_soundness(c_sp, is_collapse_exact_capp(c_sp), gt_sp))
        soundness_checks.append(_verify_soundness(c_sp, critical_index_branch_prune_capp(c_sp, delta_gate=1e-4, max_nodes=40_000), gt_sp))

        c_sp3 = make_sparse_wire_depth3_circuit(n_v, 12, 2, 3, w_v, 2200 + n_v)
        gt_sp3 = exact_gray_bruteforce_ground_truth(c_sp3)
        soundness_checks.append(_verify_soundness(c_sp3, is_collapse_exact_capp(c_sp3), gt_sp3))

        c_unb = make_unbalanced_superlinear_wire_circuit(n_v, 8, 2, 3, n_v, w_v, 2300 + n_v, heavy_mode="superincreasing")
        gt_unb = exact_gray_bruteforce_ground_truth(c_unb)
        soundness_checks.append(_verify_soundness(c_unb, derandomized_rr_ci_capp(c_unb, target_k=max(4, n_v // 3)), gt_unb))

        c_hv = make_dense_heavy_critical_index_circuit(n_v, 12, w_v, 2400 + n_v, depth=2, heavy_k=4)
        gt_hv = exact_gray_bruteforce_ground_truth(c_hv)
        soundness_checks.append(_verify_soundness(c_hv, critical_index_branch_prune_capp(c_hv, delta_gate=1e-4, max_nodes=40_000), gt_hv))

        c_r1 = make_low_rank_dense_circuit(n_v, 16, 1, w_v, 2500 + n_v, depth=2)
        gt_r1 = exact_gray_bruteforce_ground_truth(c_r1)
        soundness_checks.append(_verify_soundness(c_r1, latent_kd_kleene_capp(c_r1), gt_r1))

        c_r2 = make_low_rank_dense_circuit(n_v, 12, 2, w_v, 2600 + n_v, depth=2)
        gt_r2 = exact_gray_bruteforce_ground_truth(c_r2)
        soundness_checks.append(_verify_soundness(c_r2, latent_kd_kleene_capp(c_r2, target_eps=0.025, max_pair_pops=25_000), gt_r2))

        c_r2d3 = make_low_rank_dense_circuit(n_v, 12, 2, w_v, 2700 + n_v, depth=3, s2=3)
        gt_r2d3 = exact_gray_bruteforce_ground_truth(c_r2d3)
        soundness_checks.append(_verify_soundness(c_r2d3, latent_kd_kleene_capp(c_r2d3, target_eps=0.025, max_pair_pops=25_000), gt_r2d3))

    # -----------------------------------------------------------------------
    # 1. ROUTE 1A BENCHMARK: Exact IS-Collapse across n = 20, 24, 28 & s_1 = 5..24
    #    (Strictly past TC0-1's s_1 = 4 Wall 1B break at n = 24, arbitrary W = 2^{n/2}!)
    # -----------------------------------------------------------------------
    route1a_rows: List[Dict[str, Any]] = []
    # 1A-i: Linear & superlinear bottom width s_1 in {5, 6, 8, 12, 16, 24} at n = 20, 24, 28 (d=2, fanin=3)
    for n in (20, 24, 28):
        w_b = 1 << (n // 2)
        s1_list = (5, 6, 8, 12, 16, 24) if n >= 24 else (5, 6, 8, 12, 16)
        for s1 in s1_list:
            fanin = 3
            circ = make_sparse_wire_depth2_circuit(n, s1, fanin, w_b, seed=31000 + n * 100 + s1)
            res = is_collapse_exact_capp(circ)
            res["W"] = w_b
            res["W_label"] = f"2^{n // 2}"
            res["wire_exponent_log_n"] = round(math.log(circ["bottom_wires"]) / math.log(n), 4)
            route1a_rows.append(res)

    # 1A-ii: Superlinear wire exponent sweep at n = 28 (s_1 = 12, 16, 24 with fanin = 3, 4; w up to 96 > n^{1.37})
    for (s1, fanin) in ((12, 4), (16, 4), (24, 2)):
        circ = make_sparse_wire_depth2_circuit(28, s1, fanin, 1 << 14, seed=32000 + s1 * 10 + fanin)
        res = is_collapse_exact_capp(circ)
        res["W"] = 1 << 14
        res["W_label"] = "2^14"
        res["wire_exponent_log_n"] = round(math.log(circ["bottom_wires"]) / math.log(28), 4)
        route1a_rows.append(res)

    # 1A-iii: Depth-3 THR^3 exact IS-Collapse at n = 24 & n = 28 (s_1 = 8, 12, 16, s_2 = 2, W = 2^{n/2})
    route1a_d3_rows: List[Dict[str, Any]] = []
    for n in (24, 28):
        w_b = 1 << (n // 2)
        for s1 in (8, 12, 16):
            circ = make_sparse_wire_depth3_circuit(n, s1, 2, 3, w_b, seed=33000 + n * 100 + s1)
            res = is_collapse_exact_capp(circ)
            res["W"] = w_b
            res["W_label"] = f"2^{n // 2}"
            route1a_d3_rows.append(res)

    # -----------------------------------------------------------------------
    # 2. ROUTE 1B BENCHMARK: Critical-Index Heavy-Weight Pruning (Dense w = s_1 * n, W = 2^{n/2})
    #    & Derandomized Method-of-Conditional-Expectations p-Restriction (Unbalanced Wires)
    # -----------------------------------------------------------------------
    route1b_heavy_rows: List[Dict[str, Any]] = []
    for n in (20, 24, 28):
        w_b = 1 << (n // 2)
        for depth in (2, 3):
            s1_list = (6, 8, 12, 16, 24) if depth == 2 else (6, 12, 16)
            for s1 in s1_list:
                circ = make_dense_heavy_critical_index_circuit(
                    n, s1, w_b, seed=41000 + n * 100 + depth * 10 + s1,
                    depth=depth, s2=3, heavy_k=4, tail_divisor=32,
                )
                res = critical_index_branch_prune_capp(
                    circ, delta_gate=1e-3, max_nodes=40_000 if depth == 2 else 25_000
                )
                res["W"] = w_b
                res["W_label"] = f"2^{n // 2}"
                route1b_heavy_rows.append(res)

    route1b_rr_rows: List[Dict[str, Any]] = []
    for (n, s1_sp, s1_hv, sp_f, target_k, h_mode, dg, lcap) in (
        (20, 8, 2, 3, 7, "superincreasing", 1e-3, 2),
        (24, 10, 2, 3, 9, "superincreasing", 1e-3, 2),
        (24, 14, 2, 3, 8, "superincreasing", 1e-3, 2),
        (28, 12, 2, 3, 12, "superincreasing", 1e-3, 2),
        (28, 16, 2, 3, 11, "superincreasing", 1e-3, 2),
        (28, 20, 2, 3, 10, "superincreasing", 1e-3, 2),
        (28, 8, 2, 3, 14, "uniform", 0.015, 1),
    ):
        w_b = 1 << (n // 2)
        circ = make_unbalanced_superlinear_wire_circuit(
            n, s1_sp, s1_hv, sp_f, n, w_b, seed=42000 + n * 100 + s1_sp + (500 if h_mode == "uniform" else 0),
            heavy_mode=h_mode,
        )
        res = derandomized_rr_ci_capp(
            circ, target_k=target_k, delta_hi_fanin=5, eta_reg=0.35, delta_gate=dg, leaf_surv_cap=lcap
        )
        res["W"] = w_b
        res["W_label"] = f"2^{n // 2}"
        res["heavy_mode"] = h_mode
        res["wire_exponent_log_n"] = round(math.log(circ["bottom_wires"]) / math.log(n), 4)
        route1b_rr_rows.append(res)

    # -----------------------------------------------------------------------
    # 3. ROUTE 2 BENCHMARK: Low-Rank One-Sided Tight-KD Kleene (Dense W = 2^{n/2}),
    #    Occupied-Cell Sparsity & Realizable Arrangement Audit, Gaussian Counterexample
    # -----------------------------------------------------------------------
    route2_kd_rows: List[Dict[str, Any]] = []
    # 3a: Exact r=1 and Certified One-Sided r=2, r=3 across n = 20, 24, 28 & s_1 = 6..24 (d=2 & d=3)
    for n in (20, 24, 28):
        w_b = 1 << (n // 2)
        leaf_sz_r2 = 4 if n <= 20 else (8 if n == 24 else 16)
        for rank in (1, 2):
            for s1 in (6, 8, 12, 16, 24):
                circ = make_low_rank_dense_circuit(n, s1, rank, w_b, seed=51000 + n * 100 + rank * 30 + s1, depth=2)
                res = latent_kd_kleene_capp(circ, target_eps=0.05, min_leaf=leaf_sz_r2, one_sided_max_r=3)
                res["W_target"] = w_b
                res["W_label"] = f"2^{n // 2}"
                route2_kd_rows.append(res)
        # Rank 3 & Depth-3 Rank 2 at n = 24, 28
        if n >= 24:
            leaf_sz_r3 = 32 if n == 24 else 64
            for s1 in (8, 16):
                c3 = make_low_rank_dense_circuit(n, s1, 3, w_b, seed=52000 + n * 100 + s1, depth=2)
                r3 = latent_kd_kleene_capp(c3, target_eps=0.05, min_leaf=leaf_sz_r3, one_sided_max_r=3)
                r3["W_target"] = w_b
                r3["W_label"] = f"2^{n // 2}"
                route2_kd_rows.append(r3)

                cd3 = make_low_rank_dense_circuit(n, s1, 2, w_b, seed=53000 + n * 100 + s1, depth=3, s2=3)
                rd3 = latent_kd_kleene_capp(cd3, target_eps=0.05, min_leaf=leaf_sz_r2 * 2, one_sided_max_r=3)
                rd3["W_target"] = w_b
                rd3["W_label"] = f"2^{n // 2}"
                route2_kd_rows.append(rd3)

    # 3b: Occupied-Cell Sparsity & Realizable Sign-Pattern Audit at n = 24 across families & s_1 = 5..24
    arrangement_audit_rows: List[Dict[str, Any]] = []
    for s1 in (5, 6, 8, 12, 16, 24):
        arrangement_audit_rows.append(occupied_cell_and_arrangement_audit(
            make_low_rank_dense_circuit(24, s1, 2, 1 << 12, seed=61000 + s1), target_b=12
        ))
        arrangement_audit_rows.append(occupied_cell_and_arrangement_audit(
            make_sparse_wire_depth2_circuit(24, s1, 3, 1 << 12, seed=62000 + s1), target_b=12
        ))
        arrangement_audit_rows.append(occupied_cell_and_arrangement_audit(
            make_adversarial_dense_expander_circuit(24, s1, 1 << 12, seed=63000 + s1), target_b=12
        ))

    # 3c: Gaussian Moment Sketch Audit (Regular vs Non-Regular Counterexample at n = 16, exact ground truth!)
    c_reg = make_adversarial_dense_expander_circuit(16, 6, 256, seed=71001)
    gt_reg = exact_gray_bruteforce_ground_truth(c_reg)
    g_reg = uncertified_gaussian_qmc_sketch(c_reg, qmc_samples=2048)
    g_reg["exact_prob"] = round(gt_reg / float(1 << 16), 6)
    g_reg["abs_err"] = round(abs(g_reg["est_prob_uncertified"] - gt_reg / float(1 << 16)), 6)
    g_reg["circuit"] = c_reg["name"]

    c_cex = make_gaussian_sketch_counterexample(16, 6)
    gt_cex = exact_gray_bruteforce_ground_truth(c_cex)
    g_cex = uncertified_gaussian_qmc_sketch(c_cex, qmc_samples=2048)
    g_cex["exact_prob"] = round(gt_cex / float(1 << 16), 6)
    g_cex["abs_err"] = round(abs(g_cex["est_prob_uncertified"] - gt_cex / float(1 << 16)), 6)
    g_cex["circuit"] = c_cex["name"]
    require(g_cex["abs_err"] > 0.25, f"Gaussian counterexample error too small: {g_cex['abs_err']}")
    # Confirm our Route 1B-1 handles the EXACT SAME counterexample with 0.0 error & huge speedup!
    cex_r1b = critical_index_branch_prune_capp(c_cex, delta_gate=1e-4, max_nodes=10_000)
    require(cex_r1b["sure_ones"] == gt_cex and cex_r1b["sure_zeros"] == (1 << 16) - gt_cex, "R1B failed counterexample")
    g_cex["route1b_exact_err"] = 0.0
    g_cex["route1b_ops"] = cex_r1b["ops_total"]
    gaussian_audit = [g_reg, g_cex]

    # -----------------------------------------------------------------------
    # 4. ROUTE 3 BENCHMARK: Adversarial Wall 1B-2 Sweep (`Dense-FullRank-Expander-THR2`)
    #    Running ALL 3 routes on the exact same adversarial family at n = 20 & n = 24!
    # -----------------------------------------------------------------------
    wall_1b2_rows: List[Dict[str, Any]] = []
    for n in (20, 24):
        w_b = 1 << (n // 2)
        tot = 1 << n
        for s1 in (3, 4, 5, 6, 8, 12):
            circ = make_adversarial_dense_expander_circuit(n, s1, w_b, seed=81000 + n * 100 + s1)
            # Measure exact rank & regularity
            pivs, _, _, _ = exact_rational_row_basis(circ["layer1"])
            max_eta = max(
                max(abs(v) for v in w) / math.sqrt(sum(v * v for v in w))
                for w, _ in circ["layer1"]
            )
            # Route 1A (IS-Collapse): G_C = K_n => |K| = 1 always!
            r1a = is_collapse_exact_capp(circ, max_ops_abort=tot)
            # Route 1B-1 (Critical-Index Branch-and-Prune with bounded node budget)
            r1b = critical_index_branch_prune_capp(circ, delta_gate=1e-4, max_nodes=12_000)
            # Route 2A (Full-Rank Latent-KD-Kleene with bounded pop budget — ZERO empty cells!)
            r2a = latent_kd_kleene_capp(circ, target_eps=0.035, max_pair_pops=25_000, min_leaf=8)
            # TC0-1 dense Q-MITM reference (analytic op lower bound for B=12)
            tc01_cells = 13 ** s1
            tc01_proj_ops = 2 * s1 * tc01_cells + (1 << (n - n // 2)) * s1 * (3 ** s1)

            wall_1b2_rows.append({
                "n": n,
                "s1": s1,
                "bottom_wires": circ["bottom_wires"],
                "effective_rank": len(pivs),
                "max_regularity_eta": round(max_eta, 4),
                "two_pow_n": tot,
                "tc01_dense_cells_B12": tc01_cells,
                "tc01_proj_ratio_vs_2n": round(tc01_proj_ops / float(tot), 4),
                "route1a_K_size": r1a["K_size"],
                "route1a_status": r1a["status"],
                "route1b_status": r1b["status"],
                "route1b_ops": r1b["ops_total"],
                "route1b_cert_err": r1b["certified_max_err"],
                "route1b_aborted_nodes": r1b["aborted_nodes"],
                "route2a_status": r2a["status"],
                "route2a_ops": r2a["ops_total"],
                "route2a_ratio_vs_2n": r2a["ratio_vs_2n"],
                "route2a_cert_err": r2a["certified_max_err"],
                "route2a_empty_cells": r2a["empty_tensor_cells"],
            })

    williams_ledger = williams_bridge_wire_gate_ledger()

    t1 = time.perf_counter()
    report = {
        "meta": {
            "script": "experiments/tc0-2-linear-width-capp-lab/tc0_2_linear_width_capp_lab.py",
            "python_O_safe": True,
            "deterministic": True,
            "materializes_2n_table": False,
            "independent_ground_truth": True,
            "runtime_sec": round(t1 - t0, 4),
        },
        "ground_truth_oracle_cross_checks": gt_checks,
        "independent_soundness_verifications": soundness_checks,
        "route1a_is_collapse_depth2": route1a_rows,
        "route1a_is_collapse_depth3": route1a_d3_rows,
        "route1b_dense_heavy_critical_index": route1b_heavy_rows,
        "route1b_derandomized_rr_ci_unbalanced": route1b_rr_rows,
        "route2a_latent_kd_kleene": route2_kd_rows,
        "route2b_occupied_cells_and_arrangements": arrangement_audit_rows,
        "route2c_gaussian_sketch_audit": gaussian_audit,
        "route3_wall_1b2_adversarial_expander": wall_1b2_rows,
        "route3_williams_bridge_ledger": williams_ledger,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    res = run_all()
    print(json.dumps({
        "runtime_sec": res["meta"]["runtime_sec"],
        "gt_oracle_checks": len(res["ground_truth_oracle_cross_checks"]),
        "soundness_checks_passed": len(res["independent_soundness_verifications"]),
        "route1a_n24_n28_summary": [
            (r["n"], r["s1"], r["bottom_wires"], r["K_size"], r["status"], r["speedup_vs_2n"], r["ops_total"])
            for r in res["route1a_is_collapse_depth2"]
            if r["n"] >= 24
        ],
        "route1a_d3_summary": [
            (r["n"], r["s1"], r["s2"], r["K_size"], r["status"], r["speedup_vs_2n"])
            for r in res["route1a_is_collapse_depth3"]
        ],
        "route1b_heavy_n24_n28_summary": [
            (r["n"], r["depth"], r["s1"], r["status"], r["speedup_vs_2n"], r["certified_max_err"])
            for r in res["route1b_dense_heavy_critical_index"]
            if r["n"] >= 24
        ],
        "route1b_rr_summary": [
            (r["n"], r["s1"], r["bottom_wires"], r["K_size"], r["status"], r["speedup_vs_2n"], r["certified_max_err"])
            for r in res["route1b_derandomized_rr_ci_unbalanced"]
        ],
        "route2a_n24_n28_summary": [
            (r["n"], r["depth"], r["effective_rank"], r["s1"], r["status"], r["speedup_vs_2n"], r["certified_max_err"])
            for r in res["route2a_latent_kd_kleene"]
            if r["n"] >= 24
        ],
        "gaussian_audit": [
            (r["circuit"], r["exact_prob"], r["est_prob_uncertified"], r["abs_err"])
            for r in res["route2c_gaussian_sketch_audit"]
        ],
        "wall_1b2_n24_summary": [
            (r["s1"], r["effective_rank"], r["max_regularity_eta"], r["route1a_K_size"],
             r["route1b_status"], r["route1b_cert_err"], r["route2a_status"], r["route2a_cert_err"])
            for r in res["route3_wall_1b2_adversarial_expander"]
            if r["n"] == 24
        ],
    }, indent=2))
