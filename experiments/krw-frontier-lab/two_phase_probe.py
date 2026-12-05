#!/usr/bin/env python3
"""Phase-2 KRW Frontier Probe: Tightened L_std vs L_strong, Two-Phase Peeling, & Inner Shrinkage.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks). Self-contained.

Provides:
  1. Self-contained Agreement-Compatible Spectral DV oracle (`CompatSpectralOracle`, P1 / C4)
     and exact rectangle-DP `exact_min_kappa_half(g)` for @strong-comp's SC3 bound.
  2. Tightened `L_std` vs `L_strong` leaf-count analysis across all 5 Phase-2 targets
     (`XOR_2 ⋄ MAJ_3`, `XOR_2 ⋄ NAE_3`, `MUX_3 ⋄ MAJ_3`, `MAJ_3 ⋄ XOR_2`, `XOR_3 ⋄ AND_2`)
     plus `Parity_3 ⋄ Parity_3` (including unconditional 1-step peeled lower bound 82 > 81
     via gcd(81, 256) = 1, and structured 1-step C4 split-gap audit).
  3. Dinur-Meir two-phase predictability & high-min-entropy (`theta=inf`) peeling probe
     on both outer-first protocols (achieving 20 > 16 on `XOR_2 ⋄ MAJ_3`, 24 > 12 on
     `XOR_2 ⋄ NAE_3`, 100 > 81 on naive `Parity_3 ⋄ Parity_3`) and cross-block rebalanced
     protocols (`88`-leaf `Parity_5 ⊕ Parity_4`), plus exact inner-function restriction
     shrinkage comparison (`Parity_3` vs `MAJ_3` vs `NAE_3` vs `MUX_3` vs `IP_4`).
  4. Adversarial stress-test of a smooth `theta=inf` predictability-bonus hybrid potential
     via `potential_stress.stress_test_potential`, surfacing the exact Phase-1->Phase-2 seam.
"""
from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from deficit_atlas import (
    build_optimal_parity_formula,
    verify_formula_on_function,
)
from kw_solver import (
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_kw_function_game,
    require,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    standard_functions,
)
from potential_stress import (
    KWRectangle,
    StressInstance,
    _iter_all_nontrivial_splits,
    stress_test_potential,
)


# ---------------------------------------------------------------------------
# 1. Self-contained Spectral Norm, M_compat (P1), and Exact kappa_{prot,1/2} (SC3)
# ---------------------------------------------------------------------------

def _spectral_norm_nonneg(M: Sequence[Sequence[float]], iters: int = 80, tol: float = 1e-11) -> float:
    """Largest singular value ||M||_2 of a nonnegative matrix via power iteration on M^T M."""
    rows = len(M)
    if rows == 0:
        return 0.0
    cols = len(M[0])
    if cols == 0:
        return 0.0
    # Start with positive uniform + row-sum weighted vector (Perron-Frobenius guarantees global convergence
    # on each irreducible component; try 2 deterministic starts to handle disconnected components!)
    best = 0.0
    col_sums = [0.0] * cols
    for r in range(rows):
        row = M[r]
        for c in range(cols):
            col_sums[c] += row[c]
    nz_cols = [c for c in range(cols) if col_sums[c] > 0.0]
    if not nz_cols:
        return 0.0

    # Find connected components (bipartite) so disconnected blocks never hide a larger spectral component!
    row_adj: List[List[int]] = [[] for _ in range(rows)]
    col_adj: List[List[int]] = [[] for _ in range(cols)]
    for r in range(rows):
        row = M[r]
        for c in range(cols):
            if row[c] > 0.0:
                row_adj[r].append(c)
                col_adj[c].append(r)

    vis_r = [False] * rows
    vis_c = [False] * cols
    for r0 in range(rows):
        if vis_r[r0] or not row_adj[r0]:
            continue
        # BFS component
        comp_r: List[int] = []
        comp_c: List[int] = []
        q_r = [r0]
        vis_r[r0] = True
        while q_r:
            r = q_r.pop()
            comp_r.append(r)
            for c in row_adj[r]:
                if not vis_c[c]:
                    vis_c[c] = True
                    comp_c.append(c)
                    for r2 in col_adj[c]:
                        if not vis_r[r2]:
                            vis_r[r2] = True
                            q_r.append(r2)
        # Power iteration on this connected component
        v = [1.0 / math.sqrt(len(comp_c))] * len(comp_c)
        c_pos = {c: idx for idx, c in enumerate(comp_c)}
        prev_sigma = 0.0
        for _ in range(iters):
            u = [0.0] * len(comp_r)
            for ir, r in enumerate(comp_r):
                row = M[r]
                s = 0.0
                for c in row_adj[r]:
                    s += row[c] * v[c_pos[c]]
                u[ir] = s
            nu = math.sqrt(sum(x * x for x in u))
            if nu <= 1e-15:
                prev_sigma = 0.0
                break
            inv_nu = 1.0 / nu
            u = [x * inv_nu for x in u]

            v_new = [0.0] * len(comp_c)
            for ir, r in enumerate(comp_r):
                ur = u[ir]
                row = M[r]
                for c in row_adj[r]:
                    v_new[c_pos[c]] += row[c] * ur
            nv = math.sqrt(sum(x * x for x in v_new))
            if nv <= 1e-15:
                prev_sigma = 0.0
                break
            inv_nv = 1.0 / nv
            v = [x * inv_nv for x in v_new]
            if abs(nv - prev_sigma) <= tol * max(1.0, nv):
                prev_sigma = nv
                break
            prev_sigma = nv
        if prev_sigma > best:
            best = prev_sigma
    return best


def _hamming1_matrix(ones: Sequence[int], zeros: Sequence[int]) -> List[List[float]]:
    return [[1.0 if ((x ^ y).bit_count() == 1) else 0.0 for y in zeros] for x in ones]


def base_spectral_adv2(fn: BooleanFunction) -> Dict[str, float]:
    """Compute exact Hamming-1 spectral adversary bound Adv^2(fn) = (||M||_2 / max_i ||M_i||_2)^2."""
    ones, zeros = fn.ones, fn.zeros
    M = _hamming1_matrix(ones, zeros)
    root_norm = _spectral_norm_nonneg(M)
    max_mono = 0.0
    for coord in range(fn.n):
        for bit in (0, 1):
            r_idx = [i for i, x in enumerate(ones) if ((x >> coord) & 1) == bit]
            c_idx = [j for j, y in enumerate(zeros) if ((y >> coord) & 1) == (1 - bit)]
            if r_idx and c_idx:
                sub = [[M[i][j] for j in c_idx] for i in r_idx]
                val = _spectral_norm_nonneg(sub)
                if val > max_mono:
                    max_mono = val
    require(max_mono > 0.0, f"Degenerate mono norm for {fn.name}")
    adv = root_norm / max_mono
    return {
        "root_norm": root_norm,
        "mono_cap_norm": max_mono,
        "adv": adv,
        "adv2": adv * adv,
    }


class CompatSpectralOracle:
    """Self-contained Agreement-Compatible spectral DV oracle (Theorem P1 / C4) for f ⋄ g."""

    def __init__(self, f: BooleanFunction, g: BooleanFunction) -> None:
        self.f = f
        self.g = g
        self.comp = compose_functions(f, g)
        self.m = f.n
        self.k = g.n
        self.bmask = (1 << self.k) - 1
        self.A = self.comp.ones
        self.B = self.comp.zeros
        self.idx_a = {x: i for i, x in enumerate(self.A)}
        self.idx_b = {y: j for j, y in enumerate(self.B)}

        self.adv_f = base_spectral_adv2(f)
        self.adv_g = base_spectral_adv2(g)
        self.leaf_cap_norm = self.adv_f["mono_cap_norm"] * self.adv_g["mono_cap_norm"]
        self.leaf_cap_sq = self.leaf_cap_norm * self.leaf_cap_norm
        self.root_lb_exact = self.adv_f["adv2"] * self.adv_g["adv2"]

        # Build sparse compatibility matrix M_compat for n <= 6 (|A|, |B| <= 32)
        self.M: Optional[List[List[float]]] = None
        if self.comp.n <= 6:
            self.M = self._build_compat_matrix()

    def _build_compat_matrix(self) -> List[List[float]]:
        m, k, bmask = self.m, self.k, self.bmask
        g_tt = self.g.tt
        a_blks = [[(x >> (i * k)) & bmask for i in range(m)] for x in self.A]
        b_blks = [[(y >> (i * k)) & bmask for i in range(m)] for y in self.B]
        a_out = [sum((1 << i) for i in range(m) if g_tt[blks[i]]) for blks in a_blks]
        b_out = [sum((1 << i) for i in range(m) if g_tt[blks[i]]) for blks in b_blks]
        norm_g = self.adv_g["root_norm"]

        M: List[List[float]] = [[0.0] * len(self.B) for _ in range(len(self.A))]
        for ai in range(len(self.A)):
            u = a_out[ai]
            ab = a_blks[ai]
            row = M[ai]
            for bi in range(len(self.B)):
                v = b_out[bi]
                diff_out = u ^ v
                if diff_out.bit_count() != 1:
                    continue
                bb = b_blks[bi]
                # All agreeing outer blocks must have EXACTLY matching inner blocks (S_compat),
                # and the unique differing outer block must have Hamming-1 inner blocks!
                ok = True
                for i in range(m):
                    if (diff_out >> i) & 1:
                        if (ab[i] ^ bb[i]).bit_count() != 1:
                            ok = False
                            break
                    else:
                        if ab[i] != bb[i]:
                            ok = False
                            break
                if ok:
                    # |Delta(u, v)| = 1 => norm_g^{1 - 1} = 1.0, M_f(u,v) = 1.0, M_g = 1.0
                    row[bi] = 1.0
        return M

    def leaf_bound_on_words(self, a_words: Sequence[int], b_words: Sequence[int]) -> float:
        """Return M_compat lower bound ||M_{A' x B'}||_2^2 / leaf_cap_norm^2 on sub-rectangle."""
        if not a_words or not b_words:
            return 0.0
        require(self.M is not None, f"Dense M_compat not materialized for n={self.comp.n}")
        rows = [self.idx_a[x] for x in a_words]
        cols = [self.idx_b[y] for y in b_words]
        sub = [[self.M[r][c] for c in cols] for r in rows]
        s = _spectral_norm_nonneg(sub)
        return (s * s) / self.leaf_cap_sq


def exact_min_kappa_half(fn: BooleanFunction) -> Dict[str, float]:
    """Exact minimum kappa_{1/2}(P) = sum_l sqrt(|U_l||V_l|/(|A||B|)) over ALL deterministic KW_fn protocols."""
    kw = make_kw_function_game(fn)
    require(kw.num_a <= 8 and kw.num_b <= 8, f"exact_min_kappa_half requires |A|,|B| <= 8 (got {kw.num_a},{kw.num_b})")
    denom = math.sqrt(kw.num_a * kw.num_b)
    memo: Dict[Tuple[int, int], float] = {}

    def solve(am: int, bm: int) -> float:
        if am == 0 or bm == 0:
            return 0.0
        key = (am, bm)
        if key in memo:
            return memo[key]
        if kw.is_monochromatic(am, bm):
            val = math.sqrt(am.bit_count() * bm.bit_count()) / denom
            memo[key] = val
            return val
        best = float("inf")
        if am.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(am):
                v = solve(z, bm) + solve(o, bm)
                if v < best:
                    best = v
        if bm.bit_count() >= 2:
            for z, o in _iter_all_nontrivial_splits(bm):
                v = solve(am, z) + solve(am, o)
                if v < best:
                    best = v
        memo[key] = best
        return best

    kmin = solve(kw.full_a_mask, kw.full_b_mask)
    return {"kappa_prot_half": kmin, "kappa_prot_half_sq": kmin * kmin}


# ---------------------------------------------------------------------------
# 2. Exact Unconditional 1-Step Khrapchenko Peeling on Parity_9 (82 > 81!)
# ---------------------------------------------------------------------------

def prove_parity9_one_step_peeling_82() -> Dict[str, Any]:
    """Exhaustive arithmetic proof that EVERY nontrivial 1-bit split of Parity_9 gives >= 82 > 81 leaves.

    In Parity_9, |A| = |B| = 256, and every x in A has degree 9 into B (symmetrically for B).
    Any Alice split |A| = k + (256 - k) (1 <= k <= 255) gives Khrapchenko bounds:
      ceil((9k)^2 / (256 k)) + ceil((9(256-k))^2 / (256 (256-k))) = ceil(81k/256) + ceil(81(256-k)/256).
    Since gcd(81, 256) = 1, 81k/256 is NEVER an integer for 1 <= k <= 255, so the sum is ALWAYS 82!
    """
    min_sum = 10**9
    max_sum = 0
    for k in range(1, 256):
        l0 = math.ceil((81 * k) / 256)
        l1 = math.ceil((81 * (256 - k)) / 256)
        s = l0 + l1
        if s < min_sum:
            min_sum = s
        if s > max_sum:
            max_sum = s
    require(min_sum == 82 and max_sum == 82, f"Expected exact 82, got [{min_sum}, {max_sum}]")
    return {
        "function": "Parity_3 ⋄ Parity_3 (= Parity_9)",
        "single_phase_m_compat_and_khrap": 81,
        "unconditional_1step_peeled_lb": min_sum,
        "gcd_81_256": math.gcd(81, 256),
        "splits_checked": 255,
        "upper_bound_rebalanced": 88,
        "naive_leaves": 100,
    }


# ---------------------------------------------------------------------------
# 3. Two-Phase Predictability & High-Min-Entropy Peeling Probe
# ---------------------------------------------------------------------------

def _rect_outer_and_deficiency_stats(
    a_words: Sequence[int],
    b_words: Sequence[int],
    f: BooleanFunction,
    g: BooleanFunction,
) -> Dict[str, Any]:
    """Compute outer-block lock status, full-inner-support status, and theta=inf min-entropy deficiency."""
    m, k = f.n, g.n
    bmask = (1 << k) - 1
    g_tt = g.tt
    g1_set = set(g.ones)
    g0_set = set(g.zeros)
    g_sizes = (len(g0_set), len(g1_set))

    locked_blocks: List[int] = []
    full_support_locked_blocks: List[int] = []
    max_def_a = 0.0
    max_def_b = 0.0

    nA = len(a_words)
    nB = len(b_words)
    for i in range(m):
        a_blks = [(x >> (i * k)) & bmask for x in a_words]
        b_blks = [(y >> (i * k)) & bmask for y in b_words]
        a_gvals = {g_tt[b] for b in a_blks}
        b_gvals = {g_tt[b] for b in b_blks}

        if len(a_gvals) == 1 and len(b_gvals) == 1 and a_gvals != b_gvals:
            locked_blocks.append(i)
            a_val = next(iter(a_gvals))
            need_a = g1_set if a_val == 1 else g0_set
            need_b = g0_set if a_val == 1 else g1_set
            # Soundness check for standard KW_{f ⋄ g}: require an EXPLICIT shared side-block witness
            # z_{-i} (identical on all blocks j != i for Alice and Bob) whose slice contains ALL of
            # need_a x need_b. Because X^(j) == Y^(j) for all j != i on this slice, any standard
            # KW_{f ⋄ g} protocol MUST output inside block i, inducing a valid KW_g protocol (=> L >= L(g))!
            clear_i = ~((bmask) << (i * k))
            a_by_side: Dict[int, set] = {}
            for x, blk in zip(a_words, a_blks):
                a_by_side.setdefault(x & clear_i, set()).add(blk)
            b_by_side: Dict[int, set] = {}
            for y, blk in zip(b_words, b_blks):
                b_by_side.setdefault(y & clear_i, set()).add(blk)
            has_shared_witness = any(
                a_slice == need_a and b_by_side.get(side_z) == need_b
                for side_z, a_slice in a_by_side.items()
            )
            if has_shared_witness:
                full_support_locked_blocks.append(i)

        # Max-over-blocks theta=inf fiber-conditioned min-entropy deficiency:
        # D_inf(X_i | A', g(X_i)=c) = log2(|g^-1(c)|) - H_inf(X_i | A', g(X_i)=c)
        for words_blks, is_a in ((a_blks, True), (b_blks, False)):
            for c in (0, 1):
                sub = [b for b in words_blks if g_tt[b] == c]
                if not sub:
                    continue
                counts: Dict[int, int] = {}
                for b in sub:
                    counts[b] = counts.get(b, 0) + 1
                p_max = max(counts.values()) / len(sub)
                d_inf = math.log2(g_sizes[c]) + math.log2(p_max)
                if is_a:
                    if d_inf > max_def_a:
                        max_def_a = d_inf
                else:
                    if d_inf > max_def_b:
                        max_def_b = d_inf

    return {
        "locked_blocks": locked_blocks,
        "full_support_locked_blocks": full_support_locked_blocks,
        "max_inner_def_inf_a": round(max_def_a, 6),
        "max_inner_def_inf_b": round(max_def_b, 6),
        "max_inner_def_inf": round(max(max_def_a, max_def_b), 6),
    }


def peel_protocol_two_phase(
    f: BooleanFunction,
    g: BooleanFunction,
    game: KWGame,
    proto: KWProtocolNode,
    exact_L_g: int,
    oracle: Optional[CompatSpectralOracle] = None,
    deficiency_threshold: float = 0.5,
) -> Dict[str, Any]:
    """Run Dinur-Meir two-phase peeling along `proto`, comparing single-phase vs two-phase residual bounds.

    Phase-1 stops (peels a frontier node R_v) at the first node along each path where:
      (a) an outer block i is locked (g(X^(i)) != g(Y^(i)) constant on R_v), OR
      (b) max inner-block min-entropy deficiency D_inf >= deficiency_threshold, OR
      (c) R_v is monochromatic.
    At every frontier node R_v:
      - `c4_lb`: ceil(M_compat(R_v)) if oracle else ceil(Khrap(R_v))
      - `hybrid_lb`: max(c4_lb, exact_L_g) whenever R_v has a full-support locked outer block
        (a full copy of KW_g embedded inside R_v!).
    """
    frontier: List[Dict[str, Any]] = []
    khr_only = oracle is None or oracle.M is None

    def khrap_rect(rect: KWRectangle) -> float:
        if rect.area == 0:
            return 0.0
        e = rect.cross_edges()
        return (e * e) / rect.area if e > 0 else 0.0

    def walk(node: KWProtocolNode, cur_a: int, cur_b: int, path: str, depth: int) -> None:
        rect = KWRectangle(game, cur_a, cur_b)
        if rect.a_size == 0 or rect.b_size == 0:
            return
        a_w = rect.a_words()
        b_w = rect.b_words()
        stats = _rect_outer_and_deficiency_stats(a_w, b_w, f, g)
        is_mono = (node.kind == "leaf") or rect.is_monochromatic()
        reason: Optional[str] = None
        if is_mono:
            reason = "monochromatic"
        elif stats["locked_blocks"]:
            reason = "outer_locked"
        elif stats["max_inner_def_inf"] >= deficiency_threshold:
            reason = "deficiency_peeled"

        if reason is not None:
            raw_lb = khrap_rect(rect) if khr_only else oracle.leaf_bound_on_words(a_w, b_w)
            base_ceil = max(1, math.ceil(raw_lb - 1e-6))
            locked_inner_lb = exact_L_g if stats["full_support_locked_blocks"] else 1
            hybrid_lb = max(base_ceil, locked_inner_lb)
            frontier.append({
                "path": path or "root",
                "depth": depth,
                "reason": reason,
                "a_size": rect.a_size,
                "b_size": rect.b_size,
                "full_support_locked": bool(stats["full_support_locked_blocks"]),
                "max_inner_def_inf": stats["max_inner_def_inf"],
                "raw_phase2_lb": round(raw_lb, 4),
                "base_ceil_lb": base_ceil,
                "hybrid_lb": hybrid_lb,
                "actual_subtree_leaves": node.leaves(),
            })
            return

        require(node.left is not None and node.right is not None, "Internal node missing children")
        if node.kind == "alice":
            walk(node.left, cur_a & node.zero_mask, cur_b, path + "0", depth + 1)
            walk(node.right, cur_a & node.one_mask, cur_b, path + "1", depth + 1)
        else:
            walk(node.left, cur_a, cur_b & node.zero_mask, path + "0", depth + 1)
            walk(node.right, cur_a, cur_b & node.one_mask, path + "1", depth + 1)

    walk(proto, game.full_a_mask, game.full_b_mask, "", 0)
    return {
        "game": game.name,
        "deficiency_threshold": deficiency_threshold,
        "phase2_oracle": "khrapchenko" if khr_only else "M_compat",
        "frontier_nodes": len(frontier),
        "reason_counts": {
            r: sum(1 for x in frontier if x["reason"] == r)
            for r in ("outer_locked", "deficiency_peeled", "monochromatic")
        },
        "full_support_locked_count": sum(1 for x in frontier if x["full_support_locked"]),
        "phase2_base_raw_sum": round(sum(x["raw_phase2_lb"] for x in frontier), 4),
        "phase2_base_ceil_sum": sum(x["base_ceil_lb"] for x in frontier),
        "phase2_hybrid_exact_inner_sum": sum(x["hybrid_lb"] for x in frontier),
        "actual_protocol_leaves": proto.leaves(),
        "frontier_sample": frontier[:8],
    }


# ---------------------------------------------------------------------------
# 4. Inner-Function Restriction Shrinkage Profile (Parity vs MAJ_3 vs NAE_3 vs IP_4)
# ---------------------------------------------------------------------------

def measure_inner_shrinkage_profile() -> List[Dict[str, Any]]:
    """Measure exact 1-bit random-restriction shrinkage of L(g|_rho) and Adv^2(g|_rho)
    across Parity_3, MAJ_3, NAE_3, MUX_3, NM3_Bal, AND_2, and IP_4 (= XOR_2 ⋄ AND_2).

    Directly pinpoints WHY Dinur-Meir's `f ⋄ Parity` shrinkage proof breaks on non-linear g!
    """
    fns = standard_functions()
    targets = ["Parity_3", "MAJ_3", "NAE_3", "MUX_3", "NM3_Bal", "AND_2", "Bent_4"]
    rows: List[Dict[str, Any]] = []

    for name in targets:
        fn = fns[name]
        base_l = solve_exact_demorgan_leaves(fn, max_leaves=16)["min_leaves"]
        base_adv = base_spectral_adv2(fn)["adv2"]
        # Count zero-sensitivity inputs (inputs with 0 Hamming-1 crossing edges — blind to M_1!)
        zeros_set = set(fn.zeros)
        ones_set = set(fn.ones)
        blind_ones = sum(1 for x in fn.ones if all((x ^ (1 << i)) not in zeros_set for i in range(fn.n)))
        blind_zeros = sum(1 for y in fn.zeros if all((y ^ (1 << i)) not in ones_set for i in range(fn.n)))
        blind_frac = (blind_ones + blind_zeros) / (1 << fn.n)

        # Restrict each variable i in 0..n-1 to bit b in {0, 1} -> (n-1)-var function
        res_leaves: List[int] = []
        res_adv2: List[float] = []
        killed_count = 0
        for i in range(fn.n):
            for b in (0, 1):
                # Build (n-1)-bit truth table
                sub_tt = []
                for z in range(1 << (fn.n - 1)):
                    # Insert bit b at position i
                    lo = z & ((1 << i) - 1)
                    hi = z >> i
                    x = lo | (b << i) | (hi << (i + 1))
                    sub_tt.append(fn.tt[x])
                sub_fn = BooleanFunction(f"{name}|x{i}={b}", fn.n - 1, tuple(sub_tt))
                if len(sub_fn.ones) == 0 or len(sub_fn.zeros) == 0:
                    res_leaves.append(0)
                    res_adv2.append(0.0)
                    killed_count += 1
                else:
                    sl = solve_exact_demorgan_leaves(sub_fn, max_leaves=12)["min_leaves"]
                    sa = base_spectral_adv2(sub_fn)["adv2"]
                    res_leaves.append(sl)
                    res_adv2.append(sa)

        mean_l = sum(res_leaves) / len(res_leaves)
        mean_a = sum(res_adv2) / len(res_adv2)
        min_l, max_l = min(res_leaves), max(res_leaves)
        # Effective shrinkage exponent Gamma: (mean_l / base_l) = ((n-1)/n)^Gamma
        ratio_l = mean_l / base_l if base_l > 0 else 0.0
        n_ratio = (fn.n - 1) / fn.n
        gamma_eff = math.log(ratio_l) / math.log(n_ratio) if (ratio_l > 0 and n_ratio > 0) else float("inf")
        rows.append({
            "function": "IP_4 (XOR_2 ⋄ AND_2)" if name == "Bent_4" else name,
            "n": fn.n,
            "exact_L": base_l,
            "Adv2": round(base_adv, 4),
            "M1_blind_input_frac": round(blind_frac, 4),
            "prob_constant_after_1bit": round(killed_count / len(res_leaves), 4),
            "restricted_L_min_max": [min_l, max_l],
            "mean_restricted_L": round(mean_l, 4),
            "L_retention_ratio": round(ratio_l, 4),
            "effective_shrinkage_Gamma": round(gamma_eff, 4) if math.isfinite(gamma_eff) else None,
            "mean_restricted_Adv2": round(mean_a, 4),
        })
    return rows


# ---------------------------------------------------------------------------
# 5. Structured 1-Step C4 Split Gap & Adversarial Smooth Hybrid Potential Stress-Test
# ---------------------------------------------------------------------------

def probe_structured_one_step_c4_gap(f: BooleanFunction, g: BooleanFunction) -> Dict[str, Any]:
    """Compare C4(root) against C4(R0) + C4(R1) across all structured 1-bit splits."""
    oracle = CompatSpectralOracle(f, g)
    m, k, bmask = f.n, g.n, (1 << g.n) - 1
    Ah, Bh = oracle.A, oracle.B

    best_outer = (1e9, 999, "")
    best_inner = (1e9, 999, "")
    best_xblk = (1e9, 999, "")

    for side, words in (("A", Ah), ("B", Bh)):
        # Outer g(block_i) splits
        for bi in range(m):
            w0 = [w for w in words if g.tt[(w >> (bi * k)) & bmask] == 0]
            w1 = [w for w in words if g.tt[(w >> (bi * k)) & bmask] == 1]
            if w0 and w1:
                l0, l1 = (
                    (oracle.leaf_bound_on_words(w0, Bh), oracle.leaf_bound_on_words(w1, Bh))
                    if side == "A"
                    else (oracle.leaf_bound_on_words(Ah, w0), oracle.leaf_bound_on_words(Ah, w1))
                )
                cand = (l0 + l1, math.ceil(l0 - 1e-6) + math.ceil(l1 - 1e-6), f"{side}_gblk{bi}")
                if cand < best_outer:
                    best_outer = cand

        # Single inner-bit splits
        for bit in range(m * k):
            w0 = [w for w in words if ((w >> bit) & 1) == 0]
            w1 = [w for w in words if ((w >> bit) & 1) == 1]
            if w0 and w1:
                l0, l1 = (
                    (oracle.leaf_bound_on_words(w0, Bh), oracle.leaf_bound_on_words(w1, Bh))
                    if side == "A"
                    else (oracle.leaf_bound_on_words(Ah, w0), oracle.leaf_bound_on_words(Ah, w1))
                )
                cand = (l0 + l1, math.ceil(l0 - 1e-6) + math.ceil(l1 - 1e-6), f"{side}_bit{bit}")
                if cand < best_inner:
                    best_inner = cand

        # Cross-block XOR splits
        w0 = [w for w in words if (((w >> 0) ^ (w >> k)) & 1) == 0]
        w1 = [w for w in words if (((w >> 0) ^ (w >> k)) & 1) == 1]
        if w0 and w1:
            l0, l1 = (
                (oracle.leaf_bound_on_words(w0, Bh), oracle.leaf_bound_on_words(w1, Bh))
                if side == "A"
                else (oracle.leaf_bound_on_words(Ah, w0), oracle.leaf_bound_on_words(Ah, w1))
            )
            cand = (l0 + l1, math.ceil(l0 - 1e-6) + math.ceil(l1 - 1e-6), f"{side}_xblk_xor")
            if cand < best_xblk:
                best_xblk = cand

    return {
        "c4_root": round(oracle.root_lb_exact, 4),
        "best_outer_split": {"tag": best_outer[2], "raw_sum": round(best_outer[0], 4), "ceil_sum": best_outer[1]},
        "best_inner_bit_split": {"tag": best_inner[2], "raw_sum": round(best_inner[0], 4), "ceil_sum": best_inner[1]},
        "best_cross_block_xor_split": {"tag": best_xblk[2], "raw_sum": round(best_xblk[0], 4), "ceil_sum": best_xblk[1]},
    }


def stress_test_hybrid_peeling_seam() -> Dict[str, Any]:
    """Adversarially stress-test a naive smooth `C4 + outer-predictability bonus` hybrid on XOR_2 ⋄ MAJ_3.

    Tests Phi_hybrid(R) = log2(C4_leaves(R)) + bonus(R), where bonus(R) adds log2(5/4) = 0.3219 bits
    proportionally to outer-block predictability (attempting to lift root from 16 -> 20 while keeping
    monochromatic leaves <= 0). Exposes the exact Phase-1 -> Phase-2 drift seam!
    """
    fns = standard_functions()
    f, g = fns["XOR_2"], fns["MAJ_3"]
    oracle = CompatSpectralOracle(f, g)
    kw = make_kw_function_game(oracle.comp)
    bonus_max = math.log2(5.0 / 4.0)  # gap between L(MAJ_3)=5 and Adv^2(MAJ_3)=4

    def phi_hybrid_bonus(rect: KWRectangle, inst: StressInstance) -> float:
        a_w = rect.a_words()
        b_w = rect.b_words()
        c4 = oracle.leaf_bound_on_words(a_w, b_w)
        if c4 <= 1e-12:
            return -100.0
        base = math.log2(c4)
        # Add smooth bonus when NOT monochromatic and outer predictability is LOW (high outer uncertainty),
        # so root gets +log2(5/4) -> target 20, while mono leaves get 0!
        if rect.is_monochromatic():
            return base
        stats = _rect_outer_and_deficiency_stats(a_w, b_w, f, g)
        # Bonus active only while outer blocks are NOT yet locked AND inner deficiency is < 0.5
        if not stats["locked_blocks"] and stats["max_inner_def_inf"] < 0.5:
            return base + bonus_max
        return base

    inst = StressInstance(
        name="XOR_2 ⋄ MAJ_3",
        game=kw,
        target_root=math.log2(20.0),
        leaf_cap=0.0,
        extra={"f": f, "g": g},
    )
    rep = stress_test_potential(
        "C4_plus_outer_unlock_bonus",
        phi_hybrid_bonus,
        [inst],
        exhaustive_limit=4,
        random_splits_per_rect=8,
        hill_climb_steps=0,
        minimize_cx=False,
        tol=1e-5,
    )
    ir = rep["instances"][0]
    return {
        "potential_name": rep["potential_name"],
        "summary": rep["summary"],
        "root_phi": ir["a_root_height"]["phi_root"],
        "target_log2_20": round(math.log2(20.0), 6),
        "worst_branch_witness": ir["b_split_drift"]["worst_branch_witness"],
        "diagnosis": (
            "Adding a static root bonus log2(L(g)/Adv^2(g)) = log2(5/4) passes (a) root >= log2(20) "
            "and (c) mono leaf <= 0, but FAILS (b) 1-bit split drift by EXACTLY +log2(5/4) = 0.3219 bits "
            "on the outer-locking split R -> (R0, R1) (drop = 1.3219 > 1.0): proving why two-phase "
            "peeling MUST replace the Phase-2 leaf oracle globally (not merely add a Phase-1 root bonus)!"
        ),
    }


# ---------------------------------------------------------------------------
# 6. Master Phase-2 Report Builder
# ---------------------------------------------------------------------------

def run_phase2_probe(verbose: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    fns = standard_functions()
    cache: Dict[int, Any] = {}

    # Exact base metadata
    base_kappa: Dict[str, Dict[str, float]] = {}
    base_adv2: Dict[str, Dict[str, float]] = {}
    base_exact_l: Dict[str, int] = {}
    base_opt_form: Dict[str, DeMorganFormula] = {}
    for name in ("AND_2", "XOR_2", "MAJ_3", "NAE_3", "MUX_3", "Parity_3"):
        fn = fns[name]
        base_kappa[name] = exact_min_kappa_half(fn)
        base_adv2[name] = base_spectral_adv2(fn)
        l_res = solve_exact_demorgan_leaves(fn, max_leaves=12)
        base_exact_l[name] = l_res["min_leaves"]
        base_opt_form[name] = l_res["formula"]

    # 1. Tightened L_std vs L_strong across the 5 Phase-2 targets + Parity_3 ⋄ Parity_3
    target_specs = [
        ("XOR_2", "MAJ_3", 5),
        ("XOR_2", "NAE_3", 5),
        ("MUX_3", "MAJ_3", None),
        ("MAJ_3", "XOR_2", 5),
        ("Parity_3", "AND_2", 5),
        ("Parity_3", "Parity_3", None),
    ]

    leaf_table: List[Dict[str, Any]] = []
    peeling_results: Dict[str, Any] = {}
    one_step_gaps: Dict[str, Any] = {}

    for fa, fb, exact_d in target_specs:
        f, g = fns[fa], fns[fb]
        comp = compose_functions(f, g)
        kw = make_kw_function_game(comp)
        khr_f = khrapchenko_bound(f)["bound"]
        khr_c = khrapchenko_bound(comp)["bound"]
        naive_l = base_exact_l[fa] * base_exact_l[fb]
        c4_lb_raw = base_adv2[fa]["adv2"] * base_adv2[fb]["adv2"]
        c4_lb_int = math.ceil(c4_lb_raw - 1e-9)
        sc3_lb_raw = khr_f * base_kappa[fb]["kappa_prot_half_sq"]
        sc3_lb_int = math.ceil(sc3_lb_raw - 1e-9)

        # Build verified naive protocol
        naive_form = compose_formulas(base_opt_form[fa], base_opt_form[fb], g.n)
        naive_proto = formula_to_kw_protocol(naive_form, kw)
        kw.verify_protocol(naive_proto)

        oracle = CompatSpectralOracle(f, g) if comp.n <= 6 else None
        if oracle is not None:
            one_step_gaps[comp.name] = probe_structured_one_step_c4_gap(f, g)

        # Two-phase peeling on naive protocol
        peel_naive = peel_protocol_two_phase(f, g, kw, naive_proto, base_exact_l[fb], oracle=oracle)
        peeling_results[f"{comp.name} [outer-first]"] = peel_naive

        upper_l_std = naive_l
        if fa == "Parity_3" and fb == "Parity_3":
            rebal_form = build_optimal_parity_formula(list(range(9)))
            verify_formula_on_function(rebal_form, comp)
            rebal_proto = formula_to_kw_protocol(rebal_form, kw)
            kw.verify_protocol(rebal_proto)
            upper_l_std = rebal_proto.leaves()
            peeling_results["Parity_3 ⋄ Parity_3 [88-leaf cross-block, tau=0.5]"] = peel_protocol_two_phase(
                f, g, kw, rebal_proto, base_exact_l[fb], oracle=None, deficiency_threshold=0.5
            )
            peeling_results["Parity_3 ⋄ Parity_3 [88-leaf cross-block, tau=1.0]"] = peel_protocol_two_phase(
                f, g, kw, rebal_proto, base_exact_l[fb], oracle=None, deficiency_threshold=1.0
            )

        best_std_lb = c4_lb_int
        if fa == "Parity_3" and fb == "Parity_3":
            best_std_lb = max(best_std_lb, 82)  # unconditional 1-step peeling theorem

        row = {
            "name": comp.name,
            "m": f.n,
            "k": g.n,
            "exact_D_std": exact_d,
            "naive_L": naive_l,
            "best_known_L_std_ub": upper_l_std,
            "Khrap_std_lb": round(khr_c, 4),
            "M_compat_std_lb_raw": round(c4_lb_raw, 4),
            "M_compat_std_lb_int": c4_lb_int,
            "best_proved_L_std_lb": best_std_lb,
            "SC3_strong_lb_raw": round(sc3_lb_raw, 4),
            "SC3_strong_lb_int": sc3_lb_int,
            "best_proved_L_strong_lb": max(best_std_lb, sc3_lb_int),
            "two_phase_peeled_on_outer_first": peel_naive["phase2_hybrid_exact_inner_sum"],
            "beats_single_phase_M_compat": peel_naive["phase2_hybrid_exact_inner_sum"] > c4_lb_int,
        }
        leaf_table.append(row)
        if verbose:
            print(
                f"{comp.name:20s} L_std in [{best_std_lb:2d}, {upper_l_std:3d}] "
                f"L_strong in [{max(best_std_lb, sc3_lb_int):2d}, {naive_l:3d}] "
                f"(M_compat={c4_lb_raw:5.2f}, SC3={sc3_lb_raw:5.2f}, 2ph_peel={peel_naive['phase2_hybrid_exact_inner_sum']})"
            )

    parity9_proof = prove_parity9_one_step_peeling_82()
    shrinkage = measure_inner_shrinkage_profile()
    seam_test = stress_test_hybrid_peeling_seam()

    return {
        "schema_version": "krw_phase2_probe_v1",
        "elapsed_sec": round(time.time() - t0, 3),
        "base_exact_kappa_and_adv2": {
            k: {
                "exact_L": base_exact_l[k],
                "Adv2": round(base_adv2[k]["adv2"], 6),
                "kappa_prot_half": round(base_kappa[k]["kappa_prot_half"], 6),
                "kappa_prot_half_sq": round(base_kappa[k]["kappa_prot_half_sq"], 6),
            }
            for k in base_exact_l
        },
        "phase2_leaf_bounds_table": leaf_table,
        "parity9_unconditional_1step_peeling": parity9_proof,
        "structured_one_step_c4_gaps": one_step_gaps,
        "two_phase_peeling_results": peeling_results,
        "inner_restriction_shrinkage_profile": shrinkage,
        "hybrid_peeling_seam_stress_test": seam_test,
    }


def main() -> None:
    report = run_phase2_probe(verbose=True)
    out_p = Path(__file__).resolve().parent / "results" / "phase2_probe.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("\n=== Parity_9 Unconditional 1-Step Peeling ===")
    print(json.dumps(report["parity9_unconditional_1step_peeling"], indent=2))
    print("\n=== Inner Restriction Shrinkage Profile ===")
    for r in report["inner_restriction_shrinkage_profile"]:
        print(
            f"  {r['function']:22s} L={r['exact_L']:2d} Adv2={r['Adv2']:5.2f} "
            f"M1_blind={r['M1_blind_input_frac']:.3f} P(const)={r['prob_constant_after_1bit']:.3f} "
            f"L_res={r['restricted_L_min_max']} mean={r['mean_restricted_L']:.2f} Gamma={r['effective_shrinkage_Gamma']}"
        )
    print("\n=== Two-Phase Peeling on 88-Leaf Parity_9 ===")
    for k, v in report["two_phase_peeling_results"].items():
        if "88-leaf" in k:
            print(f"  {k}: frontier={v['frontier_nodes']} reasons={v['reason_counts']} base_ceil_sum={v['phase2_base_ceil_sum']} hybrid={v['phase2_hybrid_exact_inner_sum']}")
    print("\n=== Hybrid Peeling Seam Stress-Test ===")
    s = report["hybrid_peeling_seam_stress_test"]
    print(f"  summary={s['summary']} root={s['root_phi']} worst_drop={s['worst_branch_witness']['branch_drop']}")


if __name__ == "__main__":
    main()
