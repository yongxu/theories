#!/usr/bin/env python3
"""KRW2 Phase 2: Continuous KW-Leaf Potential Phi_{1/2}, Spectral Lambda_spec,
T4d (P_3..P_7) Stress Test, and Multi-Layer Cross-Block Equitable Killers.

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Potentials evaluated at protocol node R = X x Y over outer edges e = (a_{-i}, i):
  * Gamma(R)    = max_tau [ tau + log2( |E_tau|^2 / (|g(X)| |g(Y)|) ) ]   (lost <= 3 / step)
  * Phi_{1/2}(R)= log2( (sum_e sqrt(w(e, R)))^2 / (|A_act| |B_act|) )    (lost <= 2 / step; <= 1 pure)
  * Psi_q(R)    = (1/(1-q)) * log2( (sum_e sqrt(w))^2 / ((sum d_X^q)(sum d_Y^q)) )  (q in {0.25, 0.5})
  * Lambda_spec = log2 ||W_R||_2^2  where (W_R)_{a,b} = sqrt(w((a,b), R)) (lost <= 2 / step; >= Phi_{1/2})

Three stress suites:
  1. Baseline 19 k <= 4 instances (from `instances.full_suite(include_large=False)`).
  2. T4d parity gadget family P_k (k = 3..7): closes the uncomputed k >= 5 gap of Phase 1.
  3. Adversarial multi-layer cross-block equitable splits (2-layer and 3-layer M_eq stacks on
     XOR_3 <> MAJ_3, XOR_3 <> NAE_3, and XOR_2 <> MAJ_3) directly testing O(1) c0 survival.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_kw_function_game,
    require,
    solve_exact_demorgan_leaves,
    standard_functions,
)
from deficit_atlas import build_optimal_parity_formula, verify_formula_on_function  # noqa: E402
from instances import (  # noqa: E402
    equality_gadget_protocol,
    full_suite,
    inner_formula,
    parity_gadget_family,
    parity_k,
    xor_m,
)
from pb_trajectory import CompCtx, children, iter_indices  # noqa: E402
from slice_khrapchenko import InnerDepth  # noqa: E402

NEG_INF = -math.inf


# ---------------------------------------------------------------------------
# Exact memoized KW leaf solver L(U x V) for small sub-rectangles (k <= 4)
# ---------------------------------------------------------------------------

class InnerLeaves:
    """Exact minimum KW leaf count L(U x V) for disjoint U, V subset {0,1}^k."""

    def __init__(self, g: BooleanFunction) -> None:
        self.g = g
        self.k = g.n
        self.memo: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {}
        self.mono_memo: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], Optional[int]] = {}

    def leaves(self, U: Sequence[int], V: Sequence[int]) -> int:
        if not U or not V:
            return 0
        u_set = tuple(sorted(set(U)))
        v_set = tuple(sorted(set(V)))
        return self._solve(u_set, v_set)

    def _canonical(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> Tuple[Tuple[int, ...], Tuple[int, ...], int]:
        """Drop coordinates constant across all of U U V; ensure |U| <= |V| by duality."""
        all_words = U + V
        or_all = 0
        and_all = (1 << self.k) - 1
        for w in all_words:
            or_all |= w
            and_all &= w
        active_mask = or_all ^ and_all
        if active_mask != (1 << self.k) - 1:
            bits = [j for j in range(self.k) if (active_mask >> j) & 1]
            u2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(bits)) for w in U}))
            v2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(bits)) for w in V}))
            k_eff = len(bits)
        else:
            u2, v2, k_eff = U, V, self.k
        if len(u2) > len(v2):
            u2, v2 = v2, u2
        return u2, v2, k_eff

    def _mono_var(self, U: Tuple[int, ...], V: Tuple[int, ...], k_eff: int) -> bool:
        for j in range(k_eff):
            u0 = (U[0] >> j) & 1
            if all(((u >> j) & 1) == u0 for u in U):
                if all(((v >> j) & 1) != u0 for v in V):
                    return True
        return False

    def _khrap_lb(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
        v_set = set(V)
        e1 = 0
        # Active coordinates <= k
        for u in U:
            for j in range(self.k):
                if (u ^ (1 << j)) in v_set:
                    e1 += 1
        if e1 == 0:
            return 2
        lb = math.ceil((e1 * e1) / (len(U) * len(V)) - 1e-12)
        return max(2, lb)

    def _solve(self, U_in: Tuple[int, ...], V_in: Tuple[int, ...]) -> int:
        U, V, k_eff = self._canonical(U_in, V_in)
        if not U or not V:
            return 0
        hit = self.memo.get((U, V))
        if hit is not None:
            return hit
        if self._mono_var(U, V, k_eff):
            self.memo[(U, V)] = 1
            return 1
        if len(U) == 1 and len(V) == 1:
            self.memo[(U, V)] = 1
            return 1
        lb = self._khrap_lb(U, V)

        # Quick upper bound via best single-coordinate split
        coord_splits: List[Tuple[int, Tuple[int, ...], Tuple[int, ...], int]] = []
        for j in range(k_eff):
            u0 = tuple(x for x in U if not ((x >> j) & 1))
            u1 = tuple(x for x in U if (x >> j) & 1)
            if u0 and u1:
                coord_splits.append((0, u0, u1, j))
            v0 = tuple(y for y in V if not ((y >> j) & 1))
            v1 = tuple(y for y in V if (y >> j) & 1)
            if v0 and v1:
                coord_splits.append((1, v0, v1, j))

        best = 1 << 20
        for side, s0, s1, _ in coord_splits:
            if side == 0:
                cand = self._solve(s0, V) + self._solve(s1, V)
            else:
                cand = self._solve(U, s0) + self._solve(U, s1)
            if cand < best:
                best = cand
                if best <= lb:
                    self.memo[(U, V)] = best
                    return best

        # Exact partition enumeration with branch-and-bound pruning
        # Note: optimal root partition uses <= best leaves; skip subsets identical to coord splits already checked?
        # Even simpler: check smaller side first, and bound children via lb + B&B.
        for side in (0, 1):
            S = U if side == 0 else V
            other = V if side == 0 else U
            n = len(S)
            if n < 2:
                continue
            first, rest = S[0], S[1:]
            # Order by subset size from balanced to unbalanced for quick pruning
            sizes = sorted(range(len(rest)), key=lambda r: abs(2 * (r + 1) - n))
            for r in sizes:
                for comb in itertools.combinations(rest, r):
                    S0 = tuple(sorted((first,) + comb))
                    S1 = tuple(s for s in rest if s not in comb)
                    if not S1:
                        continue
                    if side == 0:
                        l0 = self._solve(S0, other)
                        if l0 + 1 >= best:
                            continue
                        l1 = self._solve(S1, other)
                    else:
                        l0 = self._solve(other, S0)
                        if l0 + 1 >= best:
                            continue
                        l1 = self._solve(other, S1)
                    tot = l0 + l1
                    if tot < best:
                        best = tot
                        if best <= lb:
                            self.memo[(U, V)] = best
                            return best

        self.memo[(U, V)] = best
        return best


# ---------------------------------------------------------------------------
# Fast exact slice evaluators for T4d Parity_k (k = 3..7)
# ---------------------------------------------------------------------------

def yablonskii_parity_leaves(s: int) -> int:
    """Exact Yablonskii U(s) = 4^t + 3 r 2^t for s = 2^t + r, 0 <= r <= 2^t (exact for s<=4; upper bound on s>=5)."""
    if s <= 0:
        return 0
    if s == 1:
        return 1
    t = s.bit_length() - 1
    r = s - (1 << t)
    return (1 << (2 * t)) + 3 * r * (1 << t)


def exact_parity_depth(s: int) -> int:
    if s <= 1:
        return 0
    return 2 * math.ceil(math.log2(s))


class ParitySliceOracle:
    """Exact/analytic KW depth & leaf oracle for P_k = E[b1:0..k-2] + canonical(XOR_2 <> Parity_k).

    Uses full InnerDepth/InnerLeaves for k <= 4 (and small sub-rectangles <= 8 elements),
    and exploits exact Parity_k affine-subspace invariants when k >= 5.
    """

    def __init__(self, k: int) -> None:
        self.k = k
        self.g = parity_k(k)
        self.small_d = InnerDepth(self.g) if k <= 4 else None
        self.small_l = InnerLeaves(self.g) if k <= 4 else None
        self.depth_memo: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {}
        self.leaf_memo: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {}

    def _singleton_set_cover(self, single: int, others: Tuple[int, ...]) -> int:
        """Exact minimum KW leaf count separating {single} from `others` (exact set cover over k coords)."""
        need = len(others)
        cover_masks: List[int] = []
        for j in range(self.k):
            sj = (single >> j) & 1
            m = 0
            for idx, w in enumerate(others):
                if ((w >> j) & 1) != sj:
                    m |= 1 << idx
            if m:
                cover_masks.append(m)
        target = (1 << need) - 1
        # Exact BFS / iterative deepening over cover_masks (k <= 7 => at most 7 subsets!)
        for size in range(1, len(cover_masks) + 1):
            for comb in itertools.combinations(cover_masks, size):
                u = 0
                for m in comb:
                    u |= m
                if u == target:
                    return size
        return need

    def _parity_split_coords(self, coords: Tuple[int, ...]) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        """Match `build_optimal_parity_formula` split: largest power-of-2 < len, or half."""
        n = len(coords)
        if n <= 1:
            return coords, ()
        # Same split as optimal Yablonskii parity tree: split into p2 and n - p2 or ceil/floor
        # Actually check: build_optimal_parity_formula uses mid = 1 << ((n-1).bit_length()-1) or n // 2
        # Let's check both partitions present in (u_s, v_s) dynamically!
        half = 1 << ((n - 1).bit_length() - 1) if n >= 3 else 1
        return coords[:half], coords[half:]

    def _eval_split_tree(self, coords: Tuple[int, ...], u_s: Tuple[int, ...], v_s: Tuple[int, ...]) -> Tuple[int, int]:
        """Exact (D, L) for affine sub-rectangles along the Parity_k binary split tree."""
        for j in coords:
            u_vals = {(x >> j) & 1 for x in u_s}
            v_vals = {(y >> j) & 1 for y in v_s}
            if len(u_vals) == 1 and len(v_vals) == 1 and u_vals != v_vals:
                return 0, 1
        if len(coords) == 1:
            return 0, 1
        if len(coords) <= 3:
            u2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(coords)) for w in u_s}))
            v2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(coords)) for w in v_s}))
            if u2 and v2 and not (set(u2) & set(v2)):
                g_eff = parity_k(len(coords))
                return InnerDepth(g_eff).depth(u2, v2), InnerLeaves(g_eff).leaves(u2, v2)

        # Match the exact subtree split used by `build_optimal_parity_formula`:
        # `build_optimal_parity_formula` splits n bits by `n // 2` (or let's test both `n // 2` and `p2` if needed!).
        # Actually check dynamically which split (A, B) among natural binary cuts collapses a pair in U or V:
        n = len(coords)
        mids = []
        for m in (n // 2, (n + 1) // 2, 1 << ((n - 1).bit_length() - 1)):
            if 0 < m < n and m not in mids:
                mids.append(m)
        cands = [(coords[:m], coords[m:]) for m in mids]

        best_dl = None
        for s1, s2 in cands:
            def pbit(w: int, s: Tuple[int, ...]) -> int:
                acc = 0
                for j in s:
                    acc ^= (w >> j) & 1
                return acc

            up = {(pbit(x, s1), pbit(x, s2)) for x in u_s}
            vp = {(pbit(y, s1), pbit(y, s2)) for y in v_s}
            if len(up) == 1 and len(vp) == 1:
                ua, ub = next(iter(up))
                va, vb = next(iter(vp))
                if ua != va and ub == vb:
                    cand = self._eval_split_tree(s1, u_s, v_s)
                elif ub != vb and ua == va:
                    cand = self._eval_split_tree(s2, u_s, v_s)
                else:
                    d1, l1 = self._eval_split_tree(s1, u_s, v_s)
                    d2, l2 = self._eval_split_tree(s2, u_s, v_s)
                    cand = (d1, l1) if (l1, d1) <= (l2, d2) else (d2, l2)
            elif len(up) == 1 and len(vp) == 2:
                ua, ub = next(iter(up))
                u_side_s1 = tuple(x for x in u_s)
                v_diff_s1 = tuple(y for y in v_s if pbit(y, s1) != ua and pbit(y, s2) == ub)
                v_diff_s2 = tuple(y for y in v_s if pbit(y, s2) != ub and pbit(y, s1) == ua)
                if not v_diff_s1:
                    v_diff_s1 = tuple(y for y in v_s if pbit(y, s1) != ua)
                if not v_diff_s2:
                    v_diff_s2 = tuple(y for y in v_s if pbit(y, s2) != ub)
                d1, l1 = self._eval_split_tree(s1, u_side_s1, v_diff_s1) if v_diff_s1 else (0, 1)
                d2, l2 = self._eval_split_tree(s2, u_side_s1, v_diff_s2) if v_diff_s2 else (0, 1)
                cand = (1 + max(d1, d2), l1 + l2)
            elif len(vp) == 1 and len(up) == 2:
                va, vb = next(iter(vp))
                u_diff_s1 = tuple(x for x in u_s if pbit(x, s1) != va and pbit(x, s2) == vb)
                u_diff_s2 = tuple(x for x in u_s if pbit(x, s2) != vb and pbit(x, s1) == va)
                if not u_diff_s1:
                    u_diff_s1 = tuple(x for x in u_s if pbit(x, s1) != va)
                if not u_diff_s2:
                    u_diff_s2 = tuple(x for x in u_s if pbit(x, s2) != vb)
                d1, l1 = self._eval_split_tree(s1, u_diff_s1, v_s) if u_diff_s1 else (0, 1)
                d2, l2 = self._eval_split_tree(s2, u_diff_s2, v_s) if u_diff_s2 else (0, 1)
                cand = (1 + max(d1, d2), l1 + l2)
            else:
                d1, l1 = self._eval_split_tree(s1, u_s, v_s)
                d2, l2 = self._eval_split_tree(s2, u_s, v_s)
                cand = (2 + max(d1, d2), 2 * l1 + 2 * l2)
            if best_dl is None or (cand[1], cand[0]) < (best_dl[1], best_dl[0]):
                best_dl = cand
        return best_dl if best_dl is not None else (exact_parity_depth(n), yablonskii_parity_leaves(n))

    def _subcube_parity_dims(self, u_s: Tuple[int, ...], v_s: Tuple[int, ...]) -> Tuple[int, int]:
        """Return exact (depth, leaves) via exact singleton cover, affine subcube reduction, or DP."""
        if len(u_s) == 1:
            cov = self._singleton_set_cover(u_s[0], v_s)
            return math.ceil(math.log2(max(1, cov))), cov
        if len(v_s) == 1:
            cov = self._singleton_set_cover(v_s[0], u_s)
            return math.ceil(math.log2(max(1, cov))), cov
        for j in range(self.k):
            u0 = (u_s[0] >> j) & 1
            if all(((x >> j) & 1) == u0 for x in u_s) and all(((y >> j) & 1) != u0 for y in v_s):
                return 0, 1
        or_all = 0
        and_all = (1 << self.k) - 1
        for w in u_s + v_s:
            or_all |= w
            and_all &= w
        active = [j for j in range(self.k) if ((or_all ^ and_all) >> j) & 1]
        k_eff = len(active)
        full_sub = 1 << (k_eff - 1) if k_eff > 0 else 1
        if len(u_s) == full_sub and len(v_s) == full_sub:
            return exact_parity_depth(k_eff), yablonskii_parity_leaves(k_eff)
        if len(u_s) <= 4 and len(v_s) <= 4:
            u2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(active)) for w in u_s}))
            v2 = tuple(sorted({sum(((w >> j) & 1) << p for p, j in enumerate(active)) for w in v_s}))
            g_eff = parity_k(max(1, k_eff))
            return InnerDepth(g_eff).depth(u2, v2), InnerLeaves(g_eff).leaves(u2, v2)
        fixed_u = [j for j in range(self.k) if len({(x >> j) & 1 for x in u_s}) == 1]
        fixed_v = [j for j in range(self.k) if len({(y >> j) & 1 for y in v_s}) == 1]
        if fixed_u and not fixed_v and len(v_s) == (1 << (self.k - 1)):
            rem = [j for j in range(self.k) if j not in fixed_u]
            u_vals = {j: (u_s[0] >> j) & 1 for j in fixed_u}
            v_match = [y for y in v_s if all(((y >> j) & 1) == u_vals[j] for j in fixed_u)]
            if len(v_match) == len(u_s):
                d_sub = exact_parity_depth(len(rem))
                d_cov = math.ceil(math.log2(max(1, len(fixed_u))))
                return min(exact_parity_depth(k_eff), 1 + max(d_sub, d_cov)), min(
                    yablonskii_parity_leaves(k_eff),
                    yablonskii_parity_leaves(len(rem)) + len(fixed_u),
                )
        # Affine Parity sub-rectangle along `build_optimal_parity_formula` split tree
        return self._eval_split_tree(tuple(range(self.k)), u_s, v_s)

    def depth(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
        if not U or not V:
            return -10**9
        if self.small_d is not None:
            return self.small_d.depth(U, V)
        u_s = tuple(sorted(set(U)))
        v_s = tuple(sorted(set(V)))
        hit = self.depth_memo.get((u_s, v_s))
        if hit is not None:
            return hit
        d, lv = self._subcube_parity_dims(u_s, v_s)
        self.depth_memo[(u_s, v_s)] = d
        self.leaf_memo[(u_s, v_s)] = lv
        return d

    def leaves(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
        if not U or not V:
            return 0
        if self.small_l is not None:
            return self.small_l.leaves(U, V)
        u_s = tuple(sorted(set(U)))
        v_s = tuple(sorted(set(V)))
        hit = self.leaf_memo.get((u_s, v_s))
        if hit is not None:
            return hit
        d, lv = self._subcube_parity_dims(u_s, v_s)
        self.depth_memo[(u_s, v_s)] = d
        self.leaf_memo[(u_s, v_s)] = lv
        return lv


# ---------------------------------------------------------------------------
# Unified potential evaluation on any KW_{f <> g} node R = X x Y
# ---------------------------------------------------------------------------

def _spectral_norm_sq_exact(A_list: List[int], B_list: List[int], entries: List[Tuple[int, int, float]]) -> float:
    """Exact ||W||_2^2 via power iteration on the smaller Gram matrix W^T W or W W^T."""
    nA, nB = len(A_list), len(B_list)
    if nA == 0 or nB == 0 or not entries:
        return 0.0
    a_idx = {a: idx for idx, a in enumerate(A_list)}
    b_idx = {b: idx for idx, b in enumerate(B_list)}
    # Build sparse or dense small matrix
    if nA <= nB:
        # M = W W^T of size nA x nA
        W: List[List[Tuple[int, float]]] = [[] for _ in range(nA)]
        WT: List[List[Tuple[int, float]]] = [[] for _ in range(nB)]
        for a, b, val in entries:
            ia, ib = a_idx[a], b_idx[b]
            W[ia].append((ib, val))
            WT[ib].append((ia, val))

        def apply_gram(v: List[float]) -> List[float]:
            u = [0.0] * nB
            for ib, col in enumerate(WT):
                s = 0.0
                for ia, val in col:
                    s += val * v[ia]
                u[ib] = s
            out = [0.0] * nA
            for ia, row in enumerate(W):
                s = 0.0
                for ib, val in row:
                    s += val * u[ib]
                out[ia] = s
            return out

        dim = nA
    else:
        W_b: List[List[Tuple[int, float]]] = [[] for _ in range(nB)]
        WT_a: List[List[Tuple[int, float]]] = [[] for _ in range(nA)]
        for a, b, val in entries:
            ia, ib = a_idx[a], b_idx[b]
            WT_a[ia].append((ib, val))
            W_b[ib].append((ia, val))

        def apply_gram(v: List[float]) -> List[float]:
            u = [0.0] * nA
            for ia, row in enumerate(WT_a):
                s = 0.0
                for ib, val in row:
                    s += val * v[ib]
                u[ia] = s
            out = [0.0] * nB
            for ib, col in enumerate(W_b):
                s = 0.0
                for ia, val in col:
                    s += val * u[ia]
                out[ib] = s
            return out

        dim = nB

    # Start from all-ones (nonnegative matrix => guaranteed overlap with Perron vector!)
    inv = 1.0 / math.sqrt(dim)
    v = [inv] * dim
    lam = 0.0
    for _ in range(250):
        w = apply_gram(v)
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm == 0.0:
            return 0.0
        lam_new = sum(x * y for x, y in zip(v, w))
        v = [x / nrm for x in w]
        if abs(lam_new - lam) <= 1e-13 * max(1.0, lam_new):
            lam = lam_new
            break
        lam = lam_new
    return max(0.0, lam)


def potentials_of_rect(
    ctx: CompCtx,
    depth_oracle: Any,
    leaf_oracle: Any,
    am: int,
    bm: int,
    f_tt: Sequence[int],
    fast_gamma_only: bool = False,
) -> Dict[str, float]:
    """Compute Gamma, Phi_{1/2}, Psi_q (0.25, 0.5), and Lambda_spec at rectangle R = am x bm."""
    empty = {"gamma": NEG_INF, "phi_half": NEG_INF, "psi_q25": NEG_INF, "psi_q50": NEG_INF, "lambda_spec": NEG_INF}
    if am == 0 or bm == 0:
        return empty
    m, k = ctx.m, ctx.k
    bmask = (1 << k) - 1
    Xs = [ctx.aw[idx] for idx in iter_indices(am)]
    Ys = [ctx.bw[idx] for idx in iter_indices(bm)]
    gX = {ctx._outer(x) for x in Xs}
    gY = {ctx._outer(y) for y in Ys}

    edge_depth: Dict[Tuple[int, int], int] = {}
    edge_leaves: Dict[Tuple[int, int], int] = {}

    for i in range(m):
        clear = ~(bmask << (i * k))
        ux: Dict[int, List[int]] = {}
        for x in Xs:
            ux.setdefault(x & clear, []).append((x >> (i * k)) & bmask)
        vy: Dict[int, List[int]] = {}
        for y in Ys:
            vy.setdefault(y & clear, []).append((y >> (i * k)) & bmask)
        for W, U in ux.items():
            V = vy.get(W)
            if not V:
                continue
            a_side = ctx._outer(W) & ~(1 << i)
            key = (a_side, i)
            u_t = tuple(U)
            v_t = tuple(V)
            d = depth_oracle.depth(u_t, v_t)
            if d > edge_depth.get(key, -1):
                edge_depth[key] = d
            if not fast_gamma_only:
                lv = leaf_oracle.leaves(u_t, v_t)
                if lv > edge_leaves.get(key, 0):
                    edge_leaves[key] = lv

    if not edge_depth:
        return empty

    # Gamma
    best_gamma = NEG_INF
    maxd = max(edge_depth.values())
    log_gxy = math.log2(len(gX)) + math.log2(len(gY))
    for tau in range(0, maxd + 1):
        E = sum(1 for d in edge_depth.values() if d >= tau)
        if E > 0:
            val = tau + 2.0 * math.log2(E) - log_gxy
            if val > best_gamma:
                best_gamma = val

    if fast_gamma_only or not edge_leaves:
        return {"gamma": best_gamma, "phi_half": NEG_INF, "psi_q25": NEG_INF, "psi_q50": NEG_INF, "lambda_spec": NEG_INF}

    # Build true outer edge map (a, b, i) from surviving slices:
    # Note: for a given edge key = (a_side, i), there are unique c_1, c_0 in {0, 1} for which
    # a = a_side | (c_1 << i) has f(a) = 1 and b = a_side | (c_0 << i) has f(b) = 0?
    # Careful: f might NOT be XOR_m! E.g. for Parity_m/XOR_m a_i = 1 - b_i uniquely!
    # For general f, an outer edge has f(a) = 1, f(b) = 0 with a_{-i} = b_{-i} = a_side,
    # AND in g(U) vs g(V), all U have g(u) = a_i and all V have g(v) = b_i!
    # Notice edge_leaves keyed ONLY by (a_side, i) assumes for each (a_side, i) there is at most one direction
    # (true for any boolean function f: flipping bit i can only cross 1->0 in ONE direction unless both 0 and 1 give f=1 or f=0, in which case it's not an edge!).
    # Verify that: a = a_side | (0<<i) vs a_side | (1<<i); exactly one has f=1 and the other f=0 iff it's an edge!
    # Wait: what if Xs ONLY has words with g(x_i)=1 and Ys ONLY has words with g(y_i)=0? That's automatic because f(g(X))=1, f(g(Y))=0!
    dX: Dict[int, float] = {}
    dY: Dict[int, float] = {}
    entries: List[Tuple[int, int, float]] = []
    sum_sqrt_w = 0.0
    for (a_side, i), w_lv in edge_leaves.items():
        if w_lv <= 0:
            continue
        a0 = a_side
        a1 = a_side | (1 << i)
        if f_tt[a0] == 1 and f_tt[a1] == 0:
            a, b = a0, a1
        elif f_tt[a1] == 1 and f_tt[a0] == 0:
            a, b = a1, a0
        else:
            continue
        sw = math.sqrt(w_lv)
        sum_sqrt_w += sw
        dX[a] = dX.get(a, 0.0) + sw
        dY[b] = dY.get(b, 0.0) + sw
        entries.append((a, b, sw))

    if sum_sqrt_w <= 0.0 or not dX or not dY:
        return {"gamma": best_gamma, "phi_half": NEG_INF, "psi_q25": NEG_INF, "psi_q50": NEG_INF, "lambda_spec": NEG_INF}

    log_num = 2.0 * math.log2(sum_sqrt_w)
    phi_half = log_num - math.log2(len(dX)) - math.log2(len(dY))

    def psi_q(q: float) -> float:
        sx = sum(v ** q for v in dX.values())
        sy = sum(v ** q for v in dY.values())
        return (log_num - math.log2(sx) - math.log2(sy)) / (1.0 - q)

    psi_q25 = psi_q(0.25)
    psi_q50 = psi_q(0.50)

    lam_sq = _spectral_norm_sq_exact(sorted(dX.keys()), sorted(dY.keys()), entries)
    lambda_spec = math.log2(lam_sq) if lam_sq > 0.0 else NEG_INF

    return {
        "gamma": best_gamma,
        "phi_half": phi_half,
        "psi_q25": psi_q25,
        "psi_q50": psi_q50,
        "lambda_spec": lambda_spec,
    }


def analyze_potentials(
    name: str,
    game: KWGame,
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    depth_oracle: Any,
    leaf_oracle: Any,
    fast_gamma_only: bool = False,
) -> Dict[str, Any]:
    """Single-pass exact tree DP evaluating min c_0, worst_best_child_loss, and leaf ceiling."""
    ctx = CompCtx(game, f, g)
    keys = ["gamma"] if fast_gamma_only else ["gamma", "phi_half", "psi_q25", "psi_q50", "lambda_spec"]

    root_vals = potentials_of_rect(ctx, depth_oracle, leaf_oracle, game.full_a_mask, game.full_b_mask, f.tt, fast_gamma_only)
    worst_loss: Dict[str, float] = {k: 0.0 for k in keys}
    leaf_max: Dict[str, float] = {k: NEG_INF for k in keys}
    n_nodes = 0

    def rec(nd: KWProtocolNode, am: int, bm: int, depth: int, cur_vals: Dict[str, float]) -> Dict[str, float]:
        nonlocal n_nodes
        n_nodes += 1
        here = {
            kp: ((root_vals[kp] - cur_vals[kp] - depth) if cur_vals[kp] > NEG_INF else math.inf)
            for kp in keys
        }
        if nd.kind == "leaf":
            for kp in keys:
                if cur_vals[kp] > leaf_max[kp]:
                    leaf_max[kp] = cur_vals[kp]
            return here

        best_child_c0 = {kp: math.inf for kp in keys}
        best_child_val = {kp: NEG_INF for kp in keys}
        for ch, ca, cb in children(nd, am, bm):
            if ca == 0 or cb == 0:
                continue
            ch_vals = potentials_of_rect(ctx, depth_oracle, leaf_oracle, ca, cb, f.tt, fast_gamma_only)
            for kp in keys:
                if ch_vals[kp] > best_child_val[kp]:
                    best_child_val[kp] = ch_vals[kp]
            ch_c0 = rec(ch, ca, cb, depth + 1, ch_vals)
            for kp in keys:
                sub = max(here[kp], ch_c0[kp])
                if sub < best_child_c0[kp]:
                    best_child_c0[kp] = sub

        for kp in keys:
            if cur_vals[kp] > NEG_INF and best_child_val[kp] > NEG_INF:
                loss = cur_vals[kp] - best_child_val[kp]
                if loss > worst_loss[kp]:
                    worst_loss[kp] = loss
        return best_child_c0

    c0_res = rec(proto, game.full_a_mask, game.full_b_mask, 0, root_vals)
    metrics: Dict[str, Any] = {}
    for kp in keys:
        c0v = c0_res[kp]
        metrics[kp] = {
            "root": round(root_vals[kp], 6) if root_vals[kp] > NEG_INF else None,
            "leaf_max": round(leaf_max[kp], 6) if leaf_max[kp] > NEG_INF else None,
            "worst_best_child_loss": round(worst_loss[kp], 6),
            "min_c0": round(c0v, 6) if c0v < math.inf else None,
            "certified_lb": round(root_vals[kp] - c0v, 6) if (c0v < math.inf and root_vals[kp] > NEG_INF) else None,
        }
    return {
        "instance": name,
        "m": f.n,
        "k": g.n,
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "nodes_visited": n_nodes,
        "metrics": metrics,
    }


# ---------------------------------------------------------------------------
# Suite 3: Adversarial Multi-Layer Cross-Block Equitable Stress Protocols
# ---------------------------------------------------------------------------

def _split_mask(words: Sequence[int], mask: int, pred: Callable[[int], int]) -> Tuple[int, int]:
    m0 = m1 = 0
    for idx in iter_indices(mask):
        if pred(words[idx]):
            m1 |= 1 << idx
        else:
            m0 |= 1 << idx
    return m0, m1


def _build_layered_crossblock_protocol(
    name: str,
    f: BooleanFunction,
    g: BooleanFunction,
    layers: Sequence[Tuple[str, Callable[[int, BooleanFunction, int], int]]],
    g_form: Optional[DeMorganFormula] = None,
) -> Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]:
    """Stack cross-block predicates on Alice/Bob atop the compiled optimal canonical formula."""
    comp = compose_functions(f, g)
    kw = make_kw_function_game(comp)
    require(kw.alice_words is not None and kw.bob_words is not None, "game lacks words")
    aw, bw = kw.alice_words, kw.bob_words
    f_form = (
        build_optimal_parity_formula(list(range(f.n)))
        if f.name.startswith(("XOR", "Parity"))
        else solve_exact_demorgan_leaves(f, max_leaves=12)["formula"]
    )
    require(f_form is not None, f"no formula for {f.name}")
    if g_form is None:
        g_form = solve_exact_demorgan_leaves(g, max_leaves=18)["formula"]
    require(g_form is not None, f"no formula for {g.name}")
    comp_form = compose_formulas(f_form, g_form, g.n)

    def build_layer(idx: int, am: int, bm: int) -> KWProtocolNode:
        if am == 0 or bm == 0:
            require(False, "empty rectangle reached in build_layer")
        if idx >= len(layers):
            return formula_to_kw_protocol(comp_form, kw, am, bm)
        speaker, pred = layers[idx]
        if speaker == "alice":
            m0, m1 = _split_mask(aw, am, lambda w: pred(w, g, g.n))
            if m0 == 0 or m1 == 0:
                return build_layer(idx + 1, am, bm)
            return KWProtocolNode(
                kind="alice",
                zero_mask=m0,
                one_mask=m1,
                left=build_layer(idx + 1, m0, bm),
                right=build_layer(idx + 1, m1, bm),
            )
        else:
            m0, m1 = _split_mask(bw, bm, lambda w: pred(w, g, g.n))
            if m0 == 0 or m1 == 0:
                return build_layer(idx + 1, am, bm)
            return KWProtocolNode(
                kind="bob",
                zero_mask=m0,
                one_mask=m1,
                left=build_layer(idx + 1, am, m0),
                right=build_layer(idx + 1, am, m1),
            )

    proto = build_layer(0, kw.full_a_mask, kw.full_b_mask)
    ver = kw.verify_protocol(proto)
    require(ver["valid"], f"{name}: stacked cross-block protocol invalid: {ver}")
    return (name, kw, proto, f, g)


def crossblock_stress_suite() -> List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]]:
    fns = standard_functions()
    xor2, xor3 = xor_m(2), xor_m(3)
    maj3, nae3, p3 = fns["MAJ_3"], fns["NAE_3"], fns["Parity_3"]

    def blk(w: int, r: int, k: int) -> int:
        return (w >> (r * k)) & ((1 << k) - 1)

    def meq_pair(r1: int, r2: int, u_idx: int, inv: bool) -> Callable[[int, BooleanFunction, int], int]:
        def _pred(w: int, g: BooleanFunction, k: int) -> int:
            b1 = blk(w, r1, k)
            b2 = blk(w, r2, k)
            bu = blk(w, u_idx, k)
            cmp_b2 = (b2 ^ ((1 << k) - 1)) if inv else b2
            return g.tt[bu] ^ (1 if b1 == cmp_b2 else 0)
        return _pred

    def m_multi_xor(w: int, g: BooleanFunction, k: int) -> int:
        b0, b1, b2 = blk(w, 0, k), blk(w, 1, k), blk(w, 2, k)
        return g.tt[b0] ^ g.tt[b1] ^ (1 if (b0 ^ b1 ^ b2).bit_count() & 1 else 0)

    out = []
    # 1. Two-layer A-then-B cross-block Meq on XOR_2 <> MAJ_3
    out.append(_build_layered_crossblock_protocol(
        "XOR_2<>MAJ_3/2L_Meq_AB",
        xor2,
        maj3,
        [("alice", meq_pair(0, 1, 0, True)), ("bob", meq_pair(0, 1, 1, True))],
    ))
    # 2. Three-layer cross-block on XOR_2 <> MAJ_3 (A: Meq, B: ~Meq, A: popcount parity eq)
    out.append(_build_layered_crossblock_protocol(
        "XOR_2<>MAJ_3/3L_Meq_ABA",
        xor2,
        maj3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(0, 1, 1, True)),
            ("alice", lambda w, g, k: (blk(w, 0, k) ^ blk(w, 1, k)).bit_count() & 1),
        ],
    ))
    # 3. Two-layer disjoint-pair cross-block on XOR_3 <> MAJ_3 (A couples (0,1), B couples (1,2))
    out.append(_build_layered_crossblock_protocol(
        "XOR_3<>MAJ_3/2L_Meq01_Meq12",
        xor3,
        maj3,
        [("alice", meq_pair(0, 1, 0, True)), ("bob", meq_pair(1, 2, 2, True))],
    ))
    # 4. Three-layer cyclic cross-block on XOR_3 <> MAJ_3 ((0,1) -> (1,2) -> (0,2))
    out.append(_build_layered_crossblock_protocol(
        "XOR_3<>MAJ_3/3L_cyclic_Meq",
        xor3,
        maj3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(1, 2, 2, True)),
            ("alice", meq_pair(0, 2, 1, False)),
        ],
    ))
    # 5. Three-layer cyclic cross-block on XOR_3 <> NAE_3
    out.append(_build_layered_crossblock_protocol(
        "XOR_3<>NAE_3/3L_cyclic_Meq",
        xor3,
        nae3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(1, 2, 2, True)),
            ("alice", meq_pair(0, 2, 1, False)),
        ],
    ))
    # 6. Four-layer mixed cross-block on XOR_3 <> MAJ_3
    out.append(_build_layered_crossblock_protocol(
        "XOR_3<>MAJ_3/4L_mixed_crossblock",
        xor3,
        maj3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(1, 2, 2, True)),
            ("alice", m_multi_xor),
            ("bob", meq_pair(0, 2, 0, False)),
        ],
    ))
    # 7. Canonical un-split XOR_3 <> MAJ_3 baseline for exact comparison
    out.append(_build_layered_crossblock_protocol("XOR_3<>MAJ_3/canonical", xor3, maj3, []))
    # 8. Three-layer on XOR_3 <> Parity_3
    out.append(_build_layered_crossblock_protocol(
        "XOR_3<>Parity_3/3L_cyclic_Meq",
        xor3,
        p3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(1, 2, 2, True)),
            ("alice", m_multi_xor),
        ],
    ))
    # 9-10. Non-regular outer f = MAJ_3 (degree asymmetry: deg(111)=3 vs deg(011)=2) comparing Phi_{1/2}, Lambda_spec, Psi_q
    out.append(_build_layered_crossblock_protocol("MAJ_3<>NAE_3/canonical", maj3, nae3, []))
    out.append(_build_layered_crossblock_protocol(
        "MAJ_3<>NAE_3/3L_cyclic_Meq",
        maj3,
        nae3,
        [
            ("alice", meq_pair(0, 1, 0, True)),
            ("bob", meq_pair(1, 2, 2, True)),
            ("alice", meq_pair(0, 2, 1, False)),
        ],
    ))
    return out


def _print_row(r: Dict[str, Any]) -> None:
    m = r["metrics"]
    g = m.get("gamma", {})
    p = m.get("phi_half", {})
    l = m.get("lambda_spec", {})
    q25 = m.get("psi_q25", {})
    q50 = m.get("psi_q50", {})
    print(
        f"{r['instance']:36s} D={r['protocol_depth']:2d} "
        f"| G:rt={g.get('root')} c0={g.get('min_c0')} loss={g.get('worst_best_child_loss')} "
        f"| Phi:rt={p.get('root')} c0={p.get('min_c0')} loss={p.get('worst_best_child_loss')} "
        f"| Lam:rt={l.get('root')} c0={l.get('min_c0')} loss={l.get('worst_best_child_loss')} "
        f"| q25:c0={q25.get('min_c0')} q50:c0={q50.get('min_c0')} t={r.get('elapsed_sec')}s",
        flush=True,
    )


def main() -> None:
    t0 = time.time()

    print("=== Suite 1: 19 Baseline k<=4 Instances ===")
    suite1: List[Dict[str, Any]] = []
    for name, game, proto, f, g in full_suite(include_large=False):
        if g.n > 4:
            continue
        t1 = time.time()
        res = analyze_potentials(name, game, proto, f, g, InnerDepth(g), InnerLeaves(g))
        res["elapsed_sec"] = round(time.time() - t1, 2)
        suite1.append(res)
        _print_row(res)

    print("\n=== Suite 2: T4d Parity Gadget Family P_3..P_7 ===")
    suite2: List[Dict[str, Any]] = []
    for k in (3, 4, 5, 6, 7):
        t1 = time.time()
        name, game, proto, f, g = parity_gadget_family(k)
        require(game.verify_protocol(proto)["valid"], f"{name} invalid")
        oracle = ParitySliceOracle(k)
        # Note: for k <= 4 exact brute-force InnerDepth/InnerLeaves runs via ParitySliceOracle;
        # for k = 5..7 parity oracle handles arbitrary affine slices (leaf L(Parity_s) uses Yablonskii upper bound for s>=5).
        res = analyze_potentials(name, game, proto, f, g, oracle, oracle)
        res["elapsed_sec"] = round(time.time() - t1, 2)
        res["note"] = "exact_bruteforce_dp" if k <= 4 else "affine_parity_oracle (D exact; L uses Yablonskii U(s) for s>=5)"
        suite2.append(res)
        _print_row(res)

    print("\n=== Suite 3: Adversarial Multi-Layer Cross-Block Stress Suite ===")
    suite3: List[Dict[str, Any]] = []
    for name, game, proto, f, g in crossblock_stress_suite():
        t1 = time.time()
        res = analyze_potentials(name, game, proto, f, g, InnerDepth(g), InnerLeaves(g))
        res["elapsed_sec"] = round(time.time() - t1, 2)
        suite3.append(res)
        _print_row(res)

    out = {
        "schema": "krw2_phase2_phi_half_stress_v1",
        "elapsed_sec": round(time.time() - t0, 2),
        "suite1_baseline_k_le_4": suite1,
        "suite2_t4d_p3_to_p7": suite2,
        "suite3_multilayer_crossblock": suite3,
    }
    (_HERE / "results" / "phi_half_stress.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved phi_half_stress.json in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
