#!/usr/bin/env python3
"""Gate A Lab: Unified Spectral Power Family W_R^(alpha) = w(e, R)^alpha.

Implements and tests the continuous slice-leaf weight w(e, R) = max_W w_ub(U_W, V_W) across
W_R^(alpha)[a, b] = w((a, b), R)^alpha and Lambda^(alpha)(R) = (1 / alpha) * log2 ||W_R^(alpha)||_2:
  - alpha = 1.0  (Lambda_lin): 4-line triangle inequality -> step loss <= 1, giving an
                 unconditional LEAF-COUNT lower bound L_KW(f <> g) >= ||M_f||_2 * L(g).
  - alpha = 0.5  (Lambda_spec = log2 ||W_R||_2^2): worst-case step loss <= 2, which proves a
                 DEPTH lower bound D >= 0.5 * Lambda_spec(root) = log2(||M_f||_2 * sqrt(L(g))),
                 and is REFUTED as an unconditional leaf lower bound by 88leaf_P5xP4
                 (2^{Lambda_spec(root)} = 90 > 88 true leaves).
  - alpha = 1/3  : empirical probe over the 28-instance suite (15/28 positive minimax c0,
                 max 2.0; 13/28 have minimax c0 == 0.0).

Runs cleanly under `python3 -B -O` using Python stdlib only.
Does NOT write absolute machine paths to output JSON.
"""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
_EXPS = _HERE.parent
sys.path.insert(0, str(_EXPS / "krw-frontier-lab"))
sys.path.insert(0, str(_EXPS / "krw2-o1st-lab"))

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_function,
    make_kw_function_game,
    solve_exact_demorgan_leaves,
)
from deficit_atlas import build_optimal_parity_formula, verify_formula_on_function  # noqa: E402
from pb_trajectory import CompCtx, children, coupled_count, iter_indices, side_key  # noqa: E402
import instances as krw2_inst  # noqa: E402


def require(cond: bool, msg: str) -> None:
    """Runtime check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Pure-stdlib Exact Spectral Norm (Largest Singular Value) via Jacobi on Gram
# ---------------------------------------------------------------------------

def spectral_norm(mat: List[List[float]]) -> float:
    """Compute exact ||M||_2 = sqrt(lambda_max(M^T M)) via symmetric Jacobi."""
    if not mat or not mat[0]:
        return 0.0
    rows, cols = len(mat), len(mat[0])
    if cols <= rows:
        n = cols
        gram = [[0.0] * n for _ in range(n)]
        for i in range(rows):
            ri = mat[i]
            for a in range(n):
                ra = ri[a]
                if ra == 0.0:
                    continue
                ga = gram[a]
                for b in range(a, n):
                    ga[b] += ra * ri[b]
        for a in range(n):
            for b in range(a):
                gram[a][b] = gram[b][a]
    else:
        n = rows
        gram = [[0.0] * n for _ in range(n)]
        for a in range(n):
            ra = mat[a]
            for b in range(a, n):
                s = sum(ra[c] * mat[b][c] for c in range(cols))
                gram[a][b] = gram[b][a] = s

    max_diag = max(gram[i][i] for i in range(n))
    max_off = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            v = abs(gram[i][j])
            if v > max_off:
                max_off = v
    if max_diag <= 1e-18 and max_off <= 1e-18:
        return 0.0
    if n == 1:
        return math.sqrt(max(0.0, gram[0][0]))

    for _ in range(48 * n * n):
        p, q = 0, 1
        best = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(gram[i][j])
                if val > best:
                    best = val
                    p, q = i, j
        if best <= 1e-12 * max(1.0, max_diag):
            break
        app, aqq, apq = gram[p][p], gram[q][q], gram[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        gram[p][p] = app - t * apq
        gram[q][q] = aqq + t * apq
        gram[p][q] = gram[q][p] = 0.0
        for k in range(n):
            if k == p or k == q:
                continue
            gkp, gkq = gram[k][p], gram[k][q]
            gram[k][p] = gram[p][k] = c * gkp - s * gkq
            gram[k][q] = gram[q][k] = s * gkp + c * gkq

    return math.sqrt(max(0.0, max(gram[i][i] for i in range(n))))


# ---------------------------------------------------------------------------
# Cached Exact InnerLeaves Oracle (L_KW(U, V))
# ---------------------------------------------------------------------------

class InnerLeavesOracle:
    """Bitmask-memoized leaf oracle L_KW(U, V) / upper bound on g : {0,1}^k -> {0,1}.

    Search policy:
      - Exact over ALL non-empty bipartitions whenever the side being split has <= 6 elements.
      - Uses 1-bit coordinate splits throughout, and adds 2-bit Boolean gate splits when
        |U| + |V| > 12 (root-near slices of k=4 functions such as IP_4 and Res1_4), returning an
        admissible upper bound verified at root against solve_exact_demorgan_leaves.
    """

    def __init__(self, g: BooleanFunction) -> None:
        self.g = g
        self.k = g.n
        self.memo: Dict[Tuple[int, int], int] = {}
        self.ones_full = 0
        self.zeros_full = 0
        for x, val in enumerate(g.tt):
            if val:
                self.ones_full |= 1 << x
            else:
                self.zeros_full |= 1 << x

    def _is_mono(self, u_mask: int, v_mask: int) -> bool:
        for j in range(self.k):
            u0 = u1 = v0 = v1 = False
            mm = u_mask
            while mm:
                lsb = mm & -mm
                x = lsb.bit_length() - 1
                if (x >> j) & 1:
                    u1 = True
                else:
                    u0 = True
                if u0 and u1:
                    break
                mm ^= lsb
            if u0 and u1:
                continue
            mm = v_mask
            while mm:
                lsb = mm & -mm
                y = lsb.bit_length() - 1
                if (y >> j) & 1:
                    v1 = True
                else:
                    v0 = True
                if v0 and v1:
                    break
                mm ^= lsb
            if v0 and v1:
                continue
            if (u0 and not v0) or (u1 and not v1):
                return True
        return False

    def _khrap_lb(self, u_mask: int, v_mask: int) -> int:
        edges = 0
        mm = u_mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            for j in range(self.k):
                if (v_mask >> (u ^ (1 << j))) & 1:
                    edges += 1
            mm ^= lsb
        nu = u_mask.bit_count()
        nv = v_mask.bit_count()
        if edges == 0:
            return 1
        return max(1, math.ceil((edges * edges) / float(nu * nv)))

    def leaves(self, u_mask: int, v_mask: int) -> int:
        if u_mask == 0 or v_mask == 0:
            return 0
        key = (u_mask, v_mask)
        hit = self.memo.get(key)
        if hit is not None:
            return hit
        if self._is_mono(u_mask, v_mask):
            self.memo[key] = 1
            return 1

        nu = u_mask.bit_count()
        nv = v_mask.bit_count()
        best = 10 ** 9
        cand_splits: List[Tuple[bool, int, int]] = []  # (is_u, s0, s1)

        # 1-bit coordinate splits and 2-bit Boolean gate splits (covers AND/OR/XOR sub-formula cuts like IP_4 / Res1_4)
        for j in range(self.k):
            for is_u, mask in ((True, u_mask), (False, v_mask)):
                s0 = s1 = 0
                mm = mask
                while mm:
                    lsb = mm & -mm
                    x = lsb.bit_length() - 1
                    if (x >> j) & 1:
                        s1 |= lsb
                    else:
                        s0 |= lsb
                    mm ^= lsb
                if s0 and s1:
                    cand_splits.append((is_u, s0, s1))

        if nu + nv > 12:
            for a_bit in range(self.k):
                for b_bit in range(a_bit + 1, self.k):
                    for mode in range(6):
                        for is_u, mask in ((True, u_mask), (False, v_mask)):
                            s0 = s1 = 0
                            mm = mask
                            while mm:
                                lsb = mm & -mm
                                x = lsb.bit_length() - 1
                                ba = (x >> a_bit) & 1
                                bb = (x >> b_bit) & 1
                                if mode == 0:
                                    flag = ba & bb
                                elif mode == 1:
                                    flag = ba | bb
                                elif mode == 2:
                                    flag = ba ^ bb
                                elif mode == 3:
                                    flag = (1 ^ ba) & bb
                                elif mode == 4:
                                    flag = ba & (1 ^ bb)
                                else:
                                    flag = (1 ^ ba) & (1 ^ bb)
                                if flag:
                                    s1 |= lsb
                                else:
                                    s0 |= lsb
                                mm ^= lsb
                            if s0 and s1:
                                cand_splits.append((is_u, s0, s1))

        # Exact all-subset bipartitions whenever the side being split has <= 6 elements (at most 31 bipartitions)
        for is_u, mask in ((True, u_mask), (False, v_mask)):
            cnt_side = mask.bit_count()
            if 2 <= cnt_side <= 6:
                elems = []
                mm = mask
                while mm:
                    lsb = mm & -mm
                    elems.append(lsb)
                    mm ^= lsb
                first = elems[0]
                rest = elems[1:]
                n_r = len(rest)
                for sub in range(1 << n_r):
                    if sub == (1 << n_r) - 1:
                        continue
                    s0 = first
                    for idx_e in range(n_r):
                        if (sub >> idx_e) & 1:
                            s0 |= rest[idx_e]
                    cand_splits.append((is_u, s0, mask ^ s0))

        # Deduplicate while preserving heuristic order
        seen = set()
        for is_u, s0, s1 in cand_splits:
            s_canon = (is_u, min(s0, s1), max(s0, s1))
            if s_canon in seen:
                continue
            seen.add(s_canon)
            if is_u:
                lb = max(1, self._khrap_lb(s0, v_mask)) + max(1, self._khrap_lb(s1, v_mask))
                if lb >= best:
                    continue
                val = self.leaves(s0, v_mask) + self.leaves(s1, v_mask)
            else:
                lb = max(1, self._khrap_lb(u_mask, s0)) + max(1, self._khrap_lb(u_mask, s1))
                if lb >= best:
                    continue
                val = self.leaves(u_mask, s0) + self.leaves(u_mask, s1)
            if val < best:
                best = val
                if best == 2:
                    break

        self.memo[key] = best
        return best


# ---------------------------------------------------------------------------
# W_R^(alpha) Evaluation across alpha in {1.0, 0.5, 1/3}
# ---------------------------------------------------------------------------

def build_outer_index(ctx: CompCtx) -> Tuple[List[int], List[int]]:
    ones_f = [a for a in range(1 << ctx.m) if ctx.f.tt[a] == 1]
    zeros_f = [b for b in range(1 << ctx.m) if ctx.f.tt[b] == 0]
    return ones_f, zeros_f


def build_edge_weight_matrix(
    ctx: CompCtx,
    oracle: InnerLeavesOracle,
    ones_f: List[int],
    zeros_f: List[int],
    am: int,
    bm: int,
) -> List[List[float]]:
    """Build matrix W_edge[a_idx][b_idx] = w((a, b), R) = max_{slice W} L_KW(U_W, V_W) on outer edges."""
    na, nb = len(ones_f), len(zeros_f)
    a_idx = {a: i for i, a in enumerate(ones_f)}
    b_idx = {b: j for j, b in enumerate(zeros_f)}

    # Group inner subsets as integer bitmasks over {0..2^k-1} per (a_idx, block_i, side_key)
    a_masks: Dict[Tuple[int, int, int], int] = {}
    for ai in iter_indices(am):
        w = ctx.aw[ai]
        ap = a_idx[ctx.a_outer[ai]]
        for i in range(ctx.m):
            key = (ap, i, side_key(w, i, ctx.k))
            a_masks[key] = a_masks.get(key, 0) | (1 << ctx.block(w, i))

    b_masks: Dict[Tuple[int, int, int, int], int] = {}
    for bi in iter_indices(bm):
        w = ctx.bw[bi]
        b = ctx.b_outer[bi]
        bp = b_idx[b]
        for i in range(ctx.m):
            a_nbr = b ^ (1 << i)
            if a_nbr not in a_idx:
                continue
            ap = a_idx[a_nbr]
            key = (ap, bp, i, side_key(w, i, ctx.k))
            b_masks[key] = b_masks.get(key, 0) | (1 << ctx.block(w, i))

    w_mat = [[0.0] * nb for _ in range(na)]
    for (ap, bp, i, sk), v_mask in b_masks.items():
        u_mask = a_masks.get((ap, i, sk), 0)
        if u_mask == 0:
            continue
        val = float(oracle.leaves(u_mask, v_mask))
        if val > w_mat[ap][bp]:
            w_mat[ap][bp] = val
    return w_mat


def eval_lambda_alpha(w_mat: List[List[float]], alpha: float) -> Tuple[float, float]:
    """Given edge weight matrix w(e, R), form W_R^(alpha) = w^alpha and return (||W^(alpha)||_2^(1/alpha), Lambda^(alpha))."""
    if not w_mat or not w_mat[0]:
        return 0.0, -1e9
    mat_a = [[(val ** alpha) if val > 0.0 else 0.0 for val in row] for row in w_mat]
    nrm = spectral_norm(mat_a)
    if nrm <= 1e-12:
        return 0.0, -1e9
    lam = math.log2(nrm) / alpha
    return nrm ** (1.0 / alpha), lam


def evaluate_protocol_alpha_family(
    name: str,
    game: KWGame,
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    oracle_cache: Dict[str, InnerLeavesOracle],
    alphas: Sequence[float] = (1.0, 0.5, 1.0 / 3.0),
) -> Dict[str, object]:
    """Walk the full protocol tree once, recording exact step losses and minimax c0 for each alpha."""
    ctx = CompCtx(game, f, g)
    ones_f, zeros_f = build_outer_index(ctx)
    oracle = oracle_cache.setdefault(g.name, InnerLeavesOracle(g))
    root_am = (1 << len(ctx.aw)) - 1
    root_bm = (1 << len(ctx.bw)) - 1

    # Walk tree keyed by (id(node), am, bm) so shared subtrees evaluate accurately under distinct masks
    node_stats: Dict[Tuple[int, int, int], Dict[float, Tuple[float, float]]] = {}
    subadd_viol = {a: 0 for a in alphas}
    max_step_loss = {a: -1e9 for a in alphas}
    pure_outer_max_loss = {a: -1e9 for a in alphas}
    pure_inner_max_loss = {a: -1e9 for a in alphas}
    leaf_max_bound = {a: 0.0 for a in alphas}

    def outer_sets(am: int, bm: int) -> Tuple[frozenset, frozenset]:
        return (
            frozenset(ctx.a_outer[ai] for ai in iter_indices(am)),
            frozenset(ctx.b_outer[bi] for bi in iter_indices(bm)),
        )

    def walk(node: KWProtocolNode, am: int, bm: int, depth: int) -> Dict[float, float]:
        """Return minimax c0 residual loss along best path from `node` to leaf for each alpha."""
        w_mat = build_edge_weight_matrix(ctx, oracle, ones_f, zeros_f, am, bm)
        vals = {a: eval_lambda_alpha(w_mat, a) for a in alphas}
        node_stats[(id(node), am, bm)] = vals
        if node.kind == "leaf":
            if am != 0 and bm != 0:
                for a in alphas:
                    leaf_max_bound[a] = max(leaf_max_bound[a], vals[a][0])
            return {a: vals[a][1] for a in alphas}

        ch = children(node, am, bm)
        (c0_node, am0, bm0), (c1_node, am1, bm1) = ch[0], ch[1]
        walk(c0_node, am0, bm0, depth + 1)
        walk(c1_node, am1, bm1, depth + 1)
        v0 = node_stats[(id(c0_node), am0, bm0)]
        v1 = node_stats[(id(c1_node), am1, bm1)]

        # Check pure outer vs pure inner split heuristics via outer active sets
        oa_p, ob_p = outer_sets(am, bm)
        oa_0, ob_0 = outer_sets(am0, bm0)
        oa_1, ob_1 = outer_sets(am1, bm1)
        is_pure_outer = (oa_0 & oa_1 == frozenset()) or (ob_0 & ob_1 == frozenset())
        is_pure_inner = (oa_0 == oa_p and oa_1 == oa_p and ob_0 == ob_p and ob_1 == ob_p)

        for a in alphas:
            _, lp = vals[a]
            _, l0 = v0[a]
            _, l1 = v1[a]
            # Spectral triangle check on ||W^(alpha)||_2 (stored indirectly via 2^{alpha*lam})
            np_ = 2.0 ** (a * lp) if lp > -1e8 else 0.0
            n0_ = 2.0 ** (a * l0) if l0 > -1e8 else 0.0
            n1_ = 2.0 ** (a * l1) if l1 > -1e8 else 0.0
            if np_ > n0_ + n1_ + 1e-7:
                subadd_viol[a] += 1
            best_c = max(l0, l1)
            step_loss = lp - best_c if lp > -1e8 else 0.0
            max_step_loss[a] = max(max_step_loss[a], step_loss)
            if is_pure_outer:
                pure_outer_max_loss[a] = max(pure_outer_max_loss[a], step_loss)
            if is_pure_inner:
                pure_inner_max_loss[a] = max(pure_inner_max_loss[a], step_loss)
        return {}

    walk(proto, root_am, root_bm, 0)
    root_vals = node_stats[(id(proto), root_am, root_bm)]

    minimax_c0: Dict[float, float] = {}
    for a in alphas:
        root_lam = root_vals[a][1]

        def dfs_c0(node: KWProtocolNode, am: int, bm: int, depth: int) -> float:
            lam_here = node_stats[(id(node), am, bm)][a][1]
            here_def = max(0.0, root_lam - depth - lam_here)
            if node.kind == "leaf":
                return here_def
            ch = children(node, am, bm)
            d0 = dfs_c0(ch[0][0], ch[0][1], ch[0][2], depth + 1)
            d1 = dfs_c0(ch[1][0], ch[1][1], ch[1][2], depth + 1)
            return max(here_def, min(d0, d1))

        minimax_c0[a] = round(dfs_c0(proto, root_am, root_bm, 0), 6)

    per_alpha = {}
    for a in alphas:
        key = "alpha_1" if abs(a - 1.0) < 1e-6 else ("alpha_half" if abs(a - 0.5) < 1e-6 else "alpha_third")
        root_b, root_l = root_vals[a]
        per_alpha[key] = {
            "alpha": round(a, 6),
            "root_bound": round(root_b, 4),
            "root_lambda_bits": round(root_l, 6),
            "max_leaf_bound": round(leaf_max_bound[a], 4),
            "subadd_violations": subadd_viol[a],
            "max_best_child_loss_bits": round(max(0.0, max_step_loss[a]), 6),
            "pure_outer_max_loss_bits": round(max(0.0, pure_outer_max_loss[a]), 6) if pure_outer_max_loss[a] > -1e8 else None,
            "pure_inner_max_loss_bits": round(max(0.0, pure_inner_max_loss[a]), 6) if pure_inner_max_loss[a] > -1e8 else None,
            "minimax_c0_bits": minimax_c0[a],
        }

    return {
        "instance": name,
        "m": ctx.m,
        "k": ctx.k,
        "N": ctx.N,
        "true_leaves": proto.leaves(),
        "N_sq": ctx.N ** 2,
        "N_cu": ctx.N ** 3,
        **per_alpha,
    }


def make_skewed_and_large_instances(oracle_cache: Dict[str, InnerLeavesOracle]) -> List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]]:
    """Construct skewed outer f (OR_3, OR_4, Tribes_2x2, MUX_3, MAJ_3), m=4,5 XOR, and diagonal splits."""
    p2_fn = make_function("Parity_2", 2, lambda x: bin(x).count("1") & 1)
    p2_fm = build_optimal_parity_formula([0, 1])
    p3_fn = make_function("Parity_3", 3, lambda x: bin(x).count("1") & 1)
    p3_fm = build_optimal_parity_formula([0, 1, 2])
    maj3_fn = make_function("MAJ_3", 3, lambda x: 1 if bin(x).count("1") >= 2 else 0)
    maj3_fm = krw2_inst.inner_formula("MAJ_3", maj3_fn)

    outer_defs: List[Tuple[BooleanFunction, DeMorganFormula, BooleanFunction, DeMorganFormula]] = [
        (make_function("XOR_4", 4, lambda x: bin(x).count("1") & 1), build_optimal_parity_formula([0, 1, 2, 3]), p2_fn, p2_fm),
        (make_function("XOR_5", 5, lambda x: bin(x).count("1") & 1), build_optimal_parity_formula([0, 1, 2, 3, 4]), p2_fn, p2_fm),
        (make_function("OR_3", 3, lambda x: 1 if x != 0 else 0),
         krw2_inst.f_or(krw2_inst.f_or(krw2_inst.lit(0), krw2_inst.lit(1)), krw2_inst.lit(2)), p3_fn, p3_fm),
        (make_function("OR_4", 4, lambda x: 1 if x != 0 else 0),
         krw2_inst.f_or(krw2_inst.f_or(krw2_inst.lit(0), krw2_inst.lit(1)), krw2_inst.f_or(krw2_inst.lit(2), krw2_inst.lit(3))),
         p2_fn, p2_fm),
        (make_function("Tribes_2x2", 4, lambda x: 1 if (((x & 3) == 3) or (((x >> 2) & 3) == 3)) else 0),
         krw2_inst.f_or(krw2_inst.f_and(krw2_inst.lit(0), krw2_inst.lit(1)), krw2_inst.f_and(krw2_inst.lit(2), krw2_inst.lit(3))),
         p2_fn, p2_fm),
        (make_function("MUX_3", 3, lambda x: ((x >> 2) & 1) if (x & 1) else ((x >> 1) & 1)),
         krw2_inst.f_or(krw2_inst.f_and(krw2_inst.lit(0, True), krw2_inst.lit(1)), krw2_inst.f_and(krw2_inst.lit(0), krw2_inst.lit(2))),
         p3_fn, p3_fm),
        (maj3_fn, maj3_fm, p3_fn, p3_fm),
    ]

    out: List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]] = []
    for f_fn, f_fm, g_fn, g_fm in outer_defs:
        comp = compose_functions(f_fn, g_fn)
        game = make_kw_function_game(comp)
        canon = compose_formulas(f_fm, g_fm, g_fn.n)
        verify_formula_on_function(canon, comp)
        out.append((f"{f_fn.name}<>{g_fn.name}/canonical", game, formula_to_kw_protocol(canon, game), f_fn, g_fn))
        # Also test adversarial equality gadget on block 0 bits for smaller instances (N <= 9)
        if f_fn.n * g_fn.n <= 9 and g_fn.n >= 2:
            proto_adv = krw2_inst.equality_gadget_protocol(
                game, g_fn.n, [(0, (0, 1))], lambda am, bm, c=canon, gm=game: formula_to_kw_protocol(c, gm, am, bm)
            )
            out.append((f"{f_fn.name}<>{g_fn.name}/adv_E0", game, proto_adv, f_fn, g_fn))
    return out


def anti_false_block_88leaf_audit() -> Dict[str, object]:
    """Contrast product-prior false blocks (40/88 leaves) vs coupled S_c (0/3072 false pairs) & W1 gap."""
    killers = krw2_inst.killer_instances()
    name88, game88, proto88, f88, g88 = killers[0]
    ctx88 = CompCtx(game88, f88, g88)
    am_full = (1 << len(ctx88.aw)) - 1
    bm_full = (1 << len(ctx88.bw)) - 1

    product_false_leaves = 0
    total_leaves = 0
    sc_same = 0
    sc_other = 0
    w1_sum = 0.0

    def walk(node: KWProtocolNode, am: int, bm: int) -> None:
        nonlocal product_false_leaves, total_leaves, sc_same, sc_other, w1_sum
        if node.kind == "leaf":
            if am == 0 or bm == 0:
                return
            total_leaves += 1
            pos = int(node.output_idx) if node.output_idx is not None else int(str(node.output_label).split("_")[-1])
            blk = pos // ctx88.k
            a_set = set()
            b_set = set()
            pa_w = [0.0] * (ctx88.m + 1)
            pb_w = [0.0] * (ctx88.m + 1)
            na, nb = am.bit_count(), bm.bit_count()
            for ai in iter_indices(am):
                ao = ctx88.a_outer[ai]
                a_set.add(ao)
                pa_w[ao.bit_count()] += 1.0 / na
            for bi in iter_indices(bm):
                bo = ctx88.b_outer[bi]
                b_set.add(bo)
                pb_w[bo.bit_count()] += 1.0 / nb
            has_prod_false = False
            for ao in a_set:
                for i_e in range(ctx88.m):
                    if i_e != blk and ((ao ^ (1 << i_e)) in b_set):
                        has_prod_false = True
                        break
                if has_prod_false:
                    break
            if has_prod_false:
                product_false_leaves += 1
            for r in range(ctx88.m):
                cnt = coupled_count(ctx88, am, bm, r)
                if r == blk:
                    sc_same += cnt
                else:
                    sc_other += cnt
            ca = cb = w1 = 0.0
            for iw in range(ctx88.m):
                ca += pa_w[iw]
                cb += pb_w[iw]
                w1 += abs(ca - cb)
            w1_sum += w1
            return
        for cn, cam, cbm in children(node, am, bm):
            walk(cn, cam, cbm)

    walk(proto88, am_full, bm_full)
    require(sc_other == 0, "Coupled S_c cannot contain false-block pairs at valid KW leaf")
    return {
        "note": "Consistency check: product-edge rectangles hit false blocks in 40/88 leaves; S_c coupling excludes them by definition.",
        "instance": name88,
        "total_leaves": total_leaves,
        "product_false_edge_leaves": product_false_leaves,
        "total_sc_same_pairs": sc_same,
        "total_sc_other_pairs": sc_other,
        "mean_leaf_outer_w1": round(w1_sum / max(1, total_leaves), 6),
    }


def run_gate_a() -> Dict[str, object]:
    t0 = time.time()
    oracle_cache: Dict[str, InnerLeavesOracle] = {}
    inner = krw2_inst.inner_suite()

    # Cross-check InnerLeavesOracle root value against exact solve_exact_demorgan_leaves for all k <= 4
    inner_root_checks: List[Dict[str, object]] = []
    for gname, (g_fn, _) in inner.items():
        if g_fn.n > 4:
            continue
        oc = oracle_cache.setdefault(g_fn.name, InnerLeavesOracle(g_fn))
        oracle_root = oc.leaves(oc.ones_full, oc.zeros_full)
        exact_res = solve_exact_demorgan_leaves(g_fn, max_leaves=18)
        require(exact_res.get("formula") is not None, f"solve_exact_demorgan_leaves failed for {gname}")
        dp_root = exact_res["formula"].leaves()
        require(oracle_root == dp_root, f"{gname}: oracle root {oracle_root} != DP root {dp_root}")
        inner_root_checks.append({"g": gname, "k": g_fn.n, "oracle_root": oracle_root, "dp_root": dp_root})

    suite1: List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]] = list(krw2_inst.killer_instances()) + [
        krw2_inst.canonical_instance(2, "IP_4", inner["IP_4"][0]),
        krw2_inst.xor_flat_instance(2, "IP_4", inner["IP_4"][0], inner["IP_4"][1]),  # type: ignore[arg-type]
        krw2_inst.canonical_instance(2, "Res1_4", inner["Res1_4"][0]),
        krw2_inst.xor_flat_instance(2, "Res1_4", inner["Res1_4"][0], inner["Res1_4"][1]),  # type: ignore[arg-type]
    ] + list(krw2_inst.gadget_suite()[:6])

    suite1_rows = [
        evaluate_protocol_alpha_family(name, game, proto, f, g, oracle_cache)
        for name, game, proto, f, g in suite1
    ]

    suite2 = make_skewed_and_large_instances(oracle_cache)
    suite2_rows = [
        evaluate_protocol_alpha_family(name, game, proto, f, g, oracle_cache)
        for name, game, proto, f, g in suite2
    ]

    all_rows = suite1_rows + suite2_rows

    # 1. alpha = 1.0 (Lambda_lin): 0 violations, <= 1.0 step loss, c0 == 0.0 everywhere -> valid leaf bound
    require(all(r["alpha_1"]["subadd_violations"] == 0 for r in all_rows), "Lambda_lin subadditivity violated")
    require(all(r["alpha_1"]["minimax_c0_bits"] == 0.0 for r in all_rows), "Lambda_lin must have c0 == 0 everywhere")
    require(all(r["alpha_1"]["max_best_child_loss_bits"] <= 1.0001 for r in all_rows), "Lambda_lin step loss must be <= 1.0")
    require(all(r["alpha_1"]["root_bound"] <= r["true_leaves"] + 1e-6 for r in all_rows), "Lambda_lin leaf bound violated")

    # 2. alpha = 0.5 (Lambda_spec): 0 subadd violations, step loss <= 2.0 (depth bound), 88leaf refutes leaf bound!
    require(all(r["alpha_half"]["subadd_violations"] == 0 for r in all_rows), "Lambda_spec subadditivity violated")
    require(all(r["alpha_half"]["max_best_child_loss_bits"] <= 2.0001 for r in all_rows), "Lambda_spec step loss must be <= 2.0")
    p88 = next(r for r in all_rows if r["instance"] == "Parity_3<>Parity_3/88leaf_P5xP4")
    require(p88["alpha_half"]["root_bound"] > p88["true_leaves"], "Expected 88leaf refutation 90 > 88")

    # 3. alpha = 1/3 empirical sweep
    a3_pos = [r for r in all_rows if r["alpha_third"]["minimax_c0_bits"] > 1e-9]
    a3_max_c0 = max(r["alpha_third"]["minimax_c0_bits"] for r in all_rows)
    a3_max_loss = max(r["alpha_third"]["max_best_child_loss_bits"] for r in all_rows)
    require(a3_max_c0 > 0.4 and len(a3_pos) >= 1, "Expected positive alpha=1/3 c0 on pure outer splits")

    anti_false = anti_false_block_88leaf_audit()

    summary = {
        "total_instances": len(all_rows),
        "alpha_1_max_step_loss": max(r["alpha_1"]["max_best_child_loss_bits"] for r in all_rows),
        "alpha_1_max_c0": max(r["alpha_1"]["minimax_c0_bits"] for r in all_rows),
        "alpha_half_max_step_loss": max(r["alpha_half"]["max_best_child_loss_bits"] for r in all_rows),
        "alpha_half_max_c0": max(r["alpha_half"]["minimax_c0_bits"] for r in all_rows),
        "alpha_half_88leaf_refutation": {
            "alpha_half_root_bound": p88["alpha_half"]["root_bound"],
            "true_leaves": p88["true_leaves"],
            "refutes_unconditional_leaf_claim": True,
        },
        "alpha_third_max_step_loss": a3_max_loss,
        "alpha_third_max_c0": a3_max_c0,
        "alpha_third_positive_c0_instances": len(a3_pos),
        "alpha_third_zero_c0_instances": len(all_rows) - len(a3_pos),
        "honest_verdict": "LAMBDA_LIN_UNCONDITIONAL_LEAF_BOUND_AND_LAMBDA_SPEC_88LEAF_REFUTATION",
        "elapsed_sec": round(time.time() - t0, 3),
    }

    report = {
        "gate": "A",
        "summary": summary,
        "inner_oracle_root_checks": inner_root_checks,
        "anti_false_block_88leaf_consistency": anti_false,
        "phase1_and_killers_rows": suite1_rows,
        "skewed_and_large_m_rows": suite2_rows,
    }
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "gate_a_recursive_lambda_spec.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    res = run_gate_a()
    print(json.dumps({
        "gate": res["gate"],
        "summary": res["summary"],
        "inner_root_checks": res["inner_oracle_root_checks"],
        "anti_false_88leaf": res["anti_false_block_88leaf_consistency"],
    }, indent=2))
