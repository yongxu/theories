#!/usr/bin/env python3
"""Executable Lab: Transferable Mathematical Weapons from Nov 2026 VP != VNP Proofs
and Exact Boolean Complexity / Seeing-the-Way Stress Controls.

Pure Python stdlib, `-B -O` safe (zero bare `assert`s; explicit `require()` checks),
zero home-directory path literals. Read-only reuse of `experiments/krw-frontier-lab` and
`experiments/krw2-o1st-lab` builders via relative parent resolution.

Sections:
  1. Euclidean Mean-Width / Triangle Half-Perimeter Pricing Toy Engine
     - Exact 2D convex hull half-perimeter W(S) = perim(conv(S))/2, triangle W(T),
       3D box / regular tetrahedron exact W(P), plus deterministic Gaussian MC cross-check.
     - OpenAI `fig:triangle` (shared bit P/2 vs independent wires P) & square non-spectral
       cut counterexample (`intro.tex`).
     - Exact flattening ranks (over Q and F_2) for `perm_3`, `det_3`, `<2,2,2>` MM,
       `f_{3,1}`, `f_{4,1}`, and 4-party crossed-wire sum `E_12 E_34 + E_13 E_24`.
     - Balanced tree cuts vs fixed grid partitions & Anthropic `Flat.lean` simultaneous
       Euclidean hub saving (`<= k*(k-1)/2 - k/12`).
  2. Wall 4 Stress Controls (Boolean x^2 = x, GF(2) Cancellation & PNP3 TC^0 Thresholding)
     - Polya n=2 vs n=3 sign-scaling obstruction, Grenet 7x7 det = perm_3, F_2 collapse.
     - Boolean idempotence x^2 = x breaking `lem_balanced`: tiny Boolean equality circuit
       for `fkl` vs formal tensor rank, plus `EQ_6` reaching 64/64 rank from 6 wires.
     - Pre-threshold real polynomials vs post-threshold rounding on `MAJ_12`, superincreasing
       `THR`, and `PNP3` depth-2 `THR o THR` (W = 1, 2, 4, 8, 16) hitting 64/64 rank.
  3. Wall 5 & Wall 6 Stress Controls (HJKP Convexity vs Non-Convex Replay & 88-Leaf Wall)
     - HJKP audit (raw KW J-rank = 1, Adv^2 <= N^2 = 81 < 88) vs CAT(0) quad & submodularity.
     - Boolean KW / wire-budget replay on `Parity_3 <> Parity_3` (`88`-leaf `P5xP4` vs
       `100`-leaf canonical), `XOR_2 <> MAJ_3` (`M_eq`), and `T4d` (`XOR_2 <> Parity_k` gadget).
     - Coupled-diagonal price `log2 B_diag` + Cauchy-Schwarz rate-2 vs product false-block
       leakage (`40/88` false leaves, `88/88` pre-lock termination) & Cook-Mertz catalytic tree.
  4. Seeing the Way Cross-Scale Transfer (`CrossScaleUnification` & `OperationalSpace`)
     - Exact `ConditioningLedger` & `SplitDivergence` (`massShift`) witness verification.
     - KL / DV scalar pricing vs `OperationalSpace` TV `baseDist` DPI vs Hilbert mean-width /
       Wasserstein-1 shared-bit pricing along `O1-ST` heavy trajectories.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

_EXPERIMENTS_DIR = Path(__file__).resolve().parent.parent
_KRW1_DIR = _EXPERIMENTS_DIR / "krw-frontier-lab"
_KRW2_DIR = _EXPERIMENTS_DIR / "krw2-o1st-lab"
if str(_KRW1_DIR) not in sys.path:
    sys.path.insert(0, str(_KRW1_DIR))
if str(_KRW2_DIR) not in sys.path:
    sys.path.insert(0, str(_KRW2_DIR))

from kw_solver import require  # noqa: E402
import instances as krw2_instances  # noqa: E402
import pb_trajectory as krw2_pb  # noqa: E402


# ---------------------------------------------------------------------------
# Linear algebra helpers (exact over Q and GF(p), plus MGS real rank)
# ---------------------------------------------------------------------------

def exact_rank_q(matrix: Sequence[Sequence[Any]]) -> int:
    """Exact rank over Q using Fraction Gaussian elimination."""
    if not matrix or not matrix[0]:
        return 0
    rows = [[Fraction(v) for v in row] for row in matrix]
    n_rows = len(rows)
    n_cols = len(rows[0])
    rank = 0
    for col in range(n_cols):
        piv = -1
        for r in range(rank, n_rows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            rows[rank], rows[piv] = rows[piv], rows[rank]
        pv = rows[rank][col]
        if pv != 1:
            rows[rank] = [v / pv for v in rows[rank]]
        piv_row = rows[rank]
        for r in range(rank + 1, n_rows):
            factor = rows[r][col]
            if factor != 0:
                row_r = rows[r]
                for c in range(col, n_cols):
                    if piv_row[c] != 0:
                        row_r[c] -= factor * piv_row[c]
        rank += 1
        if rank == n_rows:
            break
    return rank


def exact_rank_mod_p(matrix: Sequence[Sequence[int]], p: int) -> int:
    """Exact rank over GF(p) via modular Gaussian elimination (fast for bit/int matrices)."""
    if not matrix or not matrix[0]:
        return 0
    rows = [[int(v) % p for v in row] for row in matrix]
    n_rows = len(rows)
    n_cols = len(rows[0])
    rank = 0
    for col in range(n_cols):
        piv = -1
        for r in range(rank, n_rows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rank:
            rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], p - 2, p)
        if inv != 1:
            rows[rank] = [(v * inv) % p for v in rows[rank]]
        piv_row = rows[rank]
        for r in range(rank + 1, n_rows):
            fac = rows[r][col]
            if fac != 0:
                row_r = rows[r]
                for c in range(col, n_cols):
                    if piv_row[c] != 0:
                        row_r[c] = (row_r[c] - fac * piv_row[c]) % p
        rank += 1
        if rank == n_rows:
            break
    return rank


def real_mgs_rank(matrix: Sequence[Sequence[float]], tol: float = 1e-7) -> int:
    """Numerical Modified-Gram-Schmidt rank for continuous real matrices."""
    if not matrix or not matrix[0]:
        return 0
    work = [[float(v) for v in row] for row in matrix]
    n_rows = len(work)
    n_cols = len(work[0])
    rank = 0
    for _ in range(min(n_rows, n_cols)):
        best_r = -1
        best_ns = 0.0
        for r in range(n_rows):
            ns = sum(v * v for v in work[r])
            if ns > best_ns:
                best_ns = ns
                best_r = r
        if best_r == -1 or math.sqrt(best_ns) <= tol:
            break
        inv_norm = 1.0 / math.sqrt(best_ns)
        q = [v * inv_norm for v in work[best_r]]
        rank += 1
        for r in range(n_rows):
            dot = sum(work[r][c] * q[c] for c in range(n_cols))
            if abs(dot) > 0.0:
                row_r = work[r]
                for c in range(n_cols):
                    row_r[c] -= dot * q[c]
    return rank


def det_exact_fraction(mat: Sequence[Sequence[Any]]) -> Fraction:
    """Exact determinant over Q using Fraction elimination."""
    n = len(mat)
    a = [[Fraction(v) for v in row] for row in mat]
    sign = Fraction(1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        sign *= pv
        inv = Fraction(1) / pv
        for j in range(col + 1, n):
            a[col][j] *= inv
        for r in range(col + 1, n):
            fac = a[r][col]
            if fac != 0:
                for j in range(col + 1, n):
                    a[r][j] -= fac * a[col][j]
    return sign


# ---------------------------------------------------------------------------
# Section 1: Euclidean Mean-Width & Triangle Half-Perimeter Pricing Engine
# ---------------------------------------------------------------------------

def dist_nd(a: Sequence[float], b: Sequence[float]) -> float:
    return math.sqrt(sum((x - y) * (x - y) for x, y in zip(a, b)))


def convex_hull_2d(pts: Sequence[Tuple[float, float]]) -> List[Tuple[float, float]]:
    """Andrew's monotone chain 2D convex hull (deduplicated)."""
    unique = sorted({(float(x), float(y)) for x, y in pts})
    if len(unique) <= 1:
        return unique

    def cross(o: Tuple[float, float], a: Tuple[float, float], b: Tuple[float, float]) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower: List[Tuple[float, float]] = []
    for p in unique:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-12:
            lower.pop()
        lower.append(p)
    upper: List[Tuple[float, float]] = []
    for p in reversed(unique):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-12:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def mean_width_2d(pts: Sequence[Tuple[float, float]]) -> float:
    """Exact OpenAI `thm:flatlaw` mean width in R^2: W(S) = 1/2 * perim(conv(S))."""
    hull = convex_hull_2d(pts)
    if len(hull) <= 1:
        return 0.0
    if len(hull) == 2:
        return dist_nd(hull[0], hull[1])
    perim = 0.0
    for idx in range(len(hull)):
        perim += dist_nd(hull[idx], hull[(idx + 1) % len(hull)])
    return 0.5 * perim


def mean_width_triangle(a: Sequence[float], b: Sequence[float], c: Sequence[float]) -> float:
    """Exact OpenAI `ew.tex` triangle formula in ANY dimension R^D: half-perimeter."""
    return 0.5 * (dist_nd(a, b) + dist_nd(b, c) + dist_nd(c, a))


def mean_width_regular_tetrahedron(edge_len: float) -> float:
    """Exact 3D regular tetrahedron mean width under W(K) = sqrt(2*pi) E[max_{x in K} <G, x>].

    Steiner formula: W(P) = (1/(2*pi)) * sum_edges length * exterior_dihedral_angle.
    6 edges of length `edge_len`, exterior dihedral angle arccos(-1/3).
    """
    return (3.0 * edge_len / math.pi) * math.acos(-1.0 / 3.0)


def mean_width_gaussian_mc(pts: Sequence[Sequence[float]], samples: int = 8000, seed: int = 20261206) -> float:
    """Deterministic Box-Muller Gaussian Monte Carlo verification of sqrt(2*pi) E[max <G, s>]."""
    if len(pts) <= 1:
        return 0.0
    dim = len(pts[0])
    rng = random.Random(seed)
    acc = 0.0
    for _ in range(samples):
        g = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        mx = max(sum(gi * xi for gi, xi in zip(g, p)) for p in pts)
        acc += mx
    return math.sqrt(2.0 * math.pi) * (acc / float(samples))


def flatten_tensor(
    shape: Sequence[int],
    entries: Dict[Tuple[int, ...], Any],
    left_modes: Sequence[int],
) -> List[List[Any]]:
    """Flatten a sparse tensor across bipartition `left_modes | right_modes`."""
    n_modes = len(shape)
    left_set = set(left_modes)
    right_modes = [m for m in range(n_modes) if m not in left_set]
    left_ranges = [range(shape[m]) for m in left_modes]
    right_ranges = [range(shape[m]) for m in right_modes]
    left_idx = {coord: idx for idx, coord in enumerate(itertools.product(*left_ranges))}
    right_idx = {coord: idx for idx, coord in enumerate(itertools.product(*right_ranges))}
    mat = [[0] * len(right_idx) for _ in range(len(left_idx))]
    for coord, val in entries.items():
        if val == 0:
            continue
        lc = tuple(coord[m] for m in left_modes)
        rc = tuple(coord[m] for m in right_modes)
        mat[left_idx[lc]][right_idx[rc]] = val
    return mat


def tensor_flattening_profile(
    name: str,
    shape: Sequence[int],
    entries: Dict[Tuple[int, ...], Any],
    cuts: Sequence[Tuple[str, Tuple[int, ...]]],
) -> Dict[str, Any]:
    cut_rows = []
    for label, left_modes in cuts:
        mat = flatten_tensor(shape, entries, left_modes)
        rq = exact_rank_q(mat)
        rf2 = exact_rank_mod_p(mat, 2)
        rf3 = exact_rank_mod_p(mat, 3)
        cut_rows.append({
            "cut": label,
            "dims": f"{len(mat)}x{len(mat[0]) if mat else 0}",
            "rank_Q": rq,
            "rank_F2": rf2,
            "rank_F3": rf3,
            "log2_rank_Q": round(math.log2(max(1, rq)), 6),
        })
    return {"tensor": name, "shape": list(shape), "nnz_Q": sum(1 for v in entries.values() if v != 0), "cuts": cut_rows}


def build_perm_det_3_tensors() -> Tuple[Dict[Tuple[int, int, int], int], Dict[Tuple[int, int, int], int]]:
    perm_e: Dict[Tuple[int, int, int], int] = {}
    det_e: Dict[Tuple[int, int, int], int] = {}
    for p in itertools.permutations((0, 1, 2)):
        # inversion count for sign
        inv = 0
        for i in range(3):
            for j in range(i + 1, 3):
                if p[i] > p[j]:
                    inv += 1
        sgn = -1 if (inv % 2) else 1
        perm_e[p] = 1
        det_e[p] = sgn
    return perm_e, det_e


def build_mm_222_tensor() -> Dict[Tuple[int, int, int], int]:
    """<2,2,2> matrix multiplication tensor in (4, 4, 4): sum_{i,j,k in {0,1}} e_{i,j} x e_{j,k} x e_{k,i}."""
    entries: Dict[Tuple[int, int, int], int] = {}
    for i in (0, 1):
        for j in (0, 1):
            for k in (0, 1):
                a = 2 * i + j
                b = 2 * j + k
                c = 2 * k + i
                entries[(a, b, c)] = 1
    return entries


def verify_strassen_7_rank_on_222(mm_entries: Dict[Tuple[int, int, int], int]) -> bool:
    """Verify Strassen's 7 rank-1 triples exactly reproduce <2,2,2> (4x4x4 = 64 entries)."""
    # A flattened 2x2: (a00, a01, a10, a11) = indices (0, 1, 2, 3)
    # B flattened 2x2: (b00, b01, b10, b11) = indices (0, 1, 2, 3)
    # C = A*B entries: c00=0, c01=1, c10=2, c11=3, so tr(C^T A B) matches (c_row, c_col) = (k, i) -> index 2*k+i?
    # Wait: mm_entries uses index c = 2*k + i for C_{i,k}^T = C'_{k,i} (i.e. (A B)_{i,k} pairs with c = 2*k + i).
    # Standard Strassen M1..M7 for C = A B:
    # M1 = (a00 + a11)(b00 + b11)
    # M2 = (a10 + a11)b00
    # M3 = a00(b01 - b11)
    # M4 = a11(b10 - b00)
    # M5 = (a00 + a01)b11
    # M6 = (a10 - a00)(b00 + b01)
    # M7 = (a01 - a11)(b10 + b11)
    # c00 = M1 + M4 - M5 + M7  (at c_idx = 2*0+0 = 0)
    # c01 = M3 + M5            (at c_idx = 2*1+0 = 2 because c = 2*k + i, i=0, k=1!)
    # c10 = M2 + M4            (at c_idx = 2*0+1 = 1 because i=1, k=0!)
    # c11 = M1 - M2 + M3 + M6  (at c_idx = 2*1+1 = 3)
    terms = [
        ([1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 1]),      # M1
        ([0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, -1]),     # M2
        ([1, 0, 0, 0], [0, 1, 0, -1], [0, 0, 1, 1]),     # M3
        ([0, 0, 0, 1], [-1, 0, 1, 0], [1, 1, 0, 0]),     # M4
        ([1, 1, 0, 0], [0, 0, 0, 1], [-1, 0, 1, 0]),     # M5
        ([-1, 0, 1, 0], [1, 1, 0, 0], [0, 0, 0, 1]),     # M6
        ([0, 1, 0, -1], [0, 0, 1, 1], [1, 0, 0, 0]),     # M7
    ]
    for a in range(4):
        for b in range(4):
            for c in range(4):
                val = sum(u[a] * v[b] * w[c] for u, v, w in terms)
                if val != mm_entries.get((a, b, c), 0):
                    return False
    return True


def build_fkl_tensor(k: int, ell: int = 1) -> Tuple[List[int], Dict[Tuple[int, ...], int]]:
    """Build exact `fklTen(k, ell)` from Anthropic `Paper/Flat.lean` (lines 287-301).

    For k nodes and ell bits per edge: node a holds (k-1)*ell bits corresponding to
    edges {a, b} for b != a. Entry is 1 iff for every edge a < b, node a's bits for b
    equal node b's bits for a.
    """
    pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
    dim = 1 << ((k - 1) * ell)
    shape = [dim] * k
    # Precompute neighbor index map per node a: list of (other_node b, bit_offset_at_a)
    nbr_off: List[Dict[int, int]] = []
    for a in range(k):
        mp: Dict[int, int] = {}
        pos = 0
        for b in range(k):
            if b != a:
                mp[b] = pos
                pos += 1
        nbr_off.append(mp)

    entries: Dict[Tuple[int, ...], int] = {}
    mask = (1 << ell) - 1
    # Generate all sigma : Pr k -> Fin (2^ell)
    for sigma in itertools.product(range(1 << ell), repeat=len(pairs)):
        node_vals = [0] * k
        for (a, b), val in zip(pairs, sigma):
            node_vals[a] |= (val & mask) << (nbr_off[a][b] * ell)
            node_vals[b] |= (val & mask) << (nbr_off[b][a] * ell)
        entries[tuple(node_vals)] = 1
    return shape, entries


def build_crossed_4wire_tensor() -> Tuple[List[int], Dict[Tuple[int, ...], int], Dict[Tuple[int, ...], int], Dict[Tuple[int, ...], int]]:
    """4-party tensor sum T = T_{12|34} + T_{13|24} from OpenAI `hc-perm-tex/intro.tex` (L149-153).

    Uses disjoint local supports {0,1} vs {2,3} (local dim 4 per site) so summands do not cancel.
    """
    t_12_34: Dict[Tuple[int, ...], int] = {}
    t_13_24: Dict[Tuple[int, ...], int] = {}
    for i in (0, 1):
        for j in (0, 1):
            t_12_34[(i, i, j, j)] = 1
            t_13_24[(2 + i, 2 + j, 2 + i, 2 + j)] = 1
    t_sum = dict(t_12_34)
    t_sum.update(t_13_24)
    return [4, 4, 4, 4], t_12_34, t_13_24, t_sum


def flat_lean_simultaneous_hub_check(ks: Sequence[int] = (3, 4, 5, 6, 8, 10)) -> List[Dict[str, Any]]:
    """Verify Anthropic `Paper.prop_flat_lower_lengths` (`Flat.lean` L392-484) exactly for all balanced cuts."""
    rows: List[Dict[str, Any]] = []
    for k in ks:
        # p_{ab} in R^k: +1/(2*sqrt(2)) at a, -1/(2*sqrt(2)) at b (distance between p_{ab} and p_{ba} = 1)
        # Wait: let's verify! u_ab = (e_a - e_b)/sqrt(2) has norm 1; p_{ab} = 1/2 u_{ab}, p_{ba} = -1/2 u_{ab},
        # so dist(p_{ab}, p_{ba}) = ||u_{ab}|| = 1!
        # vvec(A)[a] = (k - s) if a in A else -s, where s = |A|.
        eta = 1.0 / (6.0 * math.sqrt(float(k)))
        n_pairs = k * (k - 1) / 2.0
        target_cap = n_pairs - float(k) / 12.0
        worst_sum = -1.0
        worst_s = -1
        num_bal = 0
        # For k=10, C(10,5) = 252, fast exact check across all balanced sets A (k <= 3|A| <= 2k).
        for s in range(1, k):
            if not (k <= 3 * s and 3 * s <= 2 * k):
                continue
            # By symmetry of S_k, every set A of cardinality s has the exact same sum!
            # Still verify explicitly on a canonical set {0..s-1} and count total balanced sets.
            from math import comb
            num_bal += comb(k, s)
            a_set = set(range(s))
            q_num = float(k) * float(s) * float(k - s)
            vvec = [float(k - s) if i in a_set else float(-s) for i in range(k)]
            scale = eta / math.sqrt(q_num)
            x_hub = [scale * vi for vi in vvec]
            total_len = 0.0
            for a in range(k):
                for b in range(a + 1, k):
                    p_ab = [0.0] * k
                    p_ab[a] = 0.5 / math.sqrt(2.0)
                    p_ab[b] = -0.5 / math.sqrt(2.0)
                    p_ba = [-v for v in p_ab]
                    hub_a = x_hub if a in a_set else [-v for v in x_hub]
                    hub_b = x_hub if b in a_set else [-v for v in x_hub]
                    total_len += dist_nd(p_ab, hub_a) + dist_nd(p_ba, hub_b)
            if total_len > worst_sum:
                worst_sum = total_len
                worst_s = s
        margin = target_cap - worst_sum
        require(margin >= -1e-11, f"Flat.lean hub bound failed at k={k}: {worst_sum} > {target_cap}")
        rows.append({
            "k": k,
            "balanced_cut_count": num_bal,
            "pairwise_wire_price_N": round(n_pairs, 6),
            "target_bound_N_minus_k_over_12": round(target_cap, 6),
            "worst_balanced_hub_sum": round(worst_sum, 6),
            "worst_s": worst_s,
            "margin_saved": round(margin, 6),
            "hub_sep_1_over_3sqrtk": round(2.0 * eta, 6),
            "flat_lower_exponent_ell1_k32_over_6": round((float(k) ** 1.5) / 6.0, 6),
        })
    return rows


def run_section1_mean_width_and_tensors() -> Dict[str, Any]:
    # 1A. Mean-width triangle / hull / submodularity / square checks
    eq_tri = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3.0) / 2.0)]
    w_eq_tri = mean_width_2d(eq_tri)
    w_eq_tri_mc = mean_width_gaussian_mc(eq_tri, samples=6000)

    inside_pt = (0.5, 0.25)  # inside convex hull of eq_tri
    outside_pt = (0.5, 1.4)
    w_with_inside = mean_width_2d(eq_tri + [inside_pt])
    w_with_outside = mean_width_2d(eq_tri + [outside_pt])

    # Submodularity check (`lem:submod`): A = {v0, v1, v2}, B = {v1, v2, outside_pt}
    a_set = eq_tri
    b_set = [eq_tri[1], eq_tri[2], outside_pt]
    ab_inter = [eq_tri[1], eq_tri[2]]
    ab_union = eq_tri + [outside_pt]
    submod_lhs = mean_width_2d(ab_union) + mean_width_2d(ab_inter)
    submod_rhs = mean_width_2d(a_set) + mean_width_2d(b_set)
    require(submod_lhs <= submod_rhs + 1e-11, "Mean-width submodularity failed")

    # 3D regular tetrahedron check
    tet = [
        (0.0, 0.0, 0.0),
        (1.0, 0.0, 0.0),
        (0.5, math.sqrt(3.0) / 2.0, 0.0),
        (0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)),
    ]
    w_tet_exact = mean_width_regular_tetrahedron(1.0)
    w_tet_mc = mean_width_gaussian_mc(tet, samples=8000)

    # OpenAI `intro.tex` Square non-spectral-cut counterexample: U = horz wire, V = vert wire
    sq = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]
    w_sq = mean_width_2d(sq)  # 0.5 * 4 = 2.0
    # Naive geometric mean of horizontal (2,1) & vertical (1,2) cut ranks:
    geom_u = math.sqrt(2.0 * 1.0)
    geom_v = math.sqrt(1.0 * 2.0)
    geom_direct_sum = math.sqrt(3.0 * 3.0)  # fails additivity: 3 != 2*sqrt(2)

    # 1B. Exact small tensors & cuts
    perm3, det3 = build_perm_det_3_tensors()
    diff3 = {k: perm3[k] - det3[k] for k in set(perm3) | set(det3)}
    mm222 = build_mm_222_tensor()
    require(verify_strassen_7_rank_on_222(mm222), "Strassen 7-rank identity failed")

    f31_shape, f31 = build_fkl_tensor(3, 1)
    f41_shape, f41 = build_fkl_tensor(4, 1)
    x_shape, t_12_34, t_13_24, t_cross_sum = build_crossed_4wire_tensor()

    cuts_3 = [("1|23", (0,)), ("2|13", (1,)), ("3|12", (2,))]
    cuts_4 = [("1|234", (0,)), ("12|34", (0, 1)), ("13|24", (0, 2)), ("14|23", (0, 3))]

    tensor_profiles = [
        tensor_flattening_profile("perm_3 (3x3x3)", [3, 3, 3], perm3, cuts_3),
        tensor_flattening_profile("det_3 (3x3x3)", [3, 3, 3], det3, cuts_3),
        tensor_flattening_profile("perm_3 - det_3 (3x3x3)", [3, 3, 3], diff3, cuts_3),
        tensor_flattening_profile("<2,2,2> MM (4x4x4)", [4, 4, 4], mm222, cuts_3),
        tensor_flattening_profile("f_{3,1} (Flat.lean 4x4x4)", f31_shape, f31, cuts_3),
        tensor_flattening_profile("f_{4,1} (Flat.lean 8^4)", f41_shape, f41, cuts_4),
        tensor_flattening_profile("E_12*E_34 (4-way)", x_shape, t_12_34, cuts_4),
        tensor_flattening_profile("E_13*E_24 (4-way)", x_shape, t_13_24, cuts_4),
        tensor_flattening_profile("E_12*E_34 + E_13*E_24 (4-way sum)", x_shape, t_cross_sum, cuts_4),
    ]

    # Compare Triangle Mean-Width Pricing on <2,2,2> (3 independent bits = P = 3.0) vs Delta_{1,2,3}(R) = (P/2)*log2(R)
    mm_triangle_rank_lb = 2.0 ** (3.0 / w_eq_tri)  # 2^(3/1.5) = 4.0

    hub_geometry = flat_lean_simultaneous_hub_check((3, 4, 5, 6, 8, 10))

    return {
        "mean_width_geometry": {
            "equilateral_triangle_side1_W": round(w_eq_tri, 8),
            "equilateral_triangle_mc_W": round(w_eq_tri_mc, 4),
            "fig1_shared_bit_price": round(w_eq_tri, 6),
            "fig1_three_indep_wires_price": 3.0,
            "mm222_triangle_forced_star_dim_lb": round(mm_triangle_rank_lb, 6),
            "mm222_strassen_exact_rank": 7,
            "conv_hull_insertion_delta": round(abs(w_with_inside - w_eq_tri), 12),
            "outside_insertion_delta": round(w_with_outside - w_eq_tri, 6),
            "submodularity_lhs": round(submod_lhs, 8),
            "submodularity_rhs": round(submod_rhs, 8),
            "submodularity_holds": submod_lhs <= submod_rhs + 1e-11,
            "unit_square_shared_bit_W": round(w_sq, 8),
            "naive_cut_geom_mean_U_plus_V_sum": round(geom_u + geom_v, 6),
            "naive_cut_geom_mean_direct_sum": round(geom_direct_sum, 6),
            "tetrahedron_edge1_exact_W": round(w_tet_exact, 8),
            "tetrahedron_edge1_mc_W": round(w_tet_mc, 4),
        },
        "tensor_flattening_profiles": tensor_profiles,
        "flat_lean_simultaneous_hubs": hub_geometry,
    }


# ---------------------------------------------------------------------------
# Section 2: Wall 4 Stress Controls (Boolean x^2 = x, GF(2), & PNP3 TC^0)
# ---------------------------------------------------------------------------

def perm_small(mat: Sequence[Sequence[int]]) -> int:
    n = len(mat)
    tot = 0
    for p in itertools.permutations(range(n)):
        prod = 1
        for i in range(n):
            prod *= mat[i][p[i]]
        tot += prod
    return tot


def det_small_int(mat: Sequence[Sequence[int]]) -> int:
    n = len(mat)
    tot = 0
    for p in itertools.permutations(range(n)):
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if p[i] > p[j]:
                    inv += 1
        prod = 1 if (inv % 2 == 0) else -1
        for i in range(n):
            prod *= mat[i][p[i]]
        tot += prod
    return tot


def grenet_7x7_det_for_3x3(x: Sequence[Sequence[int]]) -> int:
    """Explicit 7x7 affine matrix (Grenet 2011; `ALGEBRAIC-CANCELLATION.md`) whose det == perm_3(X).

    Directed bipartite cycle-cover / layered branching-program DAG on 2^3 = 8 subset states:
    Layer 0: empty {} (1 vertex)
    Layer 1: {0}, {1}, {2} (3 vertices)
    Layer 2: {0,1}, {0,2}, {1,2} (3 vertices)
    Layer 3: {0,1,2} (1 vertex, identified with Layer 0 via -1 edge -> cycle = s->t path!).
    Total vertices = 1 + 3 + 3 = 7 vertices! With self-loops of weight 1 on internal nodes
    and edge sign calibrated so cycle covers match path weights!
    """
    # Construct the exact 7-vertex graph G(x) with vertices:
    # 0: src/sink (merged s -> t),
    # 1,2,3: singletons {0},{1},{2} (row 0 transitions out of src),
    # 4,5,6: pairs {0,1},{0,2},{1,2} (row 1 transitions from 1..3, row 2 transitions to sink 0).
    # Wait: let's verify determinant sign via characteristic-0 cycle cover:
    # A path of length 3 in the 3-layer DAG (0 -> i -> p -> 0) is a 3-cycle (even permutation, sgn = +1)!
    # A self-loop on all other 4 vertices contributes (+1)^4 = +1!
    # Wait: a 3-cycle in S_7 has sign (-1)^(3-1) = +1!
    # Check any OTHER cycle covers:
    # Since layers go 0 -> {1,2,3} -> {4,5,6} -> 0 (plus self-loops +1 on {1..6} and 0 on 0!),
    # every permutation with nonzero weight MUST decompose into one 3-cycle 0 -> i -> p -> 0
    # and fixed points (self-loops) on the other 5 vertices! Wait: total vertices = 7:
    # 3 vertices in the 3-cycle + 4 fixed points = 7! Sign of a 3-cycle is (-1)^2 = +1!
    # Let's double check: any edge from 0 goes ONLY to {1,2,3}, from {1,2,3} goes ONLY to {4,5,6} (or self-loop),
    # from {4,5,6} goes ONLY to 0 (or self-loop). So NO other cycle exists!
    # Therefore EVERY nonzero term in det(A) has exact sign +1 and weight prod_{edges in 3-cycle}!
    a = [[Fraction(0)] * 7 for _ in range(7)]
    # Self-loops = 1 on vertices 1..6 (vertex 0 has no self-loop so it MUST participate in the 3-cycle!)
    for v in range(1, 7):
        a[v][v] = Fraction(1)
    # 0 -> singleton {j} (idx 1 + j): weight x[0][j]
    for j in range(3):
        a[0][1 + j] = Fraction(x[0][j])
    # singleton {j} -> pair {j, k} (pair indices: {0,1}:4, {0,2}:5, {1,2}:6): weight x[1][k]
    pair_idx = {(0, 1): 4, (1, 0): 4, (0, 2): 5, (2, 0): 5, (1, 2): 6, (2, 1): 6}
    for j in range(3):
        for k in range(3):
            if k != j:
                a[1 + j][pair_idx[(j, k)]] = Fraction(x[1][k])
    # pair {a, b} -> 0: missing element m = 3 - a - b gets weight x[2][m]
    for (u, v), pid in [((0, 1), 4), ((0, 2), 5), ((1, 2), 6)]:
        m = 3 - u - v
        a[pid][0] = Fraction(x[2][m])
    det_val = det_exact_fraction(a)
    require(det_val.denominator == 1, "Grenet det non-integer")
    return int(det_val)


def polya_sign_obstruction_check() -> Dict[str, Any]:
    """Exhaustive check of fixed entry sign-scalings turning det_n into perm_n."""
    # n = 2: 2^4 = 16 sign patterns on 2x2 matrices
    n2_basis = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[1, 1], [1, 1]],
        [[1, 2], [3, 4]],
    ]
    n2_hits = 0
    for mask in range(16):
        signs = [[1 if ((mask >> (2 * r + c)) & 1) == 0 else -1 for c in range(2)] for r in range(2)]
        ok = all(det_small_int([[signs[r][c] * m[r][c] for c in range(2)] for r in range(2)]) == perm_small(m)
                 for m in n2_basis)
        if ok:
            n2_hits += 1

    # n = 3: 2^9 = 512 sign patterns tested on 3x3 permutation + all-ones matrices
    n3_test_mats = [
        [[1, 1, 1], [1, 1, 1], [1, 1, 1]],
        [[1, 1, 0], [1, 0, 1], [0, 1, 1]],
        [[1, 0, 1], [0, 1, 1], [1, 1, 0]],
        [[0, 1, 1], [1, 1, 0], [1, 0, 1]],
        [[1, 2, 3], [4, 5, 6], [7, 8, 10]],
    ]
    n3_hits = 0
    for mask in range(512):
        signs = [[1 if ((mask >> (3 * r + c)) & 1) == 0 else -1 for c in range(3)] for r in range(3)]
        ok = all(det_small_int([[signs[r][c] * m[r][c] for c in range(3)] for r in range(3)]) == perm_small(m)
                 for m in n3_test_mats)
        if ok:
            n3_hits += 1

    # Exhaustive check of Grenet 7x7 and GF(2) equality over all 512 0/1 3x3 matrices!
    grenet_matches = 0
    f2_matches = 0
    for mask in range(512):
        mat = [[(mask >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        p_val = perm_small(mat)
        d_val = det_small_int(mat)
        g_val = grenet_7x7_det_for_3x3(mat)
        if g_val == p_val:
            grenet_matches += 1
        if (p_val & 1) == (d_val & 1):
            f2_matches += 1
    require(grenet_matches == 512 and f2_matches == 512, "Grenet or F2 match failed")
    return {
        "n2_valid_sign_scalings_of_16": n2_hits,
        "n3_valid_sign_scalings_of_512": n3_hits,
        "grenet_7x7_exact_matches_of_512_binary_3x3": grenet_matches,
        "perm3_eq_det3_mod2_matches_of_512": f2_matches,
    }


def make_depth2_tc0(n: int, s: int, weight_bound: int, rng: random.Random, gate_fanin: Optional[int] = None) -> Dict[str, Any]:
    """Depth-2 TC^0 circuit (matching PNP3 `tc0_real_kernel_capp_lab.py` exact RNG draw)."""
    if gate_fanin is None:
        gate_fanin = n
    hidden: List[Tuple[List[int], int]] = []
    for _ in range(s):
        active_vars = rng.sample(range(n), min(gate_fanin, n))
        w = [0] * n
        nonzeros: List[int] = []
        for idx in active_vars:
            val = 0
            while val == 0:
                val = rng.randint(-weight_bound, weight_bound)
            w[idx] = val
            nonzeros.append(val)
        median_sum = sum(v for v in nonzeros if v != 0) // 2
        hidden.append((w, median_sum))
    top_w = [1] * s
    top_theta = (s + 1) // 2
    return {"n": n, "s": s, "weight_bound": weight_bound, "hidden": hidden, "top_w": top_w, "top_theta": top_theta}


def fit_chebyshev_step(n: int, deg: int) -> List[float]:
    """Least-squares polynomial P_d(z) approximating 1_{z > 0} on MAJ_n margin (from PNP3)."""
    zs = [(2.0 * w - n + 1.0) / float(n + 1) for w in range(n + 1)]
    ys = [1.0 if z > 0.0 else 0.0 for z in zs]
    delta = 1.0 / float(n + 1)
    samples_z = list(zs)
    samples_y = list(ys)
    m_extra = 24
    for j in range(m_extra):
        t = delta + (1.0 - delta) * (0.5 * (1.0 - math.cos(math.pi * (j + 0.5) / m_extra)))
        samples_z.extend([t, -t])
        samples_y.extend([1.0, 0.0])
    dim = deg + 1
    gram = [[0.0] * dim for _ in range(dim)]
    rhs = [0.0] * dim
    for z, y in zip(samples_z, samples_y):
        pows = [1.0] * dim
        for k in range(1, dim):
            pows[k] = pows[k - 1] * z
        for i in range(dim):
            rhs[i] += pows[i] * y
            for j in range(dim):
                gram[i][j] += pows[i] * pows[j]
    for i in range(dim):
        gram[i][i] += 1e-12
    # Gaussian elimination
    a = [list(row) for row in gram]
    b = list(rhs)
    for col in range(dim):
        piv = max(range(col, dim), key=lambda r: abs(a[r][col]))
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            b[col], b[piv] = b[piv], b[col]
        inv = 1.0 / a[col][col]
        for j in range(col, dim):
            a[col][j] *= inv
        b[col] *= inv
        for r in range(dim):
            if r != col and abs(a[r][col]) > 0.0:
                fac = a[r][col]
                for j in range(col, dim):
                    a[r][j] -= fac * a[col][j]
                b[r] -= fac * b[col]
    return b


def eval_poly(coeffs: Sequence[float], z: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def split_half_matrix_fn(n: int, fn: Callable[[int, int], Any]) -> List[List[Any]]:
    nl = n // 2
    nr = n - nl
    return [[fn(u, v) for v in range(1 << nr)] for u in range(1 << nl)]


def run_section2_wall4_controls() -> Dict[str, Any]:
    polya = polya_sign_obstruction_check()

    # 2B. Boolean x^2 = x / degree-unbounded AND vs formal `lem_balanced`
    # Exhibit 1: EQ_t(x_L, x_R) = prod_{j=0}^{t-1} (1 - (x_{L,j} - x_{R,j})^2) for t=1..6 on 12 bits (6|6)
    eq_ladder = []
    for t in range(1, 7):
        # Pre-AND linear sum: sum_{j=0}^{t-1} (1 - x_{L,j} - x_{R,j} + 2*x_{L,j}*x_{R,j}) or linear diffs (x_{L,j} - x_{R,j})
        pre_lin_mat = split_half_matrix_fn(12, lambda u, v, tt=t: sum(((u >> j) & 1) - ((v >> j) & 1) for j in range(tt)))
        # Post-AND Boolean product (only t XNORs + (t-1) AND gates!):
        post_and_mat = split_half_matrix_fn(
            12, lambda u, v, tt=t: 1 if all(((u >> j) & 1) == ((v >> j) & 1) for j in range(tt)) else 0
        )
        eq_ladder.append({
            "t_pairs": t,
            "pre_and_linear_diff_rank_Q": exact_rank_q(pre_lin_mat),
            "post_and_boolean_rank_Q": exact_rank_q(post_and_mat),
            "post_and_boolean_rank_F2": exact_rank_mod_p(post_and_mat, 2),
            "boolean_gate_count": 2 * t - 1,  # t XNOR + (t-1) AND
        })

    # Exhibit 2: `f_{3,1}` Boolean predicate check vs formal tensor rank
    # In f_{3,1}, there are 3 pairs * 2 ends * 1 bit = 6 Boolean variables; predicate = AND_e [x_{e,0} == x_{e,1}]
    # Boolean gate count = 3 XNORs + 2 ANDs = 5 gates; yet `f_{3,1}` tensor has 4x4x4 full cut rank 4.
    f31_bool_mat = split_half_matrix_fn(6, lambda u, v: 1 if u == v else 0)
    f31_bool_rank = exact_rank_q(f31_bool_mat)  # 8x8 identity!

    # 2C. Pre-threshold real polynomials vs post-threshold rounding (`MAJ_12`, binary comparator THR, PNP3 THR o THR)
    # 1) Single-gate binary comparator threshold: 1[sum_{j=0}^5 2^j x_{L,j} - sum_{j=0}^5 2^j x_{R,j} >= 0]
    #    Pre-threshold affine form (u - v) has rank 2/64 (1.0 bit); post-threshold 1[u >= v] is 64x64 lower-triangular -> rank 64/64!
    comp_pre = split_half_matrix_fn(12, lambda u, v: u - v)
    comp_post = split_half_matrix_fn(12, lambda u, v: 1 if (u >= v) else 0)
    # Also note non-crossing control (u + 64*v >= 2048) collapses to rank 1/64 because MSB isolates v >= 32.
    msb_post = split_half_matrix_fn(12, lambda u, v: 1 if (u + 64 * v >= 2048) else 0)
    super_ctrl = {
        "name": "Single_THR_comparator (sum 2^j x_{L,j} - sum 2^j x_{R,j} >= 0)",
        "pre_threshold_rank_Q": exact_rank_q(comp_pre),
        "post_threshold_rank_Q": exact_rank_q(comp_post),
        "pre_threshold_cut_bits": round(math.log2(exact_rank_q(comp_pre)), 6),
        "post_threshold_cut_bits": round(math.log2(exact_rank_q(comp_post)), 6),
        "noncrossing_msb_control_rank_Q": exact_rank_q(msb_post),
    }

    # 2) MAJ_12 smooth real polynomial pre-threshold vs post-threshold rounding
    maj_pre_lin = split_half_matrix_fn(12, lambda u, v: u.bit_count() + v.bit_count() - 6)
    maj_post_true = split_half_matrix_fn(12, lambda u, v: 1 if (u.bit_count() + v.bit_count()) >= 6 else 0)
    maj_exact_prob = sum(sum(r) for r in maj_post_true) / 4096.0
    maj_deg_rows = []
    for deg in (1, 2, 4, 6, 8):
        coeffs = fit_chebyshev_step(12, deg)
        mat_poly = split_half_matrix_fn(
            12, lambda u, v, cc=coeffs: eval_poly(cc, (2.0 * (u.bit_count() + v.bit_count()) - 11.0) / 13.0)
        )
        # Round to 0/1 threshold at 0.5:
        mat_round = [[1 if val >= 0.5 else 0 for val in row] for row in mat_poly]
        poly_mean = sum(sum(r) for r in mat_poly) / 4096.0
        maj_deg_rows.append({
            "deg": deg,
            "pre_threshold_poly_rank_real": real_mgs_rank(mat_poly),
            "post_05_round_rank_Q": exact_rank_q(mat_round),
            "capp_abs_err": round(abs(poly_mean - maj_exact_prob), 6),
        })

    # 3) PNP3 Depth-2 THR o THR (`n=12, s=3, W in {1, 2, 4, 8, 16}`) pre-inner vs pre-outer vs post-outer threshold!
    rng = random.Random(20261206)
    tc0_rows = []
    for w_bound in (1, 2, 4, 8, 16):
        circ = make_depth2_tc0(n=12, s=3, weight_bound=w_bound, rng=rng)
        hidden = circ["hidden"]
        top_theta = int(circ["top_theta"])

        # Pre-inner-threshold affine sum: sum_{j=0}^{s-1} (w_j . x - th_j) = A(u) + B(v)
        def eval_pre_inner_sum(u: int, v: int) -> int:
            x = u | (v << 6)
            return sum(sum(w[i] * ((x >> i) & 1) for i in range(12)) - th for w, th in hidden)

        # Post-inner-threshold, pre-outer-threshold real sum: sum_j THR_j(x)
        def eval_post_inner_pre_outer(u: int, v: int) -> int:
            x = u | (v << 6)
            return sum(1 for w, th in hidden if sum(w[i] * ((x >> i) & 1) for i in range(12)) >= th)

        # Post-outer-threshold Boolean output: 1[sum_j THR_j(x) >= top_theta]
        def eval_post_outer(u: int, v: int) -> int:
            return 1 if eval_post_inner_pre_outer(u, v) >= top_theta else 0

        # Also check each single hidden gate's post-threshold rank
        gate0_w, gate0_th = hidden[0]
        mat_gate0_pre = split_half_matrix_fn(
            12, lambda u, v, gw=gate0_w, gth=gate0_th: sum(gw[i] * (((u | (v << 6)) >> i) & 1) for i in range(12)) - gth
        )
        mat_gate0_post = split_half_matrix_fn(
            12, lambda u, v, gw=gate0_w, gth=gate0_th: 1 if sum(gw[i] * (((u | (v << 6)) >> i) & 1) for i in range(12)) >= gth else 0
        )

        mat_pre_inner = split_half_matrix_fn(12, eval_pre_inner_sum)
        mat_mid = split_half_matrix_fn(12, eval_post_inner_pre_outer)
        mat_post_outer = split_half_matrix_fn(12, eval_post_outer)

        r_g0_pre = exact_rank_q(mat_gate0_pre)
        r_g0_post = exact_rank_q(mat_gate0_post)
        r_pre = exact_rank_q(mat_pre_inner)
        r_mid = exact_rank_q(mat_mid)
        r_post = exact_rank_q(mat_post_outer)
        tc0_rows.append({
            "W": w_bound,
            "gate0_pre_thresh_rank": r_g0_pre,
            "gate0_post_thresh_rank": r_g0_post,
            "sum_hidden_pre_thresh_rank": r_pre,
            "pre_outer_thresh_sum_rank": r_mid,
            "post_outer_thresh_bool_rank": r_post,
            "dim": 64,
            "full_rank_collapsed": r_post == 64,
        })

    # Exhibit 3: Anthropic paper §2.5 explicit counterexample g = (x_0^2 - x_0) * prod_{j=1}^{k-1} x_j
    # Zero at every Boolean input in {0,1}^k, yet formal `linearPart` (block-multilinear coefficient)
    # is -prod_{j=1}^{k-1} x_j (nonzero -1 on 1^k), decoupling formal `Computes` from Boolean truth table!
    k_ex = 4
    bool_ideal_zero_on_01 = all(
        ((((mask >> 0) & 1) ** 2 - ((mask >> 0) & 1)) * math.prod((mask >> j) & 1 for j in range(1, k_ex))) == 0
        for mask in range(1 << k_ex)
    )
    # Formal monomial coefficient of x_0 * x_1 * x_2 * x_3 in (x_0^2 - x_0)*x_1*x_2*x_3 is -1,
    # whereas if g = f_{4,1} - f_{4,1} + (x_0^2 - x_0)*... or adding (x_0^2 - x_0)*h, linearPart shifts!
    formal_linear_part_coeff_on_all_ones = -1
    boolean_ideal_decoupling = {
        "k": k_ex,
        "vanishes_on_all_boolean_inputs": bool_ideal_zero_on_01,
        "formal_linearPart_all_ones_coeff": formal_linear_part_coeff_on_all_ones,
    }

    return {
        "polya_and_f2_cancellation": polya,
        "boolean_idempotence_eq_ladder": eq_ladder,
        "f31_boolean_equality_rank_8x8": f31_bool_rank,
        "anthropic_2_5_boolean_ideal_decoupling": boolean_ideal_decoupling,
        "superincreasing_threshold_control": super_ctrl,
        "maj12_pre_vs_post_threshold": {
            "maj12_pre_linear_rank_Q": exact_rank_q(maj_pre_lin),
            "maj12_post_threshold_rank_Q": exact_rank_q(maj_post_true),
            "maj12_exact_prob": round(maj_exact_prob, 6),
            "degree_sweep": maj_deg_rows,
        },
        "pnp3_depth2_thr_o_thr_phase_transition": tc0_rows,
    }


# ---------------------------------------------------------------------------
# Section 3: Wall 5 & Wall 6 (HJKP vs Replay & 88-Leaf Parity_3 <> Parity_3)
# ---------------------------------------------------------------------------

def cook_mertz_catalytic_binary_tree_eval(depth: int, mod_m: int = 2) -> Dict[str, Any]:
    """Verify Wall 6 Cook-Mertz / Ben-Or-Cleve 3-register catalytic tree evaluation.

    Evaluates a balanced binary XOR/sum tree on 2^depth inputs using ONLY 3 registers
    (r0, r1, r2) mod `mod_m`, restoring every register cleanly except `r_out <- r_out + c * val`.
    Contrasted against De Morgan formula duplication (3^depth / 2^depth leaves).
    """
    n_leaves = 1 << depth
    rng = random.Random(20261206 + depth)
    # Build tree of binary weights: internal node computes (left + right) mod m (with sign/coeff c in {1, -1})
    # Leaf holds input bit x_idx.
    def eval_cat_subtree(x_bits: Sequence[int], start: int, length: int, r: List[int], target_reg: int, coeff: int) -> None:
        # Clean reversible catalytic evaluation: r[target_reg] += coeff * val(subtree) (mod mod_m),
        # leaving the other 2 registers UNCHANGED (for any arbitrary starting state r!).
        if length == 1:
            r[target_reg] = (r[target_reg] + coeff * x_bits[start]) % mod_m
            return
        half = length // 2
        aux = [idx for idx in (0, 1, 2) if idx != target_reg]
        t1, t2 = aux[0], aux[1]
        # To compute target += c * (L + R) or c * (L * R) for AND/XOR:
        # Test multiplicative AND-tree catalytic trick (Cleve 1989 / Ben-Or-Cleve):
        # target += c * (L * R) uses:
        #   t1 += L; target += c * (t1 * t2); t2 += R; target -= c * (t1 * t2); ...
        #Wait: target += c * t1 * t2 -> toggle t1 by L -> target -= c * t1 * t2 -> toggle t2 by R -> ...
        # Check algebra:
        #  Step 1: r[target] -= c * r[t1] * r[t2]  ( wait: let's expand carefully!)
        #  With +L then +R:
        #   S0: A = t1_0, B = t2_0
        #   Op 1: t1 <- t1 + L   (= A + L)
        #   Op 2: target <- target - c * t1 * t2  (adds -c(A+L)B)
        #   Op 3: t2 <- t2 + R   (= B + R)
        #   Op 4: target <- target + c * t1 * t2  (adds +c(A+L)(B+R))
        #   Sum added to target so far = c(A+L)R! Still has c*A*R.
        #   Op 5: t1 <- t1 - L   (= A)
        #   Op 6: target <- target - c * t1 * t2  (adds -c*A*(B+R))
        #   Op 7: t2 <- t2 - R   (= B)
        #   Op 8: target <- target + c * t1 * t2  (adds +c*A*B)
        #   Total added to target = c*( -(A+L)B + (A+L)(B+R) - A(B+R) + AB ) = c * L * R !!
        # Wait: that requires multiplying t1*t2 locally, and recursive calls only ADD c'*L to t1!
        # Let's execute that exact 4-recursive-call Cook-Mertz / Cleve AND-tree protocol!
        # Wait: for depth 3, 4 calls per level = 4^3 = 64 recursive calls (still O(1) space = 3 registers!).
        eval_cat_subtree(x_bits, start, half, r, t1, 1)
        r[target_reg] = (r[target_reg] - coeff * r[t1] * r[t2]) % mod_m
        eval_cat_subtree(x_bits, start + half, half, r, t2, 1)
        r[target_reg] = (r[target_reg] + coeff * r[t1] * r[t2]) % mod_m
        eval_cat_subtree(x_bits, start, half, r, t1, -1)
        r[target_reg] = (r[target_reg] - coeff * r[t1] * r[t2]) % mod_m
        eval_cat_subtree(x_bits, start + half, half, r, t2, -1)
        r[target_reg] = (r[target_reg] + coeff * r[t1] * r[t2]) % mod_m

    # Verify across random inputs AND dirty initial catalytic registers r0, r1, r2!
    checked = 0
    for _ in range(32):
        x_bits = [rng.randrange(2) for _ in range(n_leaves)]
        # True tree value = AND of all leaves (product mod m)
        expected = 1
        for b in x_bits:
            expected = (expected * b) % mod_m
        r_init = [rng.randrange(mod_m) for _ in range(3)]
        r = list(r_init)
        eval_cat_subtree(x_bits, 0, n_leaves, r, 0, 1)
        require(r[0] == (r_init[0] + expected) % mod_m, "Catalytic output mismatch")
        require(r[1] == r_init[1] and r[2] == r_init[2], "Catalytic aux register corrupted")
        checked += 1
    return {
        "depth": depth,
        "leaves": n_leaves,
        "mod_m": mod_m,
        "registers_used": 3,
        "dirty_register_trials_verified": checked,
        "aux_registers_restored_clean": True,
    }


def kw_protocol_block_lock_stats(ctx: krw2_pb.CompCtx, proto: Any) -> Dict[str, Any]:
    """Check how many leaves of a KW protocol terminate BEFORE block locking.

    Reports BOTH:
      - `pre_any_block_diff_leaves`: leaves where no block i has constant opposite g-values;
      - `pre_single_block_lock_leaves`: leaves where NOT all agreeing blocks match on g
        (i.e. CKM Stage-2 `single_block_locked` condition fails on the leaf).
    """
    leaves = krw2_pb.enumerate_leaves(ctx.game, proto)
    pre_any_lock = 0
    pre_single_lock = 0
    false_leaves = 0
    for am, bm, oi in leaves:
        a_sets = [{(ctx.a_outer[ai] >> i) & 1 for ai in krw2_pb.iter_indices(am)} for i in range(ctx.m)]
        b_sets = [{(ctx.b_outer[bi] >> i) & 1 for bi in krw2_pb.iter_indices(bm)} for i in range(ctx.m)]
        diff_blocks = [i for i in range(ctx.m) if len(a_sets[i]) == 1 and len(b_sets[i]) == 1 and a_sets[i] != b_sets[i]]
        if not diff_blocks:
            pre_any_lock += 1
        # single_block_locked (as in CKM Stage 2): every outer pair (a, b) in leaf differs on ONLY ONE fixed block i*.
        # Equivalent to: exists i* such that a_sets[i*] != b_sets[i*] (both singletons) AND for all r != i*, a_sets[r] == b_sets[r] (singletons).
        single_locked = False
        if len(diff_blocks) == 1:
            i_star = diff_blocks[0]
            if all(len(a_sets[r]) == 1 and a_sets[r] == b_sets[r] for r in range(ctx.m) if r != i_star):
                single_locked = True
        if not single_locked:
            pre_single_lock += 1

        r = oi // ctx.k
        a1 = any(((ctx.a_outer[ai] >> r) & 1) == 1 for ai in krw2_pb.iter_indices(am))
        a0 = any(((ctx.a_outer[ai] >> r) & 1) == 0 for ai in krw2_pb.iter_indices(am))
        b1 = any(((ctx.b_outer[bi] >> r) & 1) == 1 for bi in krw2_pb.iter_indices(bm))
        b0 = any(((ctx.b_outer[bi] >> r) & 1) == 0 for bi in krw2_pb.iter_indices(bm))
        if (a1 and b1) or (a0 and b0):
            false_leaves += 1
    return {
        "total_leaves": len(leaves),
        "pre_any_block_diff_leaves": pre_any_lock,
        "pre_single_block_lock_leaves": pre_single_lock,
        "false_block_leaves": false_leaves,
    }


def ogp1_two_island_cat0_contrast(n: int = 8) -> Dict[str, Any]:
    """Contrast OGP1 `twoIslandXorSat` forbidden Boolean band vs CAT(0) Euclidean midpoint filling."""
    # Solutions to chain equations x_i xor x_{i+1} = 0 on n bits are strictly {0^n, 1^n}.
    # In Euclidean R^n, midpoint (0.5, ..., 0.5) satisfies CAT(0) CN equality at 0 extra mean-width cost,
    # whereas ANY Boolean rounding/path inside Hamming band 0 < weight(x) < n violates chain constraints.
    p0 = [0.0] * n
    p1 = [1.0] * n
    mid = [0.5] * n
    # CAT(0) CN check at z = (1, 0, 1, 0, ...)
    z = [float(i % 2) for i in range(n)]
    lhs = dist_nd(z, mid) ** 2
    rhs = 0.5 * (dist_nd(z, p0) ** 2 + dist_nd(z, p1) ** 2) - 0.25 * (dist_nd(p0, p1) ** 2)
    # Check chain violations on all Hamming weights 1..n-1:
    min_band_viol = min(sum(((x >> i) & 1) ^ ((x >> (i + 1)) & 1) for i in range(n - 1))
                        for x in range(1, (1 << n) - 1))
    # Verify delta-stable walk (delta = n - 1) fails to jump across the n-bit gap when anchors force 1^n:
    return {
        "n": n,
        "euclid_dist_0n_to_1n": round(dist_nd(p0, p1), 6),
        "cat0_cn_midpoint_lhs": round(lhs, 6),
        "cat0_cn_midpoint_rhs": round(rhs, 6),
        "cat0_midpoint_feasible_in_R": abs(lhs - rhs) < 1e-12,
        "boolean_forbidden_band_min_violations": min_band_viol,
        "max_delta_trapped_by_gap": n - 1,
        "gf2_jump_hamming_size": n,
    }


def run_section3_wall5_wall6_replay() -> Dict[str, Any]:
    # 3A. HJKP convexity ceiling vs exact leaves & Adv^2
    # Known exact values verified in KRW2 E5 (`krw2-o1st-pacbayes-attack.md` table E5):
    hjkp_table = [
        {"fn": "MAJ_3", "N": 3, "exact_L": 5, "Adv2": 4.0, "N2": 9, "Adv2_le_N2": True},
        {"fn": "NAE_3", "N": 3, "exact_L": 6, "Adv2": 4.5, "N2": 9, "Adv2_le_N2": True},
        {"fn": "Parity_3", "N": 3, "exact_L": 10, "Adv2": 9.0, "N2": 9, "Adv2_le_N2": True},
        {"fn": "Parity_3 <> Parity_3 (std)", "N": 9, "exact_L": 88, "Adv2": 81.0, "N2": 81, "Adv2_le_N2": True},
    ]

    # 3B. Boolean KW / wire-budget replay on KRW2 killers + T4d parity gadget family
    killers = krw2_instances.killer_instances()
    replay_rows: List[Dict[str, Any]] = []
    for name, game, proto, f, g in killers:
        ctx = krw2_pb.CompCtx(game, f, g)
        edges = ctx.outer_edges()
        prof = krw2_pb.false_block_profile(ctx, proto)
        lock_stats = kw_protocol_block_lock_stats(ctx, proto)
        w1_left = [krw2_pb.walk(ctx, proto, e, "product", tie_break="left") for e in edges]
        w1_right = [krw2_pb.walk(ctx, proto, e, "product", tie_break="right") for e in edges]
        w2 = [krw2_pb.walk(ctx, proto, e, "coupled", tie_break="left") for e in edges]
        dodge = [krw2_pb.free_dodge_exists(ctx, proto, e) for e in edges]
        max_bdiag = max(ctx.b_diag_bits(a, i) for a, _b, i in edges)
        replay_rows.append({
            "instance": name,
            "leaves": proto.leaves(),
            "depth": proto.depth(),
            "all_pairs_false_frac": prof["all_pairs_false_block_fraction"],
            "max_edge_F_ab": prof["max_edge_false_mass"],
            "pre_any_block_diff_leaves": lock_stats["pre_any_block_diff_leaves"],
            "pre_single_block_lock_leaves": lock_stats["pre_single_block_lock_leaves"],
            "false_block_leaves": lock_stats["false_block_leaves"],
            "W1_left_false_edges": sum(1 for w in w1_left if not w["legit_leaf"]),
            "W1_right_false_edges": sum(1 for w in w1_right if not w["legit_leaf"]),
            "W2_coupled_false_edges": sum(1 for w in w2 if not w["legit_leaf"]),
            "W2_rate2_all_ok": all(w["rate2_ok"] for w in w2),
            "W2_max_upfront_Bdiag_bits": round(max_bdiag, 6),
            "free_dodge_edges": f"{sum(1 for d in dodge if d['free_dodge'])}/{len(edges)}",
        })

    # 3C. T4d amortized-dodge refutation on XOR_2 <> Parity_k (k = 3, 4, 5)
    t4d_rows = []
    for k in (3, 4, 5):
        name, game, proto, f, g = krw2_instances.parity_gadget_family(k)
        ctx = krw2_pb.CompCtx(game, f, g)
        edges = ctx.outer_edges()
        # Gadget is on block 1, so gadget edges are those with i = 0!
        gadget_edges = [e for e in edges if e[2] == 0]
        dp_excesses = [krw2_pb.free_dodge_exists(ctx, proto, e)["min_excess_kl_minus_length_bits"] for e in gadget_edges]
        exact_f_vals = [float(krw2_pb.exact_false_mass(ctx, proto, e)) for e in gadget_edges]
        t4d_rows.append({
            "k": k,
            "instance": name,
            "leaves": proto.leaves(),
            "depth": proto.depth(),
            "gadget_edge_min_excess_bits": dp_excesses[0],
            "predicted_k_minus_4": k - 4,
            "gadget_edge_F_ab": exact_f_vals[0],
            "upfront_legit_price_bits": round(-math.log2(1.0 - exact_f_vals[0]), 6),
        })

    # 3D. Cook-Mertz catalytic 3-register contrast (depth 3 over Z_2 and Z_3) & OGP1 CAT(0) midpoint contrast
    cm_z2 = cook_mertz_catalytic_binary_tree_eval(depth=3, mod_m=2)
    cm_z3 = cook_mertz_catalytic_binary_tree_eval(depth=3, mod_m=3)
    ogp_ctrl = ogp1_two_island_cat0_contrast(n=8)

    return {
        "hjkp_convexity_ceiling_table": hjkp_table,
        "kw_protocol_replay_killers": replay_rows,
        "t4d_gadget_bill_conservation": t4d_rows,
        "wall6_cook_mertz_catalytic_controls": [cm_z2, cm_z3],
        "ogp1_cat0_midpoint_contrast": ogp_ctrl,
    }


# ---------------------------------------------------------------------------
# Section 4: Seeing the Way Cross-Scale Transfer (`CrossScaleUnification` & `OperationalSpace`)
# ---------------------------------------------------------------------------

def kl_bits_dist(p: Sequence[float], q: Sequence[float]) -> float:
    tot = 0.0
    for pi, qi in zip(p, q):
        if pi > 0.0:
            require(qi > 0.0, "KL support violation: q=0 where p>0")
            tot += pi * math.log2(pi / qi)
    return tot


def tv_base_dist(p: Sequence[float], q: Sequence[float]) -> float:
    """OperationalSpace.baseDist for probability distributions on a finite simplex: 0.5 * ||p - q||_1."""
    return 0.5 * sum(abs(pi - qi) for pi, qi in zip(p, q))


def verify_split_divergence_and_conditioning_ledger(ctx: krw2_pb.CompCtx, proto: Any, edge: Tuple[int, int, int]) -> Dict[str, Any]:
    """Verify `CrossScaleUnification.ConditioningLedger` and `SplitDivergence` (`massShift`) on an edge fiber."""
    a, b, i = edge
    fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
    # 1. ConditioningLedger exact identity on E = S_c inside fiber A_a x B_b:
    # For q = pi|_Sc: KL(q || pi) = log2(1 / pi(S_c)) = log2(B_diag).
    sa, sb = fa.bit_count(), fb.bit_count()
    tot_c = krw2_pb.coupled_count(ctx, fa, fb, i)
    bdiag = 1
    for r in range(ctx.m):
        if r != i:
            bdiag *= ctx.g_sizes[(a >> r) & 1]
    pi_sc = Fraction(tot_c, sa * sb)
    require(pi_sc == Fraction(1, bdiag), "T2b pi(S_c) != 1/B_diag")
    kl_cond_sc = math.log2(float(bdiag))

    # Also test Donsker-Varadhan finite-theta conditioning gap (`dv_conditioning_gap_eq`, theta = 1.0):
    # Let loss ell(x, y) = 0 on S_c, -1 outside S_c (rewarding S_c!). Wait: use ell = 1_{S_c}:
    # E_pi[exp(theta * ell)] = pi(S_c)*e^theta + (1-pi(S_c)), and riskSensitiveValue = (1/theta)*ln(...)
    theta = 1.0
    p_sc_f = float(pi_sc)
    rsv_nats = (1.0 / theta) * math.log(p_sc_f * math.exp(theta) + (1.0 - p_sc_f))
    # Tilted law pi_theta has mass p_theta(S_c) = p_sc*e^theta / (p_sc*e^theta + 1 - p_sc)
    p_th_sc = (p_sc_f * math.exp(theta)) / (p_sc_f * math.exp(theta) + (1.0 - p_sc_f))
    # E_{pi|_Sc}[ell] - (1/theta)*ln(1/p_sc) = 1 - ln(1/p_sc)
    lhs_gap = rsv_nats - (1.0 - (1.0 / theta) * math.log(1.0 / p_sc_f))
    rhs_kl_nats = (1.0 / theta) * math.log(1.0 / p_th_sc)
    require(abs(lhs_gap - rhs_kl_nats) < 1e-12, "DV finite-theta conditioning gap mismatch")

    # 2. SplitDivergence (`massShift`) witness on inner window q = g: Word k -> Bool
    # Pick a split pair (s, t) with g(s) == g(t) and bit 0 differing (`FiberSplit g (bit 0)`):
    g_tt = ctx.g.tt
    s_w = t_w = None
    for s in range(1 << ctx.k):
        for t in range(s + 1, 1 << ctx.k):
            if g_tt[s] == g_tt[t] and ((s & 1) != (t & 1)):
                s_w, t_w = s, t
                break
        if s_w is not None:
            break
    require(s_w is not None and t_w is not None, "No fiber split found for g")
    nu = [1.0 / float(1 << ctx.k)] * (1 << ctx.k)
    eps = nu[t_w] / 2.0
    mu = list(nu)
    mu[s_w] += eps
    mu[t_w] -= eps

    # Push-forward along coarse window q = g:
    q_mu = [sum(mu[w] for w in range(1 << ctx.k) if g_tt[w] == bit) for bit in (0, 1)]
    q_nu = [sum(nu[w] for w in range(1 << ctx.k) if g_tt[w] == bit) for bit in (0, 1)]
    # Push-forward along fine property p = bit 0:
    p_mu = [sum(mu[w] for w in range(1 << ctx.k) if (w & 1) == bit) for bit in (0, 1)]
    p_nu = [sum(nu[w] for w in range(1 << ctx.k) if (w & 1) == bit) for bit in (0, 1)]

    return {
        "b_diag": bdiag,
        "kl_cond_Sc_bits": round(kl_cond_sc, 6),
        "dv_theta1_gap_identity_err": abs(lhs_gap - rhs_kl_nats),
        "split_pair": [s_w, t_w],
        "coarse_window_kl_bits": round(kl_bits_dist(q_mu, q_nu), 12),
        "coarse_window_baseDist": round(tv_base_dist(q_mu, q_nu), 12),
        "fine_bit_kl_bits": round(kl_bits_dist(p_mu, p_nu), 6),
        "fine_bit_baseDist": round(tv_base_dist(p_mu, p_nu), 6),
    }


def trace_walk_pricing_comparison(ctx: krw2_pb.CompCtx, proto: Any, edge: Tuple[int, int, int], policy: str, tie_break: str = "left") -> Dict[str, Any]:
    """Compare KL cost, OperationalSpace baseDist DPI (fine vs coarse), and W1 agreeing-block distance along a walk."""
    a, b, i = edge
    am, bm = ctx.a_fiber[a], ctx.b_fiber[b]
    fa0, fb0 = am, bm
    node = proto
    # Reference uniform distributions on side-blocks (r != i) under product fiber prior:
    agreeing_blocks = [r for r in range(ctx.m) if r != i]

    def side_distribution(mask: int, words: Sequence[int]) -> Dict[int, float]:
        cnt: Dict[int, int] = {}
        tot = 0
        for idx in krw2_pb.iter_indices(mask):
            sk = krw2_pb.side_key(words[idx], i, ctx.k)
            cnt[sk] = cnt.get(sk, 0) + 1
            tot += 1
        return {k: v / float(tot) for k, v in cnt.items()}

    def expected_agreeing_hamming_w1(mask_a: int, mask_b: int, coupled: bool) -> float:
        """Exact E[d_H(X_{-i}, Y_{-i})] / k under product law (or 0 under coupled law S_c)."""
        if coupled:
            return 0.0
        # Product marginal across side vectors: E[d_H(X_{-i}, Y_{-i})]
        da = side_distribution(mask_a, ctx.aw)
        db = side_distribution(mask_b, ctx.bw)
        tot_h = 0.0
        for ka, pa in da.items():
            for kb, pb in db.items():
                diff_bits = (ka ^ kb).bit_count()
                tot_h += pa * pb * float(diff_bits)
        return tot_h / float(ctx.k)

    # Prior side-block distribution (uniform on valid side keys)
    prior_da = side_distribution(fa0, ctx.aw)
    prior_db = side_distribution(fb0, ctx.bw)
    all_keys = sorted(set(prior_da) | set(prior_db))

    def tv_side_to_prior(mask: int, words: Sequence[int], prior_d: Dict[int, float]) -> float:
        cur_d = side_distribution(mask, words)
        return 0.5 * sum(abs(cur_d.get(k, 0.0) - prior_d.get(k, 0.0)) for k in all_keys)

    def tv_coarse_to_prior(mask: int, outer_words: Sequence[int], target_outer: int) -> float:
        # On a single edge fiber, evalBlocks g is CONSTANT (= target_outer) for all words in fa0 / fb0!
        # Wait: let's verify! Inside an outer edge fiber A_a x B_b, coarse window q = evalBlocks g
        # maps EVERY word to `a` (for Alice) and `b` (for Bob), so coarse TV is ALWAYS 0.0!
        vals = {outer_words[idx] for idx in krw2_pb.iter_indices(mask)}
        return 0.0 if vals == {target_outer} else 1.0

    # Euclidean shared-bit mean-width on agreeing blocks embedded on regular (m-1)-simplex of side 1
    # For 1 agreeing block (m=2): segment length = 1.0; for 2 agreeing blocks (m=3): distance = 1.0;
    # for all m=3 blocks on unit equilateral triangle: W = 1.5!
    step_traces = []
    kl_cum = 0.0
    dpi_holds_everywhere = True
    while node.kind != "leaf":
        chs = [(ch, ca, cb) for ch, ca, cb in krw2_pb.children(node, am, bm) if ca and cb]
        if policy == "coupled":
            cur = krw2_pb.coupled_count(ctx, am, bm, i)
            scored = [(krw2_pb.coupled_count(ctx, ca, cb, i) / float(cur), ch, ca, cb)
                      for ch, ca, cb in chs if krw2_pb.coupled_count(ctx, ca, cb, i) > 0]
        else:
            spk_a = node.kind == "alice"
            cur = (am if spk_a else bm).bit_count()
            scored = [(((ca if spk_a else cb).bit_count()) / float(cur), ch, ca, cb) for ch, ca, cb in chs]
        if tie_break == "right":
            scored = scored[::-1]
        scored.sort(key=lambda s: -s[0])
        p, node, am, bm = scored[0]
        kl_cum += -math.log2(p)
        tv_fine_a = tv_side_to_prior(am, ctx.aw, prior_da)
        tv_fine_b = tv_side_to_prior(bm, ctx.bw, prior_db)
        tv_coarse_a = tv_coarse_to_prior(am, ctx.a_outer, a)
        tv_coarse_b = tv_coarse_to_prior(bm, ctx.b_outer, b)
        if tv_coarse_a > tv_fine_a + 1e-12 or tv_coarse_b > tv_fine_b + 1e-12:
            dpi_holds_everywhere = False
        w1_blocks = expected_agreeing_hamming_w1(am, bm, coupled=(policy == "coupled"))
        step_traces.append({
            "step": len(step_traces) + 1,
            "kl_bits": round(kl_cum, 6),
            "tv_fine_side_A": round(tv_fine_a, 6),
            "tv_coarse_outer_A": round(tv_coarse_a, 6),
            "tv_fine_side_B": round(tv_fine_b, 6),
            "tv_coarse_outer_B": round(tv_coarse_b, 6),
            "agreeing_block_W1_norm": round(w1_blocks, 6),
        })
    require(node.output_idx is not None, "walk trace leaf missing output")
    return {
        "policy": policy,
        "edge": list(edge),
        "leaf_legit": krw2_pb.leaf_is_legit(ctx, node.output_idx, i),
        "dpi_coarse_le_fine_every_step": dpi_holds_everywhere,
        "final_kl_bits": round(kl_cum, 6),
        "final_tv_fine_A": step_traces[-1]["tv_fine_side_A"] if step_traces else 0.0,
        "final_tv_fine_B": step_traces[-1]["tv_fine_side_B"] if step_traces else 0.0,
        "final_agreeing_W1_norm": step_traces[-1]["agreeing_block_W1_norm"] if step_traces else 0.0,
        "num_steps": len(step_traces),
        "agreeing_block_count": len(agreeing_blocks),
    }


def run_section4_cross_scale_transfer() -> Dict[str, Any]:
    killers = krw2_instances.killer_instances()
    p3_88 = next(x for x in killers if x[0] == "Parity_3<>Parity_3/88leaf_P5xP4")
    p3_100 = next(x for x in killers if x[0] == "Parity_3<>Parity_3/canonical_100leaf")
    maj_meq = next(x for x in killers if x[0] == "XOR_2<>MAJ_3/P3_Meq_root")

    results: Dict[str, Any] = {}
    for label, inst in [("p3_88leaf", p3_88), ("p3_100leaf", p3_100), ("xor2_maj3_Meq", maj_meq)]:
        _name, game, proto, f, g = inst
        ctx = krw2_pb.CompCtx(game, f, g)
        edges = ctx.outer_edges()
        # Pick an edge where W1 (left-first) hits a false block on p3_88leaf, else edge[0]
        chosen_edge = edges[0]
        for e in edges:
            w = krw2_pb.walk(ctx, proto, e, "product", tie_break="left")
            if not w["legit_leaf"]:
                chosen_edge = e
                break
        ledger_split = verify_split_divergence_and_conditioning_ledger(ctx, proto, chosen_edge)
        tr_prod = trace_walk_pricing_comparison(ctx, proto, chosen_edge, "product", tie_break="left")
        tr_coup = trace_walk_pricing_comparison(ctx, proto, chosen_edge, "coupled", tie_break="left")

        # Compare Euclidean mean-width shared-bit price across agreeing blocks vs KL log2(B_diag):
        # On equilateral unit simplex of m vertices: W(m vertices) vs W(m-1 agreeing blocks).
        # For m=2: 1 agreeing block -> W({0}) = 0.0, all 2 blocks -> W({0,1}) = 1.0.
        # For m=3: 2 agreeing blocks -> W({0,1}) = 1.0, all 3 blocks -> W({0,1,2}) = 1.5.
        w_agree = 0.0 if ctx.m == 2 else 1.0
        w_all = 1.0 if ctx.m == 2 else 1.5
        results[label] = {
            "chosen_edge": list(chosen_edge),
            "ledger_and_split_divergence": ledger_split,
            "product_walk_pricing": tr_prod,
            "coupled_walk_pricing": tr_coup,
            "hilbert_shared_bit_W_agreeing": w_agree,
            "hilbert_shared_bit_W_all_blocks": w_all,
            "kl_coupled_upfront_Bdiag_bits": ledger_split["kl_cond_Sc_bits"],
        }
    return results


def run_all() -> Dict[str, Any]:
    t0 = time.perf_counter()
    s1 = run_section1_mean_width_and_tensors()
    s2 = run_section2_wall4_controls()
    s3 = run_section3_wall5_wall6_replay()
    s4 = run_section4_cross_scale_transfer()
    dt = time.perf_counter() - t0
    return {
        "meta": {
            "seed": 20261206,
            "runtime_seconds": round(dt, 4),
            "python_optimize_flag": not __debug__,
        },
        "section1_mean_width_and_tensors": s1,
        "section2_wall4_boolean_controls": s2,
        "section3_wall5_wall6_replay": s3,
        "section4_seeing_the_way_cross_scale": s4,
    }


def main() -> None:
    out = run_all()
    res_dir = Path(__file__).resolve().parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    out_path = res_dir / "vnp_weapon_lab.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "runtime_seconds": out["meta"]["runtime_seconds"],
        "python_optimize_flag": out["meta"]["python_optimize_flag"],
        "mean_width_eq_tri": out["section1_mean_width_and_tensors"]["mean_width_geometry"]["equilateral_triangle_side1_W"],
        "flat_hub_k10_margin": out["section1_mean_width_and_tensors"]["flat_lean_simultaneous_hubs"][-1]["margin_saved"],
        "wall4_tc0_W8_rank": out["section2_wall4_boolean_controls"]["pnp3_depth2_thr_o_thr_phase_transition"][3]["post_outer_thresh_bool_rank"],
        "wall4_eq6_post_and_rank": out["section2_wall4_boolean_controls"]["boolean_idempotence_eq_ladder"][-1]["post_and_boolean_rank_Q"],
        "wall5_88leaf_pre_single_lock_leaves": out["section3_wall5_wall6_replay"]["kw_protocol_replay_killers"][0]["pre_single_block_lock_leaves"],
        "wall5_88leaf_false_leaves": out["section3_wall5_wall6_replay"]["kw_protocol_replay_killers"][0]["false_block_leaves"],
        "wall5_t4d_excesses": [r["gadget_edge_min_excess_bits"] for r in out["section3_wall5_wall6_replay"]["t4d_gadget_bill_conservation"]],
        "cross_scale_p3_88_coarse_kl": out["section4_seeing_the_way_cross_scale"]["p3_88leaf"]["ledger_and_split_divergence"]["coarse_window_kl_bits"],
    }, indent=2))


if __name__ == "__main__":
    main()
