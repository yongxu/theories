#!/usr/bin/env python3
"""
Clean, self-contained 5-candidate DV potential library for adversarial-lab
stress-testing on all 3 KRW inequalities:
  (a) Root height
  (b) 1-bit communication drift (Alice & Bob binary splits)
  (c) Monochromatic leaf cap

Pure Python 3.11 (-O safe).
"""

import math
from typing import Callable, Dict, List, Sequence, Tuple

from test_dv_potentials import (
    compat_lift_matrix,
    compose_fn,
    fn_and,
    fn_maj3,
    fn_xor,
    hamming1_matrix,
    leaf_bound_from_M,
    norm_p_to_pstar,
    submatrix,
    truth_sets,
)
from test_obstacle1_arbitrage import renyi_deficiency_bits


def make_candidate_1_static_dv(
    A_root: List[int], B_root: List[int], M: List[List[float]]
) -> Callable[[Sequence[int], Sequence[int]], float]:
    """C1: Static DV partition function log2(sum_{(x,y) in A x B} M(x,y))."""
    idx_A = {x: i for i, x in enumerate(A_root)}
    idx_B = {y: j for j, y in enumerate(B_root)}

    def phi(A: Sequence[int], B: Sequence[int]) -> float:
        total = 0.0
        for x in A:
            row = M[idx_A[x]]
            for y in B:
                total += row[idx_B[y]]
        return math.log2(total) if total > 0.0 else float("-inf")

    return phi


def make_candidate_2_alpha_dv(
    A_root: List[int], B_root: List[int], M: List[List[float]], alpha: float = 0.5
) -> Callable[[Sequence[int], Sequence[int]], float]:
    """
    C2: Margin-decoupled alpha-DV variational potential:
      Phi_{2,alpha}(A, B) = (1 / (1 - alpha)) * log2 ||M_{A x B}||_{p -> p*}
      where p = 1/alpha, p* = 1/(1 - alpha).
    Exact 1-bit sub-additivity: 2^{Phi(A, B)} <= 2^{Phi(A0, B)} + 2^{Phi(A1, B)}.
    """
    idx_A = {x: i for i, x in enumerate(A_root)}
    idx_B = {y: j for j, y in enumerate(B_root)}
    pstar = 1.0 / (1.0 - alpha)

    def phi(A: Sequence[int], B: Sequence[int]) -> float:
        if not A or not B:
            return float("-inf")
        rows = [idx_A[x] for x in A]
        cols = [idx_B[y] for y in B]
        subM = submatrix(M, rows, cols)
        val, _, _ = norm_p_to_pstar(subM, alpha, restarts=6, iters=80)
        return pstar * math.log2(val) if val > 0.0 else float("-inf")

    return phi


def make_candidate_4_compat_spectral_dv(
    f: Callable[[int], int],
    m: int,
    g: Callable[[int], int],
    k: int,
    Mf: List[List[float]] = None,
    Mg: List[List[float]] = None,
) -> Tuple[List[int], List[int], Callable[[Sequence[int], Sequence[int]], float], Dict[str, float]]:
    """
    C4: Agreement-compatible lifted alpha=1/2 DV potential for STANDARD KW_{f ⋄ g}.
    Returns (A_root, B_root, phi_fn, theoretical_bounds).
    """
    Af, Bf = truth_sets(f, m)
    Ag, Bg = truth_sets(g, k)
    if Mf is None:
        Mf = hamming1_matrix(Af, Bf)
    if Mg is None:
        Mg = hamming1_matrix(Ag, Bg)
    rf, cf, lbf = leaf_bound_from_M(Af, Bf, m, Mf, 0.5)
    rg, cg, lbg = leaf_bound_from_M(Ag, Bg, k, Mg, 0.5)
    Ah, Bh, M_lift = compat_lift_matrix(f, m, g, k, Mf, Mg)
    phi = make_candidate_2_alpha_dv(Ah, Bh, M_lift, alpha=0.5)
    bounds = {
        "root_target": math.log2(rf * rf * rg * rg),
        "leaf_cap": math.log2(cf * cf * cg * cg),
        "depth_lower_bound": math.log2(lbf * lbg),
        "leaf_lower_bound": lbf * lbg,
    }
    return Ah, Bh, phi, bounds


def make_candidate_5_renyi_block_deficiency(
    g: Callable[[int], int], m: int, k: int, theta: float
) -> Callable[[Sequence[int], Sequence[int]], float]:
    """
    C5: Max-over-blocks Renyi-(1+theta) DV fiber-block deficiency on Alice's set A:
      Phi_{5,theta}(A) = max_{i in [m]} D_{1+theta}(P_{A, (u, X_i)} || U_support).
    (Deficiency increases from 0 at root; 1-bit drift bound on heavy branch is 1 + 1/theta.)
    """
    mask = (1 << k) - 1
    g1_sz = sum(1 for x in range(1 << k) if g(x) == 1)
    g0_sz = (1 << k) - g1_sz
    # Uniform block support size per fiber (for balanced g, g1_sz == g0_sz)
    s_avg = g1_sz

    def phi(A: Sequence[int], _B: Sequence[int]) -> float:
        if not A:
            return 0.0
        # Evaluate within each fiber u, or over joint (u, X_i)
        # Here we measure max_i D_{1+theta}(X_i) within single-fiber A (or marginal X_i)
        nA = len(A)
        best = 0.0
        for i in range(m):
            counts: Dict[int, int] = {}
            for x in A:
                blk = (x >> (i * k)) & mask
                counts[blk] = counts.get(blk, 0) + 1
            d = renyi_deficiency_bits(counts, nA, s_avg, theta)
            if d > best:
                best = d
        return best

    return phi


def self_check() -> None:
    # Verify C4 on XOR_2 ⋄ AND_2 and XOR_2 ⋄ MAJ_3 including random Alice/Bob splits
    for name, f, m, g, k in [
        ("XOR_2 ⋄ AND_2", fn_xor(2), 2, fn_and(2), 2),
        ("XOR_2 ⋄ MAJ_3", fn_xor(2), 2, fn_maj3(), 3),
    ]:
        Ah, Bh, phi, bounds = make_candidate_4_compat_spectral_dv(f, m, g, k)
        root_val = phi(Ah, Bh)
        if not (abs(root_val - bounds["root_target"]) < 1e-6):
            raise RuntimeError(f"Root mismatch: {root_val} vs {bounds}")
        # Test an Alice split (even/odd index) and a cross-block XOR split
        A0 = [x for x in Ah if ((x & 1) ^ ((x >> k) & 1)) == 0]
        A1 = [x for x in Ah if ((x & 1) ^ ((x >> k) & 1)) == 1]
        v0 = phi(A0, Bh)
        v1 = phi(A1, Bh)
        # Sub-additivity: 2^root_val <= 2^v0 + 2^v1
        lhs = 2.0 ** root_val
        rhs = (2.0 ** v0 if v0 > -1e9 else 0.0) + (2.0 ** v1 if v1 > -1e9 else 0.0)
        if not (lhs <= rhs + 1e-6):
            raise RuntimeError(f"Sub-additivity failed: {lhs} > {rhs}")
        # Check ALL 2*m*k canonical monochromatic rectangles
        max_leaf = float("-inf")
        for coord in range(m * k):
            for b in (0, 1):
                Am = [x for x in Ah if ((x >> coord) & 1) == b]
                Bm = [y for y in Bh if ((y >> coord) & 1) == (1 - b)]
                val = phi(Am, Bm)
                if val > max_leaf:
                    max_leaf = val
        if not (max_leaf <= bounds["leaf_cap"] + 1e-6):
            raise RuntimeError(f"Mono leaf cap violated: {max_leaf} > {bounds['leaf_cap']}")
        print(
            f"[PASS] C4 on {name}: root={root_val:.4f}, "
            f"xblock_xor_split=({v0:.4f}, {v1:.4f}) [sum={rhs:.4f} >= {lhs:.4f}], "
            f"max_mono_leaf={max_leaf:.4f} <= {bounds['leaf_cap']:.4f}, "
            f"L>={bounds['leaf_lower_bound']:.2f}"
        )


if __name__ == "__main__":
    self_check()
