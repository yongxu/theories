"""Exact small-instance solver and theorem verifier for Strong Composition KW_f ⊛ KW_g
versus Standard Composition KW_{f ⋄ g}, plus Khrapchenko & kappa_q computations.

Run with: python3 -B -O drafts/2026-12-05-krw-frontier/scripts-sc/explore_strong_comp.py
"""
from __future__ import annotations
from functools import lru_cache
from itertools import product
import math
from typing import Callable, Dict, List, Tuple


def make_truth_table(n: int, fn: Callable[[Tuple[int, ...]], int]) -> List[int]:
    return [fn(tuple((x >> i) & 1 for i in range(n))) for x in range(1 << n)]


def compose_fn(m: int, f_tt: List[int], k: int, g_tt: List[int]) -> List[int]:
    """(f ⋄ g)(X_0, ..., X_{m-1}) where X_i is bits [i*k .. (i+1)*k - 1]."""
    N = m * k
    mask_k = (1 << k) - 1
    out = [0] * (1 << N)
    for x in range(1 << N):
        outer = 0
        for i in range(m):
            blk = (x >> (i * k)) & mask_k
            if g_tt[blk]:
                outer |= (1 << i)
        out[x] = f_tt[outer]
    return out


def khrapchenko(n: int, tt: List[int]) -> Tuple[int, int, int, float]:
    """Returns (|A|, |B|, |E|, |E|^2 / (|A|*|B|))."""
    A = [x for x in range(1 << n) if tt[x] == 1]
    B = [x for x in range(1 << n) if tt[x] == 0]
    Bset = set(B)
    edges = 0
    for x in A:
        for i in range(n):
            if (x ^ (1 << i)) in Bset:
                edges += 1
    val = (edges * edges) / (len(A) * len(B)) if A and B else 0.0
    return len(A), len(B), edges, val


def exact_kw_small(
    n: int,
    A: Tuple[int, ...],
    B: Tuple[int, ...],
    legal_leaf: Callable[[int, int, int], bool],
    max_depth: int = 8,
) -> Tuple[int, int]:
    """Exact minimum (depth, leaves) via memoized branch-and-bound on small sets A, B.
    Here legal_leaf(x, y, coord) tests whether coord in [0..n-1] is a legal witness for (x, y).
    Note: only intended for very small |A|, |B| (<= 16), enumerating all non-trivial subsets.
    """
    # Precompute bitmask of legal coordinates for each (x, y)
    # Wait: for fast exact solving on |A|, |B| <= 12, use bitmasks of indices in A and B.
    na, nb = len(A), len(B)
    # Precompute for each coord c, whether every (x, y) in A_mask x B_mask is legal:
    # A pair (ia, ib) is legal for c iff legal_leaf(A[ia], B[ib], c).
    # For fixed c and ia, bad_B[c][ia] = bitmask of ib where NOT legal_leaf(A[ia], B[ib], c).
    bad_B = [[0] * na for _ in range(n)]
    for c in range(n):
        for ia, x in enumerate(A):
            m = 0
            for ib, y in enumerate(B):
                if not legal_leaf(x, y, c):
                    m |= (1 << ib)
            bad_B[c][ia] = m

    def is_mono(am: int, bm: int) -> bool:
        if am == 0 or bm == 0:
            return True
        for c in range(n):
            ok = True
            t = am
            while t:
                lsb = t & -t
                ia = lsb.bit_length() - 1
                if bad_B[c][ia] & bm:
                    ok = False
                    break
                t ^= lsb
            if ok:
                return True
        return False

    @lru_cache(maxsize=None)
    def min_depth(am: int, bm: int) -> int:
        if is_mono(am, bm):
            return 0
        best = 99
        # Try all non-trivial splits of am (canonicalize by keeping lowest bit in left)
        if am & (am - 1):
            lsb = am & -am
            rest = am ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = am ^ left
                if right != 0:
                    d1 = min_depth(left, bm)
                    if d1 + 1 < best:
                        d2 = min_depth(right, bm)
                        d = max(d1, d2) + 1
                        if d < best:
                            best = d
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        # Try all non-trivial splits of bm
        if bm & (bm - 1):
            lsb = bm & -bm
            rest = bm ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = bm ^ left
                if right != 0:
                    d1 = min_depth(am, left)
                    if d1 + 1 < best:
                        d2 = min_depth(am, right)
                        d = max(d1, d2) + 1
                        if d < best:
                            best = d
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        return best

    @lru_cache(maxsize=None)
    def min_leaves(am: int, bm: int) -> int:
        if am == 0 or bm == 0:
            return 0
        if is_mono(am, bm):
            return 1
        best = 9999
        if am & (am - 1):
            lsb = am & -am
            rest = am ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = am ^ left
                if right != 0:
                    l1 = min_leaves(left, bm)
                    if l1 + 1 < best:
                        l2 = min_leaves(right, bm)
                        if l1 + l2 < best:
                            best = l1 + l2
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        if bm & (bm - 1):
            lsb = bm & -bm
            rest = bm ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = bm ^ left
                if right != 0:
                    l1 = min_leaves(am, left)
                    if l1 + 1 < best:
                        l2 = min_leaves(am, right)
                        if l1 + l2 < best:
                            best = l1 + l2
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        return best

    full_a = (1 << na) - 1
    full_b = (1 << nb) - 1
    return min_depth(full_a, full_b), min_leaves(full_a, full_b)


def exact_kappa_half(n: int, tt: List[int]) -> float:
    """Exact minimum over all KW protocols of sum_leaf sqrt(|U_l| * |V_l| / (|A| * |B|))
    for small functions (|A|, |B| <= 10).
    """
    A = tuple(x for x in range(1 << n) if tt[x] == 1)
    B = tuple(x for x in range(1 << n) if tt[x] == 0)
    na, nb = len(A), len(B)
    bad_B = [[0] * na for _ in range(n)]
    for c in range(n):
        for ia, x in enumerate(A):
            m = 0
            for ib, y in enumerate(B):
                if ((x >> c) & 1) == ((y >> c) & 1):
                    m |= (1 << ib)
            bad_B[c][ia] = m

    def is_mono(am: int, bm: int) -> bool:
        for c in range(n):
            ok = True
            t = am
            while t:
                lsb = t & -t
                ia = lsb.bit_length() - 1
                if bad_B[c][ia] & bm:
                    ok = False
                    break
                t ^= lsb
            if ok:
                return True
        return False

    @lru_cache(maxsize=None)
    def min_sum_sqrt(am: int, bm: int) -> float:
        if am == 0 or bm == 0:
            return 0.0
        if is_mono(am, bm):
            return math.sqrt(am.bit_count() * bm.bit_count())
        best = float("inf")
        if am & (am - 1):
            lsb = am & -am
            rest = am ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = am ^ left
                if right != 0:
                    v1 = min_sum_sqrt(left, bm)
                    if v1 < best:
                        v = v1 + min_sum_sqrt(right, bm)
                        if v < best:
                            best = v
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        if bm & (bm - 1):
            lsb = bm & -bm
            rest = bm ^ lsb
            sub = rest
            while True:
                left = lsb | sub
                right = bm ^ left
                if right != 0:
                    v1 = min_sum_sqrt(am, left)
                    if v1 < best:
                        v = v1 + min_sum_sqrt(am, right)
                        if v < best:
                            best = v
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        return best

    val = min_sum_sqrt((1 << na) - 1, (1 << nb) - 1)
    return val / math.sqrt(na * nb)


def main() -> None:
    funcs_2 = {
        "AND_2": make_truth_table(2, lambda x: x[0] & x[1]),
        "OR_2": make_truth_table(2, lambda x: x[0] | x[1]),
        "XOR_2": make_truth_table(2, lambda x: x[0] ^ x[1]),
    }
    funcs_3 = {
        "MAJ_3": make_truth_table(3, lambda x: 1 if sum(x) >= 2 else 0),
        "XOR_3": make_truth_table(3, lambda x: x[0] ^ x[1] ^ x[2]),
        "NAE_3": make_truth_table(3, lambda x: 0 if (x[0] == x[1] == x[2]) else 1),
        "MUX_3": make_truth_table(3, lambda x: x[1] if x[0] == 0 else x[2]),
        "AND_3": make_truth_table(3, lambda x: x[0] & x[1] & x[2]),
    }

    print("=== Base functions: Khrap(g), kappa_{1/2}(g)^2, exact (D, L) ===")
    for name, tt in list(funcs_2.items()) + list(funcs_3.items()):
        n = int(math.log2(len(tt)))
        a, b, e, kh = khrapchenko(n, tt)
        A = tuple(x for x in range(1 << n) if tt[x] == 1)
        B = tuple(x for x in range(1 << n) if tt[x] == 0)
        d, l = exact_kw_small(n, A, B, lambda x, y, c: ((x >> c) & 1) != ((y >> c) & 1))
        kap = exact_kappa_half(n, tt)
        print(
            f"{name:6s} (n={n}): |A|={a} |B|={b} |E|={e:2d}  "
            f"Khrap={kh:6.3f}  kappa^2={kap*kap:6.3f}  D={d}  L={l}"
        )

    print("\n=== 2x2 Compositions: Standard KW_{f ⋄ g} vs Strong KW_f ⊛ KW_g ===")
    for fn_name, f_tt in funcs_2.items():
        for gn_name, g_tt in funcs_2.items():
            m, k = 2, 2
            N = m * k
            comp_tt = compose_fn(m, f_tt, k, g_tt)
            A = tuple(x for x in range(1 << N) if comp_tt[x] == 1)
            B = tuple(x for x in range(1 << N) if comp_tt[x] == 0)
            if len(A) > 12 or len(B) > 12:
                continue
            _, _, _, kh_f = khrapchenko(m, f_tt)
            _, _, _, kh_g = khrapchenko(k, g_tt)
            _, _, _, kh_comp = khrapchenko(N, comp_tt)
            d_std, l_std = exact_kw_small(
                N, A, B, lambda x, y, c: ((x >> c) & 1) != ((y >> c) & 1)
            )
            mask_k = (1 << k) - 1

            def strong_legal(x: int, y: int, c: int, g_tt=g_tt, k=k, mask_k=mask_k) -> bool:
                if ((x >> c) & 1) == ((y >> c) & 1):
                    return False
                i = c // k
                bx = (x >> (i * k)) & mask_k
                by = (y >> (i * k)) & mask_k
                return g_tt[bx] != g_tt[by]

            d_str, l_str = exact_kw_small(N, A, B, strong_legal)
            gap_flag = " <-- STRICT SEPARATION!" if (d_str > d_std or l_str > l_std) else ""
            print(
                f"{fn_name:5s} ⋄ {gn_name:5s}: |A|={len(A):2d} |B|={len(B):2d}  "
                f"Khrap(f⋄g)={kh_comp:5.2f}  Khrap(f)*Khrap(g)={kh_f*kh_g:5.2f}  "
                f"Std(D={d_std},L={l_std:2d})  Strong(D={d_str},L={l_str:2d}){gap_flag}"
            )


if __name__ == "__main__":
    main()
