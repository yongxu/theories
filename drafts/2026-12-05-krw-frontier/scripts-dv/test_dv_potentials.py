#!/usr/bin/env python3
"""
Prototype suite for dv-theory: testing multi-block Donsker-Varadhan (DV)
variational potentials against Or Meir's Obstacle 1 (cross-block correlation).

Pure Python 3.11 (-O safe, zero external dependencies).
"""

import math
import random
from typing import Callable, Dict, List, Tuple


# ---------------------------------------------------------------------------
# 1. Boolean functions and block composition f ⋄ g
# ---------------------------------------------------------------------------

def bits_of_int(x: int, n: int) -> Tuple[int, ...]:
    return tuple((x >> i) & 1 for i in range(n))


def fn_xor(n: int) -> Callable[[int], int]:
    return lambda x: bin(x).count("1") & 1


def fn_and(n: int) -> Callable[[int], int]:
    mask = (1 << n) - 1
    return lambda x: 1 if (x & mask) == mask else 0


def fn_or(n: int) -> Callable[[int], int]:
    return lambda x: 1 if x != 0 else 0


def fn_maj3() -> Callable[[int], int]:
    return lambda x: 1 if bin(x).count("1") >= 2 else 0


def fn_nae3() -> Callable[[int], int]:
    return lambda x: 0 if x in (0, 7) else 1


def fn_mux3() -> Callable[[int], int]:
    # bit 0 = selector, bit 1 = d0, bit 2 = d1
    return lambda x: ((x >> 2) & 1) if (x & 1) else ((x >> 1) & 1)


def compose_fn(
    f: Callable[[int], int], m: int, g: Callable[[int], int], k: int
) -> Callable[[int], int]:
    mask = (1 << k) - 1

    def h(x: int) -> int:
        u = 0
        for i in range(m):
            blk = (x >> (i * k)) & mask
            if g(blk):
                u |= 1 << i
        return f(u)

    return h


def truth_sets(h: Callable[[int], int], n: int) -> Tuple[List[int], List[int]]:
    A = [x for x in range(1 << n) if h(x) == 1]
    B = [y for y in range(1 << n) if h(y) == 0]
    return A, B


# ---------------------------------------------------------------------------
# 2. Exact p -> p* operator norm (nonnegative matrix M) via Boyd power iteration
#    For alpha = 1/p in (0, 1), p* = p/(p-1) = 1/(1-alpha).
#    Note: for M >= 0, sup_{||u||_p=1, ||v||_p=1} u^T M v
#    (for p >= 2 concave-like / globally convergent; for 1 < p < 2 multi-start!)
# ---------------------------------------------------------------------------

def norm_p_to_pstar(
    M: List[List[float]], alpha: float, restarts: int = 8, iters: int = 120
) -> Tuple[float, List[float], List[float]]:
    """
    Compute sup_{||u||_p = 1, ||v||_p = 1, u,v >= 0} u^T M v
    where p = 1/alpha, p* = 1/(1-alpha).
    For alpha = 0 (p = inf, p* = 1): returns sum_{i,j} M[i][j].
    """
    r = len(M)
    if r == 0:
        return 0.0, [], []
    c = len(M[0])
    if c == 0:
        return 0.0, [], []

    if alpha == 0.0:
        total = sum(sum(row) for row in M)
        return total, [1.0] * r, [1.0] * c

    p = 1.0 / alpha
    pstar = 1.0 / (1.0 - alpha)
    exp_pow = pstar / p  # = alpha / (1 - alpha)

    def eval_uv(u: List[float], v: List[float]) -> float:
        val = 0.0
        for i in range(r):
            ui = u[i]
            if ui == 0.0:
                continue
            row = M[i]
            s = 0.0
            for j in range(c):
                s += row[j] * v[j]
            val += ui * s
        return val

    best_val = 0.0
    best_u = [0.0] * r
    best_v = [0.0] * c

    # Candidate initializations: uniform, max-entry spike, row/col sums, random
    inits: List[List[float]] = []
    inits.append([1.0 / (r ** alpha)] * r)
    # Row-sum init
    rsums = [sum(row) + 1e-12 for row in M]
    rn = sum(x ** p for x in rsums) ** alpha
    inits.append([x / rn for x in rsums])
    # Max-entry spike init (crucial when alpha > 0.5!)
    max_e = -1.0
    max_i = 0
    for i in range(r):
        for j in range(c):
            if M[i][j] > max_e:
                max_e = M[i][j]
                max_i = i
    spike = [1e-6] * r
    spike[max_i] = 1.0
    sn = sum(x ** p for x in spike) ** alpha
    inits.append([x / sn for x in spike])

    rng = random.Random(42)
    for _ in range(max(0, restarts - len(inits))):
        w = [rng.random() + 0.01 for _ in range(r)]
        wn = sum(x ** p for x in w) ** alpha
        inits.append([x / wn for x in w])

    for u0 in inits:
        u = list(u0)
        v = [1.0 / (c ** alpha)] * c
        for _ in range(iters):
            # Best v for fixed u: maximize (M^T u)^T v s.t. ||v||_p = 1
            # By Holder, v_j proportional to (M^T u)_j^{p* - 1} = (M^T u)_j^{1/(p-1)}
            mtu = [0.0] * c
            for i in range(r):
                ui = u[i]
                if ui == 0.0:
                    continue
                row = M[i]
                for j in range(c):
                    mtu[j] += ui * row[j]
            mv_max = max(mtu)
            if mv_max <= 0.0:
                break
            v_raw = [(x / mv_max) ** (1.0 / (p - 1.0)) for x in mtu]
            vn = sum(x ** p for x in v_raw) ** alpha
            v = [x / vn for x in v_raw]

            # Best u for fixed v: u_i proportional to (M v)_i^{1/(p-1)}
            mv = [0.0] * r
            for i in range(r):
                row = M[i]
                s = 0.0
                for j in range(c):
                    s += row[j] * v[j]
                mv[i] = s
            mu_max = max(mv)
            if mu_max <= 0.0:
                break
            u_raw = [(x / mu_max) ** (1.0 / (p - 1.0)) for x in mv]
            un = sum(x ** p for x in u_raw) ** alpha
            u_new = [x / un for x in u_raw]
            diff = sum(abs(u_new[i] - u[i]) for i in range(r))
            u = u_new
            if diff < 1e-11:
                break

        val = eval_uv(u, v)
        if val > best_val:
            best_val = val
            best_u = u
            best_v = v

    return best_val, best_u, best_v


def submatrix(M: List[List[float]], rows: List[int], cols: List[int]) -> List[List[float]]:
    return [[M[i][j] for j in cols] for i in rows]


def max_mono_norm(
    A: List[int], B: List[int], n: int, M: List[List[float]], alpha: float
) -> Tuple[float, Tuple[int, int]]:
    """Max over all 2n canonical monochromatic rectangles R_{coord, b}."""
    best = 0.0
    best_rc = (-1, -1)
    for coord in range(n):
        for b in (0, 1):
            rows = [i for i, x in enumerate(A) if ((x >> coord) & 1) == b]
            cols = [j for j, y in enumerate(B) if ((y >> coord) & 1) == (1 - b)]
            if not rows or not cols:
                continue
            subM = submatrix(M, rows, cols)
            val, _, _ = norm_p_to_pstar(subM, alpha)
            if val > best:
                best = val
                best_rc = (coord, b)
    return best, best_rc


def leaf_bound_from_M(
    A: List[int], B: List[int], n: int, M: List[List[float]], alpha: float
) -> Tuple[float, float, float]:
    """Returns (root_norm, mono_cap, leaf_lower_bound = (root/cap)^{1/(1-alpha)})."""
    root_norm, _, _ = norm_p_to_pstar(M, alpha)
    cap, _ = max_mono_norm(A, B, n, M, alpha)
    if cap <= 0.0:
        return root_norm, cap, 0.0
    pstar = 1.0 / (1.0 - alpha)
    lb = (root_norm / cap) ** pstar
    return root_norm, cap, lb


# ---------------------------------------------------------------------------
# 3. Matrix constructors: Hamming-1 and M_compat lift
# ---------------------------------------------------------------------------

def hamming1_matrix(A: List[int], B: List[int]) -> List[List[float]]:
    return [
        [1.0 if bin(x ^ y).count("1") == 1 else 0.0 for y in B]
        for x in A
    ]


def compat_lift_matrix(
    f: Callable[[int], int],
    m: int,
    g: Callable[[int], int],
    k: int,
    Mf: List[List[float]],
    Mg: List[List[float]],
) -> Tuple[List[int], List[int], List[List[float]]]:
    """
    Build the exact agreement-compatible lifted matrix M_compat for f ⋄ g:
      M_compat(X, Y) = Mf(u, v) * ||Mg||_2^{1 - |Delta(u,v)|}
                       * prod_{i in Delta} Mtilde_g(X_i, Y_i)
                       * prod_{j not in Delta} 1[X_j == Y_j]
    """
    Af, Bf = truth_sets(f, m)
    Ag, Bg = truth_sets(g, k)
    idx_Af = {u: i for i, u in enumerate(Af)}
    idx_Bf = {v: j for j, v in enumerate(Bf)}
    idx_Ag = {x: i for i, x in enumerate(Ag)}
    idx_Bg = {y: j for j, y in enumerate(Bg)}

    norm_Mg, _, _ = norm_p_to_pstar(Mg, 0.5)
    h = compose_fn(f, m, g, k)
    Ah, Bh = truth_sets(h, m * k)
    mask = (1 << k) - 1

    # Precompute outer vectors and blocks
    def decompose(word: int) -> Tuple[int, Tuple[int, ...]]:
        blks = tuple((word >> (i * k)) & mask for i in range(m))
        u = 0
        for i, b in enumerate(blks):
            if g(b):
                u |= 1 << i
        return u, blks

    A_dec = [decompose(X) for X in Ah]
    B_dec = [decompose(Y) for Y in Bh]

    M_lift: List[List[float]] = []
    for u, X_blks in A_dec:
        ui = idx_Af[u]
        row: List[float] = []
        for v, Y_blks in B_dec:
            vj = idx_Bf[v]
            w_f = Mf[ui][vj]
            if w_f == 0.0:
                row.append(0.0)
                continue
            diff = u ^ v
            ok = True
            prod = 1.0
            delta_cnt = 0
            for i in range(m):
                if (diff >> i) & 1:
                    delta_cnt += 1
                    xi, yi = X_blks[i], Y_blks[i]
                    if (u >> i) & 1:
                        wg = Mg[idx_Ag[xi]][idx_Bg[yi]]
                    else:
                        wg = Mg[idx_Ag[yi]][idx_Bg[xi]]
                    if wg == 0.0:
                        ok = False
                        break
                    prod *= wg
                else:
                    if X_blks[i] != Y_blks[i]:
                        ok = False
                        break
            if not ok:
                row.append(0.0)
            else:
                scale = norm_Mg ** (1 - delta_cnt)
                row.append(w_f * scale * prod)
        M_lift.append(row)

    return Ah, Bh, M_lift


# ---------------------------------------------------------------------------
# 4. Optimize M >= 0 for alpha-DV (especially testing alpha > 0.5!)
#    via alternating multiplicative weights on the minimax ratio
# ---------------------------------------------------------------------------

def optimize_M_for_alpha(
    A: List[int], B: List[int], n: int, alpha: float, steps: int = 80
) -> Tuple[float, List[List[float]]]:
    """
    Heuristic gradient/MWU search over nonnegative M to test if
    (||M||_{p->p*} / tau_p)^{p*} can beat Adv^2 (alpha = 0.5) when alpha > 0.5.
    """
    r, c = len(A), len(B)
    # Initialize with Hamming-1 + small noise
    rng = random.Random(123)
    M = [
        [
            (1.0 if bin(x ^ y).count("1") == 1 else 0.05 * rng.random())
            for y in B
        ]
        for x in A
    ]
    best_lb = 0.0
    best_M = [row[:] for row in M]

    for step in range(steps):
        root_norm, u, v = norm_p_to_pstar(M, alpha, restarts=6, iters=60)
        cap, (coord, b) = max_mono_norm(A, B, n, M, alpha)
        if cap <= 0.0:
            break
        pstar = 1.0 / (1.0 - alpha)
        lb = (root_norm / cap) ** pstar
        if lb > best_lb:
            best_lb = lb
            best_M = [row[:] for row in M]

        # Compute worst mono rectangle maximizers
        rows = [i for i, x in enumerate(A) if ((x >> coord) & 1) == b]
        cols = [j for j, y in enumerate(B) if ((y >> coord) & 1) == (1 - b)]
        subM = submatrix(M, rows, cols)
        _, u_sub, v_sub = norm_p_to_pstar(subM, alpha, restarts=6, iters=60)

        # Multiplicative update: increase along u v^T, decrease along worst mono u_sub v_sub^T
        eta = 0.25 / math.sqrt(step + 1)
        row_map = {ri: idx for idx, ri in enumerate(rows)}
        col_map = {cj: idx for idx, cj in enumerate(cols)}
        for i in range(r):
            ui = u[i]
            ri_sub = row_map.get(i, -1)
            for j in range(c):
                grad_pos = (ui * v[j]) / max(root_norm, 1e-12)
                grad_neg = 0.0
                if ri_sub >= 0 and j in col_map:
                    grad_neg = (u_sub[ri_sub] * v_sub[col_map[j]]) / max(cap, 1e-12)
                M[i][j] = max(0.0, M[i][j] * math.exp(eta * (grad_pos - grad_neg)))

        # Renormalize max entry to 1
        mx = max(max(row) for row in M)
        if mx > 0:
            for i in range(r):
                for j in range(c):
                    M[i][j] /= mx

    return best_lb, best_M


# ---------------------------------------------------------------------------
# 5. Main experimental verification
# ---------------------------------------------------------------------------

def main() -> None:
    print("=== 1. Exact Multiplicative Composition of M_compat (alpha = 0.5 DV) ===")
    pairs = [
        ("XOR_2 ⋄ AND_2 (unbalanced!)", fn_xor(2), 2, fn_and(2), 2),
        ("XOR_2 ⋄ MAJ_3 (CB4 wall!)", fn_xor(2), 2, fn_maj3(), 3),
        ("MAJ_3 ⋄ AND_2 (unbalanced!)", fn_maj3(), 3, fn_and(2), 2),
        ("NAE_3 ⋄ AND_2", fn_nae3(), 3, fn_and(2), 2),
        ("MUX_3 ⋄ AND_2", fn_mux3(), 3, fn_and(2), 2),
    ]
    for label, f, m, g, k in pairs:
        Af, Bf = truth_sets(f, m)
        Ag, Bg = truth_sets(g, k)
        # Test with BOTH Hamming-1 Mf AND non-Hamming-1 dense Mf (all-1s on f)!
        Mf_h1 = hamming1_matrix(Af, Bf)
        Mg_h1 = hamming1_matrix(Ag, Bg)
        rf, cf, lbf = leaf_bound_from_M(Af, Bf, m, Mf_h1, 0.5)
        rg, cg, lbg = leaf_bound_from_M(Ag, Bg, k, Mg_h1, 0.5)
        Ah, Bh, M_lift = compat_lift_matrix(f, m, g, k, Mf_h1, Mg_h1)
        rh, ch, lbh = leaf_bound_from_M(Ah, Bh, m * k, M_lift, 0.5)
        print(
            f"  {label:28s}: Adv^2(f)={lbf:6.3f}, Adv^2(g)={lbg:6.3f}, "
            f"product={lbf*lbg:6.3f} | M_compat: root={rh:6.3f}, cap={ch:6.3f}, "
            f"lb={lbh:6.3f} (depth>={math.log2(lbh):.3f})"
        )

    print("\n=== 2. Non-Hamming-1 Dense Mf test on XOR_2 ⋄ MAJ_3 (tests d_H(u,v) > 1!) ===")
    # Use a non-Hamming-1 matrix Mf on MAJ_3 (3 bits, has d_H=3 edges too) composed with AND_2
    f, m, g, k = fn_maj3(), 3, fn_and(2), 2
    Af, Bf = truth_sets(f, m)
    Ag, Bg = truth_sets(g, k)
    Mf_dense = [[1.0 if bin(u ^ v).count("1") == 1 else 0.3 for v in Bf] for u in Af]
    Mg_dense = [[1.0 if bin(x ^ y).count("1") == 1 else 0.2 for y in Bg] for x in Ag]
    rf, cf, lbf = leaf_bound_from_M(Af, Bf, m, Mf_dense, 0.5)
    rg, cg, lbg = leaf_bound_from_M(Ag, Bg, k, Mg_dense, 0.5)
    Ah, Bh, M_lift = compat_lift_matrix(f, m, g, k, Mf_dense, Mg_dense)
    rh, ch, lbh = leaf_bound_from_M(Ah, Bh, m * k, M_lift, 0.5)
    print(
        f"  MAJ_3 ⋄ AND_2 (dense Mf,Mg): rf={rf:.4f}, cf={cf:.4f}, rg={rg:.4f}, cg={cg:.4f}"
    )
    print(
        f"  Product: root={rf*rg:.4f}, cap={cf*cg:.4f}, lb={lbf*lbg:.4f}"
    )
    print(
        f"  Actual M_compat: root={rh:.4f}, cap={ch:.4f}, lb={lbh:.4f} "
        f"(cap <= cf*cg? {ch <= cf*cg + 1e-6})"
    )

    print("\n=== 3. Sweep alpha in [0, 0.75] on Parity_3, MAJ_3, MUX_3, Random 4-bit ===")
    rng = random.Random(2026)
    rand4_tt = [rng.randint(0, 1) for _ in range(16)]
    if sum(rand4_tt) in (0, 16):
        rand4_tt[0] = 1 - rand4_tt[0]
    test_fns = [
        ("Parity_3 (L=9)", fn_xor(3), 3),
        ("MAJ_3 (L=5)", fn_maj3(), 3),
        ("MUX_3 (L=4)", fn_mux3(), 3),
        ("Parity_4 (L=16)", fn_xor(4), 4),
        ("Rand_4", lambda x: rand4_tt[x], 4),
    ]
    for name, fn, n in test_fns:
        A, B = truth_sets(fn, n)
        M_h1 = hamming1_matrix(A, B)
        row_str = f"  {name:16s}:"
        for alpha in (0.0, 0.25, 0.5, 0.6, 2.0 / 3.0, 0.75):
            _, _, lb_h1 = leaf_bound_from_M(A, B, n, M_h1, alpha)
            lb_opt, _ = optimize_M_for_alpha(A, B, n, alpha, steps=50)
            row_str += f"  a={alpha:.2f}:(h1={lb_h1:.2f},opt={lb_opt:.2f})"
        print(row_str)


if __name__ == "__main__":
    main()
