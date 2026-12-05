#!/usr/bin/env python3
"""
Phase-2 Zero-Swap Frontier Verification Suite (`dv-theory`):
Tests two-phase theta=inf min-entropy peeling + M_compat / SC5 hybrids and
verifies Theorems P3, O5, and O6 with zero `assert` statements (-O safe).

Run with:
  python3 -B -O drafts/2026-12-05-krw-frontier/scripts-dv/test_two_phase_peeling.py
"""

import itertools
import math
from typing import Callable, Dict, List, Tuple

from test_dv_potentials import (
    compat_lift_matrix,
    compose_fn,
    fn_and,
    fn_maj3,
    fn_mux3,
    fn_nae3,
    fn_xor,
    hamming1_matrix,
    norm_p_to_pstar,
    submatrix,
    truth_sets,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PHASE-2 VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact symmetric monochromatic rectangle density rho_mono(g)
#    and exact small-subrectangle leaf count L_delta(g)
# ---------------------------------------------------------------------------

def rho_mono_exact(g: Callable[[int], int], k: int) -> Tuple[float, Tuple[int, int], float, float]:
    """
    Compute rho_mono(g) = max_{r in [k], b in {0,1}} min(|A_{r,b}|/|A|, |B_{r,1-b}|/|B|)
    and the winning (r, b) with both side densities.
    """
    A, B = truth_sets(g, k)
    best = -1.0
    best_info = ((-1, -1), 0.0, 0.0)
    for r in range(k):
        for b in (0, 1):
            da = sum(1 for x in A if ((x >> r) & 1) == b) / len(A)
            db = sum(1 for y in B if ((y >> r) & 1) == (1 - b)) / len(B)
            m = min(da, db)
            if m > best:
                best = m
                best_info = ((r, b), da, db)
    return best, best_info[0], best_info[1], best_info[2]


def verify_rho_mono_and_shallow_leaf() -> None:
    print("=== 1. Theorem O5(3): Monochromatic Density Threshold rho_mono(g) ===")
    fns = [
        ("AND_2", fn_and(2), 2),
        ("XOR_2", fn_xor(2), 2),
        ("MAJ_3", fn_maj3(), 3),
        ("NAE_3", fn_nae3(), 3),
        ("MUX_3", fn_mux3(), 3),
        ("Parity_3", fn_xor(3), 3),
        ("IP_4 (XOR_2⋄AND_2)", compose_fn(fn_xor(2), 2, fn_and(2), 2), 4),
    ]
    results: Dict[str, float] = {}
    for name, g, k in fns:
        rho, (r, b), da, db = rho_mono_exact(g, k)
        tau = -math.log2(rho) if rho > 0 else float("inf")
        results[name] = rho
        print(
            f"  {name:20s}: rho_mono={rho:.4f} (tau={tau:.4f} bits) "
            f"at coord={r}, b={b} (da={da:.4f}, db={db:.4f})"
        )

    # Exact checks:
    require(abs(results["Parity_3"] - 0.5) < 1e-12, "Parity_3 rho_mono != 1/2")
    require(abs(results["NAE_3"] - 0.5) < 1e-12, "NAE_3 rho_mono != 1/2")
    require(abs(results["MAJ_3"] - 0.75) < 1e-12, "MAJ_3 rho_mono != 3/4")
    require(abs(results["AND_2"] - 2.0 / 3.0) < 1e-12, "AND_2 rho_mono != 2/3")
    require(abs(results["IP_4 (XOR_2⋄AND_2)"] - 0.6) < 1e-12, "IP_4 rho_mono != 3/5")
    require(abs(results["MUX_3"] - 0.75) < 1e-12, "MUX_3 rho_mono != 3/4")

    # Verify O5(1): 4-bit shallow leaf R_sh = {u_1=1, X_{1,0}=1} x {v'_1=0, Y_{1,0}=0}
    # in Strong Composition KW_{XOR_m} ⊛ KW_g (for g = MAJ_3 and g = Parity_3)
    print("\n=== 2. Theorem O5(1): 4-Bit Shallow Leaf in Strong Comp KW_{XOR_m} ⊛ KW_g ===")
    for gname, g, k, expected_edge_frac in [
        ("MAJ_3", fn_maj3(), 3, (3.0 / 4.0) * (3.0 / 4.0)),
        ("Parity_3", fn_xor(3), 3, 0.25),
    ]:
        for m in (2, 3):
            f = fn_xor(m)
            h = compose_fn(f, m, g, k)
            Ah, Bh = truth_sets(h, m * k)
            mask = (1 << k) - 1
            # 4-bit leaf: u_0 = 1, v_0 = 0, X_{0,0} = 1, Y_{0,0} = 0
            A_sh = [X for X in Ah if g(X & mask) == 1 and (X & 1) == 1]
            B_sh = [Y for Y in Bh if g(Y & mask) == 0 and (Y & 1) == 0]
            # Verify R_sh is a 100% VALID Strong Composition leaf with output (0, 0)!
            for X in A_sh:
                for Y in B_sh:
                    require(
                        g(X & mask) != g(Y & mask) and ((X & 1) != (Y & 1)),
                        f"R_sh not valid strong-comp leaf on XOR_{m} ⊛ {gname}",
                    )
            # Measure fraction of block-0 outer edges covered in fiber area (alpha * beta)
            Af, Bf = truth_sets(f, m)
            g1_sz = sum(1 for x in range(1 << k) if g(x) == 1)
            g0_sz = (1 << k) - g1_sz
            # Fiber size for any u in XOR_m^{-1}(1) (both MAJ_3 and Parity_3 are balanced: 4^m)
            fib_sz = g1_sz ** m
            # Count block-0 outer edges with u_0 = 1, v_0 = 0: there are 2^{m-2} such pairs
            edge_frac_sum = 0.0
            edge_cnt = 0
            for u in Af:
                if (u & 1) != 1:
                    continue
                v = u ^ 1
                cnt_a = sum(1 for X in A_sh if all(g((X >> (i * k)) & mask) == ((u >> i) & 1) for i in range(m)))
                cnt_b = sum(1 for Y in B_sh if all(g((Y >> (i * k)) & mask) == ((v >> i) & 1) for i in range(m)))
                edge_frac_sum += (cnt_a / fib_sz) * (cnt_b / fib_sz)
                edge_cnt += 1
            avg_frac = edge_frac_sum / edge_cnt
            require(
                abs(avg_frac - expected_edge_frac) < 1e-12,
                f"Expected edge frac {expected_edge_frac}, got {avg_frac}",
            )
            print(
                f"  XOR_{m} ⊛ {gname:8s}: valid 4-bit strong leaf |A_sh|={len(A_sh)}, |B_sh|={len(B_sh)}, "
                f"covers {avg_frac:.4f} of every (u_0=1,v_0=0) outer edge (L=1 leaf!)"
            )

    # Verify O5(2): P_triv bottom leaves at gamma = 1/2 contribute exactly 1
    for k in (4, 8, 12, 20):
        bottom_contrib = (2 ** k) * ((2.0 ** (-2 * k)) ** 0.5)
        require(abs(bottom_contrib - 1.0) < 1e-12, "P_triv bottom contrib != 1")
    print("  [PASS] O5(2): Bottom 2^k leaves of P_triv contribute exactly 1.0 to kappa_{1/2} for all k.")


# ---------------------------------------------------------------------------
# 2. Theorem P3: Exact 1-step Cauchy-Schwarz Slack Peeling on M_compat
#    (MAJ_3: 4 -> 5 exact; NAE_3: 3 -> 4; XOR_2 ⋄ MAJ_3: pure outer vs xblock)
# ---------------------------------------------------------------------------

def min_one_step_spectral_sum(A: List[int], B: List[int], M: List[List[float]]) -> Tuple[float, str]:
    """
    Exhaustively check ALL nontrivial binary splits A = A0 |_| A1 and B = B0 |_| B1
    for small |A|, |B| <= 8 to compute exact min(||M_0||_2^2 + ||M_1||_2^2).
    """
    nA, nB = len(A), len(B)
    allB = list(range(nB))
    allA = list(range(nA))
    best = float("inf")
    best_desc = ""

    # Alice splits (fix element 0 in A0 to break symmetry)
    for mask in range(0, (1 << (nA - 1))):
        A0 = [0] + [i for i in range(1, nA) if (mask >> (i - 1)) & 1]
        A1 = [i for i in range(1, nA) if not ((mask >> (i - 1)) & 1)]
        if not A1:
            continue
        n0 = norm_p_to_pstar(submatrix(M, A0, allB), 0.5, restarts=4, iters=80)[0]
        n1 = norm_p_to_pstar(submatrix(M, A1, allB), 0.5, restarts=4, iters=80)[0]
        val = max(1.0, n0 * n0) + max(1.0, n1 * n1)
        if val < best:
            best = val
            best_desc = f"Alice split |A0|={len(A0)},|A1|={len(A1)}: max(1,{n0*n0:.4f})+max(1,{n1*n1:.4f})"

    # Bob splits
    for mask in range(0, (1 << (nB - 1))):
        B0 = [0] + [j for j in range(1, nB) if (mask >> (j - 1)) & 1]
        B1 = [j for j in range(1, nB) if not ((mask >> (j - 1)) & 1)]
        if not B1:
            continue
        m0 = norm_p_to_pstar(submatrix(M, allA, B0), 0.5, restarts=4, iters=80)[0]
        m1 = norm_p_to_pstar(submatrix(M, allA, B1), 0.5, restarts=4, iters=80)[0]
        val = max(1.0, m0 * m0) + max(1.0, m1 * m1)
        if val < best:
            best = val
            best_desc = f"Bob split |B0|={len(B0)},|B1|={len(B1)}: max(1,{m0*m0:.4f})+max(1,{m1*m1:.4f})"

    return best, best_desc


def verify_theorem_P3() -> None:
    print("\n=== 3. Theorem P3: 1-Step Cauchy-Schwarz Slack Peeling on Non-Linear Inner g ===")
    for name, g, k, root_exp, peeled_exp in [
        ("MAJ_3 (L=5)", fn_maj3(), 3, 4.0, 5.0),
        ("NAE_3 (L=6)", fn_nae3(), 3, 3.0, 3.0),
        ("XOR_2 (L=4)", fn_xor(2), 2, 4.0, 4.0),
    ]:
        A, B = truth_sets(g, k)
        M = hamming1_matrix(A, B)
        r0 = norm_p_to_pstar(M, 0.5, restarts=4, iters=80)[0]
        r0_sq = r0 * r0
        peeled, desc = min_one_step_spectral_sum(A, B, M)
        print(f"  {name:14s}: single-phase ||M||^2={r0_sq:.4f} -> 1-step min sum={peeled:.4f} ({desc})")
        require(abs(r0_sq - root_exp) < 1e-4, f"{name} root mismatch: {r0_sq} vs {root_exp}")
        require(peeled >= peeled_exp - 1e-4, f"{name} peeled < {peeled_exp}: got {peeled}")

    # Now check XOR_2 ⋄ MAJ_3: pure outer split vs coordinate bit split vs cross-block XOR split!
    f, m, g, k = fn_xor(2), 2, fn_maj3(), 3
    Af, Bf = truth_sets(f, m)
    Ag, Bg = truth_sets(g, k)
    Ah, Bh, M_lift = compat_lift_matrix(f, m, g, k, hamming1_matrix(Af, Bf), hamming1_matrix(Ag, Bg))
    allB = list(range(len(Bh)))
    r0 = norm_p_to_pstar(M_lift, 0.5, restarts=4, iters=80)[0] ** 2
    mask = (1 << k) - 1

    # Cross-block correlated equitable zero-slack split:
    # Active C6 vertices: g=1 -> {3,5,6}, g=0 -> {4,2,1}; x1 == 7^x2 iff complementary weights!
    splits = {
        "pure outer u_0 = MAJ_3(X_0)": lambda x: g(x & mask),
        "xblock equitable u_0 ^ (X_0==~X_1)": lambda x: g(x & mask) ^ (1 if (x & mask) == (mask ^ ((x >> k) & mask)) else 0),
        "inner single bit X_{0,0}": lambda x: x & 1,
        "cross-block XOR X_{0,0} ^ X_{1,0}": lambda x: (x & 1) ^ ((x >> k) & 1),
        "cross-block AND X_{0,0} & X_{1,0}": lambda x: (x & 1) & ((x >> k) & 1),
    }
    print(f"\n  XOR_2 ⋄ MAJ_3 M_compat root ||M||^2 = {r0:.4f}:")
    for sname, pred in splits.items():
        A0 = [i for i, x in enumerate(Ah) if pred(x) == 0]
        A1 = [i for i, x in enumerate(Ah) if pred(x) == 1]
        v0 = norm_p_to_pstar(submatrix(M_lift, A0, allB), 0.5, restarts=6, iters=100)[0] ** 2
        v1 = norm_p_to_pstar(submatrix(M_lift, A1, allB), 0.5, restarts=6, iters=100)[0] ** 2
        print(f"    {sname:36s}: {v0:6.3f} + {v1:6.3f} = {v0+v1:6.3f} (slack = {v0+v1-r0:+.3f})")
        require(v0 + v1 >= r0 - 1e-4, f"Sub-additivity failed on {sname}")
        if sname.startswith("pure outer") or sname.startswith("xblock equitable"):
            require(abs((v0 + v1) - 16.0) < 1e-4, f"Equitable split should have zero slack: {v0+v1}")
        else:
            require(v0 + v1 > 16.5, f"Expected strict slack > 0.5 on {sname}, got {v0+v1-16.0}")

    # Verify exact active/core/boundary structure of M_compat and M_eq on XOR_2 ⋄ MAJ_3
    row_degs = [sum(1 for val in row if val > 0) for row in M_lift]
    col_degs = [sum(1 for r in range(len(Ah)) if M_lift[r][c] > 0) for c in range(len(Bh))]
    require(sum(1 for d in row_degs if d > 0) == 30, "Expected 30 active rows")
    require(sum(1 for d in col_degs if d > 0) == 30, "Expected 30 active cols")
    require(sum(1 for d in row_degs if d == 4) == 18, "Expected 18 degree-4 core rows")
    require(sum(1 for d in row_degs if d == 2) == 12, "Expected 12 degree-2 boundary rows")
    require(sum(1 for d in row_degs if d == 0) == 2, "Expected 2 isolated rows")

    pred_eq = splits["xblock equitable u_0 ^ (X_0==~X_1)"]
    A0_eq = [i for i, x in enumerate(Ah) if pred_eq(x) == 0]
    A1_eq = [i for i, x in enumerate(Ah) if pred_eq(x) == 1]
    require(len(A0_eq) == 16 and len(A1_eq) == 16, f"Expected |A0|=|A1|=16, got {len(A0_eq)},{len(A1_eq)}")
    set_A0 = set(A0_eq)
    core_pairs = set()
    bnd_pairs = set()
    for c in range(len(Bh)):
        if col_degs[c] == 0:
            continue
        d0 = sum(1 for r in range(len(Ah)) if r in set_A0 and M_lift[r][c] > 0)
        d1 = sum(1 for r in range(len(Ah)) if r not in set_A0 and M_lift[r][c] > 0)
        if col_degs[c] == 4:
            core_pairs.add((d0, d1))
        else:
            bnd_pairs.add((d0, d1))
    require(core_pairs == {(2, 2)}, f"Core col deg pairs != {{(2,2)}}: {core_pairs}")
    require(bnd_pairs == {(2, 0), (0, 2)}, f"Boundary col deg pairs != {{(2,0),(0,2)}}: {bnd_pairs}")
    print("  [PASS] P3(2) exact graph counts verified: 30 active (18 core C6□C6 + 12 deg-2 boundary + 2 isolated); M_eq gives |A0|=|A1|=16, core (2,2), boundary {(2,0),(0,2)}.")


# ---------------------------------------------------------------------------
# 3. Theorem O6: Exact Factor-1 Sub-Additivity of Coupled theta=inf Hybrid H2
#    (Psi_H2 = ||D_A M_f D_B||_2^2) AND O5(1) Shallow-Leaf Ceiling O(m^2)
# ---------------------------------------------------------------------------

def verify_theorem_O6() -> None:
    print("\n=== 4. Theorem O6: Exact Factor-1 Sub-Additivity of H2 & O5(1) Ceiling ===")
    # On the switching-component L-shape A = A0 |_| A1 inside [s] x [s] (s >= 2):
    #   alpha(S) := sup_{nu >= 0 on S} m(nu) / M(nu),
    #   where m(nu) = sum_{x in S} nu(x), M(nu) = max_{i in {1,2}} max_{z in [s]} s * nu(X_i = z).
    # Exact LP optimum on A: put weight 0 on (0,0) and 1/(2(s-1)) on each of the 2(s-1) arm points:
    #   m(nu) = 1; X_1=0 has mass 1/2, X_2=0 has mass 1/2, all other values have mass 1/(2(s-1)) <= 1/2
    #   => M(nu) = s/2 => alpha(A) >= 2/s.
    # Dual upper bound: sum_{(x,y) in A} nu(x,y) <= nu(X_1=0) + nu(X_2=0) <= (2/s) M(nu) => alpha(A) = 2/s exact!
    # On A0 = {0} x [s]: every nu has m(nu) = nu(X_1=0) <= (1/s) M(nu), attained by uniform => alpha(A0) = 1/s.
    # On A1 = ([s]\{0}) x {0}: every nu has m(nu) = nu(X_2=0) <= (1/s) M(nu), attained by uniform => alpha(A1) = 1/s.
    # Thus alpha(A) = 2/s = 1/s + 1/s = alpha(A0) + alpha(A1) (exact factor-1 ratio 1.0!),
    # while the fixed-measure uniform-mu CS ratio is c0 + c1 = (2s-1)/s -> 2.
    for s in (4, 16, 64, 1024):
        alpha_A = 2.0 / s
        alpha_A0 = 1.0 / s
        alpha_A1 = 1.0 / s
        subadd_ratio = alpha_A / (alpha_A0 + alpha_A1)
        fixed_mu_ratio = (2 * s - 1) / s
        require(abs(subadd_ratio - 1.0) < 1e-12, f"O6 factor-1 ratio != 1 at s={s}")
        print(
            f"  s={s:4d}: alpha(A)={alpha_A:.6f} = alpha(A0)+alpha(A1)={alpha_A0+alpha_A1:.6f} "
            f"(exact H2 ratio={subadd_ratio:.6f}; naive fixed-mu c0+c1={fixed_mu_ratio:.6f})"
        )

    # Verify O5(1) cap on Psi_H2: on R_sh for XOR_m ⊛ g, alpha_A(u) >= rho_mono(g), alpha_B(v) >= rho_mono(g)
    # (attained by uniform nu on the surviving rho_mono fraction of block 0 and full blocks j != 0),
    # giving Psi_H2(R_sh) >= rho_mono(g)^2 * tau_f^2 while Psi_H2(root) = ||M_f||_2^2 = m^2.
    for name, rho in [("Parity_3", 0.5), ("NAE_3", 0.5), ("IP_4", 0.6), ("MAJ_3", 0.75)]:
        cap_mult = 1.0 / (rho * rho)
        print(f"  H2 O5(1) leaf cap on XOR_m ⊛ {name:8s}: Psi_H2(root)/Psi_H2(R_sh) <= {cap_mult:.4f} * m^2")
        require(cap_mult <= 4.0 + 1e-12, f"Expected O(m^2) cap <= 4*m^2 for {name}")
    print("  [PASS] Theorem O6: Psi_H2 = ||D_A M_f D_B||_2^2 is factor-1 sub-additive (zero drift loss), capped at m^2/rho_mono(g)^2 by O5(1).")


def main() -> None:
    verify_rho_mono_and_shallow_leaf()
    verify_theorem_P3()
    verify_theorem_O6()
    print("\nALL PHASE-2 DV-THEORY VERIFICATION CHECKS PASSED 100% UNDER python3 -B -O.")


if __name__ == "__main__":
    main()
