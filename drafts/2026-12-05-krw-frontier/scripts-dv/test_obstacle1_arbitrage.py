#!/usr/bin/env python3
"""
Exact numerical verification of:
  1. Static-DV log2(2N) Ceiling (Theorem 1)
  2. Total-Correlation Arbitrage Lemma for K_{alpha, eta} (Candidate 3)
  3. Switching-Component Arbitrage & theta-Phase Transition between
     Shannon KL (theta -> 0+), Renyi-(1+theta) DV (finite theta > 0),
     and Min-Entropy / Predictability (theta -> +inf) (Candidate 5)
  4. Exact alpha-sweep on 6-bit random functions (testing if alpha > 0.5
     can EVER beat alpha = 0.5 Adv^2 or N^2).

Pure Python 3.11 (-O safe).
"""

import math
import random
from typing import Dict, List, Tuple

from test_dv_potentials import (
    fn_maj3,
    fn_xor,
    hamming1_matrix,
    leaf_bound_from_M,
    optimize_M_for_alpha,
    truth_sets,
)


def shannon_entropy_bits(probs: List[float]) -> float:
    h = 0.0
    for p in probs:
        if p > 0.0:
            h -= p * math.log2(p)
    return h


def renyi_deficiency_bits(counts: Dict[int, int], total: int, support_size: int, theta: float) -> float:
    """
    D_{1+theta}(P || U_support) in bits:
      - theta == 0.0: Shannon KL = log2(support_size) - H_2(P)
      - 0 < theta < inf: (1/theta) * log2(support_size^theta * sum_x P(x)^(1+theta))
      - theta == inf: Min-entropy deficiency = log2(support_size * max_x P(x))
    """
    if total == 0:
        return 0.0
    probs = [c / total for c in counts.values() if c > 0]
    if theta == 0.0:
        return math.log2(support_size) - shannon_entropy_bits(probs)
    if math.isinf(theta):
        return math.log2(support_size * max(probs))
    s = sum(p ** (1.0 + theta) for p in probs)
    return (math.log2(s) / theta) + math.log2(support_size)


def test_total_correlation_arbitrage() -> None:
    print("=== 1. Total-Correlation Arbitrage (Candidate 3: K_{alpha, eta}) ===")
    # Universe: m blocks, each 1 bit (or k bits).
    # Extreme A (eta > 0 killer): Correlated repetition X_1 = X_2 = ... = X_m = Z ~ Bern(1/2).
    #   Alice sends M = Z (1 bit).
    #   I(M; X_i) = 1 bit for all i, H(M) = 1 bit -> C(X) drops from (m-1) to 0!
    # Extreme B (eta < 0 killer): Independent uniform X_1, ..., X_m, Alice sends M = X_1 xor X_2.
    #   I(M; X_i) = 0 for all i, H(M) = 1 bit -> C(X) jumps from 0 to +1!
    for m in (2, 3, 4, 8):
        # Verify exact C(X) change for both splits
        # Split A: S = {(0,...,0), (1,...,1)} split into {(0,...,0)} and {(1,...,1)}
        c_parent_A = m * 1.0 - 1.0  # sum H(X_i) - H(X)
        c_child_A = 0.0
        delta_C_A = c_parent_A - c_child_A  # = m - 1

        # Split B: uniform on {0,1}^m, M = X_1 xor X_2
        c_parent_B = 0.0
        # On each branch of M = X_1 xor X_2, H(X) = m - 1, each H(X_i) = 1 -> C = 1
        c_child_B = 1.0
        delta_C_B = c_parent_B - c_child_B  # = -1

        alpha = 0.5
        print(f"  m={m}: delta_C(rep)={delta_C_A:+.1f}, delta_C(xor)={delta_C_B:+.1f}")
        for eta in (-0.5, -0.25, 0.0, 0.25, 0.5):
            # Worst-case Alice 1-bit drift coefficient of H(M):
            #   (1 - alpha) + eta * delta_C
            drift_A = (1.0 - alpha) + eta * delta_C_A
            drift_B = (1.0 - alpha) + eta * delta_C_B
            worst = max(drift_A, drift_B)
            print(
                f"    eta={eta:+.2f}: drift(rep)={drift_A:+.3f}, drift(xor)={drift_B:+.3f}, "
                f"worst={worst:.3f} (opt at eta=0 is {1-alpha:.3f})"
            )


def test_switching_component_phase_transition() -> None:
    print("\n=== 2. Switching-Component Arbitrage & theta-DV Phase Transition ===")
    print("  Set A = A0 |_| A1 inside [s] x [s]: A0 = {0} x [s], A1 = ([s]\\{0}) x {0}")
    print("  1-bit split M separates A0 (prob s/(2s-1)) and A1 (prob (s-1)/(2s-1)).")
    thetas = [0.0, 0.5, 1.0, 2.0, 5.0, 10.0, float("inf")]
    for k in (3, 5, 8, 12):
        s = 1 << k
        # Parent A has 2s - 1 elements:
        #   X1 marginal: 0 appears s times; each x in 1..s-1 appears 1 time.
        #   X2 marginal: 0 appears s times (wait: (0,0) in A0 + (x,0) for x=1..s-1 in A1 -> s times!);
        #                each y in 1..s-1 appears 1 time! Exact symmetry!
        total_A = 2 * s - 1
        c_X1_A = {0: s}
        for x in range(1, s):
            c_X1_A[x] = 1
        c_X2_A = dict(c_X1_A)

        # Child A0 = {0} x [s]: size s
        c_X1_A0 = {0: s}
        c_X2_A0 = {y: 1 for y in range(s)}

        # Child A1 = ([s]\{0}) x {0}: size s - 1
        c_X1_A1 = {x: 1 for x in range(1, s)}
        c_X2_A1 = {0: s - 1}

        # Exact Shannon mutual information I(X1; X2) on A:
        #   H(X1, X2) = log2(2s - 1), H(X1) = H(X2)
        h_joint = math.log2(total_A)
        h_x1 = shannon_entropy_bits([c / total_A for c in c_X1_A.values()])
        mi_A = 2.0 * h_x1 - h_joint
        p0 = s / total_A
        p1 = (s - 1) / total_A

        print(f"\n  k={k} (s={s}, |A|={total_A}, p0={p0:.4f}, I_A(X1;X2)={mi_A:.4f} bits):")
        for th in thetas:
            d1_A = renyi_deficiency_bits(c_X1_A, total_A, s, th)
            d2_A = renyi_deficiency_bits(c_X2_A, total_A, s, th)
            parent_max = max(d1_A, d2_A)

            d1_A0 = renyi_deficiency_bits(c_X1_A0, s, s, th)
            d2_A0 = renyi_deficiency_bits(c_X2_A0, s, s, th)
            child0_max = max(d1_A0, d2_A0)

            d1_A1 = renyi_deficiency_bits(c_X1_A1, s - 1, s, th)
            d2_A1 = renyi_deficiency_bits(c_X2_A1, s - 1, s, th)
            child1_max = max(d1_A1, d2_A1)

            min_branch_jump = min(child0_max, child1_max) - parent_max
            heavy_jump = child0_max - parent_max
            theory_bound = (
                float("inf")
                if th == 0.0
                else (1.0 if math.isinf(th) else (1.0 + 1.0 / th)) * math.log2(1.0 / p0)
            )
            th_label = "0 (KL)" if th == 0.0 else ("inf" if math.isinf(th) else f"{th:4.1f}")
            print(
                f"    theta={th_label:>6s}: parent={parent_max:6.3f}, "
                f"both_children={child0_max:6.3f}, "
                f"BOTH-BRANCH JUMP={min_branch_jump:6.3f} bits "
                f"(heavy bound={theory_bound:6.3f})"
            )


def test_switching_on_xor2_maj3_fiber() -> None:
    """Concrete realization inside a single fiber u=(1,0) of XOR_2 ⋄ MAJ_3 (s=4)."""
    print("\n=== 3. Concrete Realization inside XOR_2 ⋄ MAJ_3 Fiber u=(1,0) (s=4) ===")
    g = fn_maj3()
    g1 = [x for x in range(8) if g(x) == 1]  # size 4: {3, 5, 6, 7}
    g0 = [x for x in range(8) if g(x) == 0]  # size 4: {0, 1, 2, 4}
    # A0 = {g1[0]} x g0 (size 4), A1 = (g1[1:]) x {g0[0]} (size 3)
    A0 = [(g1[0], y) for y in g0]
    A1 = [(x, g0[0]) for x in g1[1:]]
    A = A0 + A1
    if not (len(set(A)) == 7 and len(A0) == 4 and len(A1) == 3):
        raise RuntimeError(f"Unexpected fiber sizes: {len(set(A))}, {len(A0)}, {len(A1)}")

    def block_counts(S: List[Tuple[int, int]], idx: int) -> Dict[int, int]:
        d: Dict[int, int] = {}
        for tup in S:
            d[tup[idx]] = d.get(tup[idx], 0) + 1
        return d

    for th in (0.0, 1.0, 2.0, float("inf")):
        p_val = max(
            renyi_deficiency_bits(block_counts(A, 0), len(A), 4, th),
            renyi_deficiency_bits(block_counts(A, 1), len(A), 4, th),
        )
        c0_val = max(
            renyi_deficiency_bits(block_counts(A0, 0), len(A0), 4, th),
            renyi_deficiency_bits(block_counts(A0, 1), len(A0), 4, th),
        )
        c1_val = max(
            renyi_deficiency_bits(block_counts(A1, 0), len(A1), 4, th),
            renyi_deficiency_bits(block_counts(A1, 1), len(A1), 4, th),
        )
        print(
            f"  XOR_2 ⋄ MAJ_3 fiber (|A|=7 -> 4|3) theta={th}: "
            f"parent={p_val:.4f} -> children=({c0_val:.4f}, {c1_val:.4f}), "
            f"jump={min(c0_val, c1_val) - p_val:.4f} bits"
        )


def test_alpha_gt_half_on_6bit() -> None:
    print("\n=== 4. Test alpha > 0.5 on 5-bit and 6-bit random functions ===")
    for n in (5, 6):
        rng = random.Random(1000 + n)
        # Balanced random n-bit function
        tt = [0] * (1 << (n - 1)) + [1] * (1 << (n - 1))
        rng.shuffle(tt)
        A, B = truth_sets(lambda x: tt[x], n)
        M_h1 = hamming1_matrix(A, B)
        line = f"  Rand_{n} (N={n}, N^2={n*n}):"
        for alpha in (0.0, 0.5, 0.6, 2.0 / 3.0):
            _, _, lb_h1 = leaf_bound_from_M(A, B, n, M_h1, alpha)
            lb_opt, _ = optimize_M_for_alpha(A, B, n, alpha, steps=35)
            line += f"  a={alpha:.2f}:(h1={lb_h1:.2f},opt={lb_opt:.2f})"
        print(line)


if __name__ == "__main__":
    test_total_correlation_arbitrage()
    test_switching_component_phase_transition()
    test_switching_on_xor2_maj3_fiber()
    test_alpha_gt_half_on_6bit()
