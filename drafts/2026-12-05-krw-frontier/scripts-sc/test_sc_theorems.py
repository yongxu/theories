"""Unit tests verifying Theorems SC1-SC6, Target A exponent ceilings, and Target B
relaxed strong composition bounds on concrete protocols and functions.

Run with:
  python3 -B -O -m unittest drafts/2026-12-05-krw-frontier/scripts-sc/test_sc_theorems.py -v
"""
from __future__ import annotations
import math
import random
import sys
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from explore_strong_comp import (
    compose_fn,
    exact_kappa_half,
    exact_kw_small,
    khrapchenko,
    make_truth_table,
)
from verify_sc_theorems import kappa_q_triv
from dm_nonlinear_probe import (
    exact_kappa_half_subset,
    exact_random_restriction_survival_ip2r,
    exact_random_restriction_survival_maj3,
    ip_fn,
    ip_weighted_mu,
    maj3_iter2_tt,
    maj3_tt,
    sensitivity_profile,
    verify_ip_reversible_coupling,
    weighted_distribution_diagnostics,
)


class TestStrongCompositionTheorems(unittest.TestCase):
    def test_sc1_and_sc2_subrect_exponential_separation(self) -> None:
        """SC2: On A'={(u, w0) : u in g^-1(1)}, B'={(v, w1) : v in g^-1(0)} inside XOR_2 ⋄ g,
        standard KW_{XOR_2 ⋄ g} has D_std = 0, L_std = 1 while strong KW_{XOR_2} ⊛ KW_g has
        D_strong = D(g), L_strong = L(g).
        """
        for name, k, g_tt, exp_d, exp_l in [
            ("AND_2", 2, make_truth_table(2, lambda x: x[0] & x[1]), 1, 2),
            ("XOR_2", 2, make_truth_table(2, lambda x: x[0] ^ x[1]), 2, 4),
            ("MAJ_3", 3, make_truth_table(3, lambda x: 1 if sum(x) >= 2 else 0), 3, 5),
            ("XOR_3", 3, make_truth_table(3, lambda x: x[0] ^ x[1] ^ x[2]), 4, 10),
        ]:
            zeros = [x for x in range(1 << k) if g_tt[x] == 0]
            ones = [x for x in range(1 << k) if g_tt[x] == 1]
            self.assertGreaterEqual(len(zeros), 2)
            w0, w1 = zeros[0], zeros[1]
            mask_k = (1 << k) - 1
            # Encode (block0, block1) as block0 | (block1 << k)
            A_sub = tuple(u | (w0 << k) for u in ones)
            B_sub = tuple(v | (w1 << k) for v in zeros)
            f_tt = make_truth_table(2, lambda x: x[0] ^ x[1])
            comp_tt = compose_fn(2, f_tt, k, g_tt)
            for x in A_sub:
                self.assertEqual(comp_tt[x], 1)
            for y in B_sub:
                self.assertEqual(comp_tt[y], 0)

            d_std, l_std = exact_kw_small(
                2 * k, A_sub, B_sub, lambda x, y, c: ((x >> c) & 1) != ((y >> c) & 1)
            )
            self.assertEqual((d_std, l_std), (0, 1), f"Failed std collapse for {name}")

            def strong_legal(x: int, y: int, c: int, g_tt=g_tt, k=k, mask_k=mask_k) -> bool:
                if ((x >> c) & 1) == ((y >> c) & 1):
                    return False
                i = c // k
                return g_tt[(x >> (i * k)) & mask_k] != g_tt[(y >> (i * k)) & mask_k]

            d_str, l_str = exact_kw_small(2 * k, A_sub, B_sub, strong_legal)
            self.assertEqual((d_str, l_str), (exp_d, exp_l), f"Failed strong reduction for {name}")

    def test_sc3_unconditional_multiplicative_bound_and_ip(self) -> None:
        """SC3: L(KW_f ⊛ KW_g) >= Khrap(f) * kappa_{1/2}(g)^2 >= Khrap(f) * Khrap(g)
        without BalancedWitness, matching exact IP_{2r} = XOR_r ⋄ AND_2 bound (1 + 2sqrt(2)/3) r^2.
        """
        and2 = make_truth_table(2, lambda x: x[0] & x[1])
        xor2 = make_truth_table(2, lambda x: x[0] ^ x[1])
        maj3 = make_truth_table(3, lambda x: 1 if sum(x) >= 2 else 0)
        nae3 = make_truth_table(3, lambda x: 0 if (x[0] == x[1] == x[2]) else 1)

        kap_and2 = exact_kappa_half(2, and2)
        expected_kap_and2_sq = 1.0 + 2.0 * math.sqrt(2.0) / 3.0
        self.assertAlmostEqual(kap_and2 * kap_and2, expected_kap_and2_sq, places=9)

        # Verify SC3 on XOR_2 ⊛ AND_2 beats CB4's 64/15 wall and is tight to L=8
        _, _, _, kh_xor2 = khrapchenko(2, xor2)
        _, _, _, kh_and2 = khrapchenko(2, and2)
        comp_tt = compose_fn(2, xor2, 2, and2)
        _, _, _, kh_cb4 = khrapchenko(4, comp_tt)
        self.assertAlmostEqual(kh_cb4, 64.0 / 15.0, places=9)
        self.assertAlmostEqual(kh_xor2 * kh_and2, 16.0 / 3.0, places=9)
        self.assertGreater(kh_xor2 * kap_and2 * kap_and2, 7.77)
        self.assertEqual(math.ceil(kh_xor2 * kap_and2 * kap_and2), 8)

        # Verify SC3-iter(b) balancedness sharpness witness on XOR_2 ⊛ AND_2:
        # Naive 8-leaf protocol has leaf rectangles of sizes (2x1, 1x1, 3x6, 3x3) repeated twice,
        # summing to 6*10 = 60, with kappa_1/2 = 2*(sqrt(2)+1+sqrt(18)+3)/sqrt(60) = 2.493389 < 2.787694.
        leaf_dims = [(2, 1), (1, 1), (3, 6), (3, 3)] * 2
        self.assertEqual(sum(u * v for u, v in leaf_dims), 6 * 10)
        kap_naive_xor_and = sum(math.sqrt(u * v) for u, v in leaf_dims) / math.sqrt(60.0)
        self.assertAlmostEqual(kap_naive_xor_and, 2.493389, places=5)
        self.assertLess(kap_naive_xor_and, math.sqrt(kh_xor2) * kap_and2)

        # Verify kappa_{1/2}(MAJ_3)^2 > Adv(MAJ_3)^2 = 4.0 and NAE_3 > 5.73
        kap_maj3 = exact_kappa_half(3, maj3)
        kap_nae3 = exact_kappa_half(3, nae3)
        self.assertGreater(kap_maj3 * kap_maj3, 4.14)
        self.assertGreater(kap_nae3 * kap_nae3, 5.73)

    def test_sc4_quadratic_ceiling_and_renyi_conservation(self) -> None:
        """SC4: kappa_{1/2}(P_triv) <= k and unconditional Holder bound
        kappa_gamma(P_triv) <= sum_{t=0}^{k-1} 2^{(1-2*gamma)(t+1)} for ALL non-constant g.
        """
        rng = random.Random(42)
        for k in (2, 3, 4, 5, 6):
            for _ in range(25):
                tt = [rng.randint(0, 1) for _ in range(1 << k)]
                if 0 < sum(tt) < (1 << k):
                    for gamma in (0.1, 0.25, 0.5):
                        kap, _ = kappa_q_triv(k, tt, gamma)
                        upper = sum(2.0 ** ((1.0 - 2.0 * gamma) * (t + 1)) for t in range(k))
                        self.assertLessEqual(kap, upper + 1e-12)
        for gamma in (0.01, 0.1, 0.25, 0.4, 0.5):
            self.assertAlmostEqual(1.0 / (1.0 - gamma) + (1.0 - 2.0 * gamma) / (1.0 - gamma), 2.0, places=12)

    def test_target_a_explicit_cubic_ceiling(self) -> None:
        """Target A: Exact algebraic ceiling max_{T+M=N} M^2 * T = (4/27) N^3 for 1 random TT + XOR."""
        for frac in [i / 1000.0 for i in range(1, 1000)]:
            self.assertLessEqual(frac * frac * (1.0 - frac), 4.0 / 27.0 + 1e-12)
        self.assertAlmostEqual((2.0 / 3.0) ** 2 * (1.0 / 3.0), 4.0 / 27.0, places=12)

    def test_target_b_false_block_collapse_and_sc5_kl_decay(self) -> None:
        """Target B: Exact AM-GM uncovered fraction <= 2^-t / rho_g (exact <= 2^-t for balanced g),
        and sharpened SC5 support-restricted Jensen pi(E)^gamma >= exp(-gamma*B).
        """
        rng = random.Random(12345)
        k = 9
        tt = [rng.randint(0, 1) for _ in range(1 << k)]
        A = [x for x in range(1 << k) if tt[x] == 1]
        B = [x for x in range(1 << k) if tt[x] == 0]
        total = len(A) * len(B)
        rho_g = (4.0 * total) / float((1 << k) ** 2)
        for t in (2, 4, 6):
            mask = (1 << t) - 1
            cntA, cntB = {}, {}
            for x in A:
                cntA[x & mask] = cntA.get(x & mask, 0) + 1
            for y in B:
                cntB[y & mask] = cntB.get(y & mask, 0) + 1
            err = sum(cntA.get(p, 0) * cntB.get(p, 0) for p in cntA) / total
            self.assertLessEqual(err, (2.0 ** (-t)) / rho_g + 1e-12)

        # Check SC5 KL-DPI pi(E) >= exp(-D_KL(Q || pi)) and sharpened support-restricted Jensen
        n_states = 16
        for e_size in (1, 2, 4, 8, 12, 16):
            weights = [rng.random() + 0.1 for _ in range(e_size)]
            s_w = sum(weights)
            q_dist = [w / s_w for w in weights]
            pi_u = 1.0 / n_states
            kl = sum(q * math.log(q / pi_u) for q in q_dist)
            pi_e = e_size / n_states
            self.assertGreaterEqual(pi_e + 1e-12, math.exp(-kl))
            # Support-restricted Jensen: ( (1/|Z|) sum_{z in E} m_z )^gamma >= pi(E)^gamma * E_{U_E}[m_z^gamma]
            m_vals = [rng.random() for _ in range(e_size)]
            for gamma in (0.25, 0.5):
                lhs = (sum(m_vals) / n_states) ** gamma
                rhs = (pi_e ** gamma) * (sum(v ** gamma for v in m_vals) / e_size)
                self.assertGreaterEqual(lhs + 1e-12, rhs)

    def test_sc6_side_block_entropy_wall(self) -> None:
        """SC6: Fiber-conditioned side-block entropy >= (m - 1) * (d - 1) bits for balanced
        private inner blocks, beating SC5's 2 log2(d) budget and universal 2d depth ceiling.
        """
        for d in range(7, 20):
            self.assertGreater((2 - 1) * (d - 1), 2.0 * math.log2(d))
        for d in range(3, 20):
            self.assertGreater((3 - 1) * (d - 1), 2.0 * math.log2(d))
        for d in range(2, 20):
            self.assertGreater((4 - 1) * (d - 1), 2.0 * math.log2(d))
            self.assertGreaterEqual((5 - 1) * (d - 1), 2 * d)
            self.assertGreater((6 - 1) * (d - 1), 2 * d)

    def test_phase2_dm_nonlinear_and_sc3_slice(self) -> None:
        """Phase 2: Verify DM pillars on IP_{2r} and MAJ_3 / MAJ_3^{⋄2}, exact Phi_MAJ(p),
        exact reversible IP_{2r} coupling (W_rev = 2r^2), and SC3-slice bounds.
        """
        # 1. Exact reversible coupling on IP_{2r} gives W_rev == 2 r^2
        for r in (1, 2, 3, 4):
            _, w_rev = verify_ip_reversible_coupling(r)
            self.assertAlmostEqual(w_rev, 2.0 * r * r, places=9)

        # 2. Exact Phi_MAJ3(p) == (3/2)p - (1/2)p^3 and Phi_IP4(p) == 1 - (1-p)^2
        for p in (0.1, 0.25, 0.5, 0.75):
            self.assertAlmostEqual(
                exact_random_restriction_survival_maj3(p), 1.5 * p - 0.5 * (p ** 3), places=12
            )
            self.assertAlmostEqual(
                exact_random_restriction_survival_ip2r(2, p), 1.0 - (1.0 - p) ** 2, places=12
            )

        # 3. DM Lemma 1 & Lemma 3 diagnostics on MAJ_3 vs IP_4 vs Parity_3
        m3 = maj3_tt()
        sp_full = sensitivity_profile(3, m3)
        self.assertEqual(sp_full["dead_corners"], 2)
        S0, S1 = (1, 2, 4), (3, 5, 6)
        sp_slice = sensitivity_profile(3, m3, list(S0 + S1))
        self.assertEqual((sp_slice["min_s"], sp_slice["max_s"], sp_slice["dead_corners"]), (2, 2, 0))
        diag_ms = weighted_distribution_diagnostics(3, m3, {x: 1.0 / 6.0 for x in S0 + S1})
        self.assertAlmostEqual(diag_ms["max_bit_bias"], 1.0 / 3.0, places=12)
        self.assertAlmostEqual(diag_ms["min_cond_h1"], 0.0, places=12)

        diag_ip4 = weighted_distribution_diagnostics(4, ip_fn(2), ip_weighted_mu(2))
        self.assertAlmostEqual(diag_ip4["max_bit_bias"], 0.0, places=12)
        self.assertAlmostEqual(diag_ip4["avg_bit_mi"], 0.0, places=12)
        self.assertAlmostEqual(diag_ip4["min_cond_h1"], 0.0, places=12)

        # 4. SC3-slice upgrades:
        #    - AND_2 sensitive slice (1x2) -> exact kappa^2 = 2.0 (tight 2r^2 for IP_{2r}!)
        #    - MAJ_3 sensitive slice (3x3) -> exact kappa^2 = (5+sqrt(2))^2/9 = 4.571348 (XOR_2 ⊛ MAJ_3 >= 19!)
        kap_and2_slice = exact_kappa_half_subset(2, (3,), (1, 2))
        self.assertAlmostEqual(kap_and2_slice ** 2, 2.0, places=9)
        kap_maj3_slice = exact_kappa_half_subset(3, S1, S0)
        expected_maj3_slice_sq = ((5.0 + math.sqrt(2.0)) ** 2) / 9.0
        self.assertAlmostEqual(kap_maj3_slice ** 2, expected_maj3_slice_sq, places=9)
        self.assertEqual(math.ceil(4.0 * kap_maj3_slice ** 2), 19)


if __name__ == "__main__":
    unittest.main()
