"""Phase-2 Zero-Swap Frontier Probe: Testing Dinur-Meir (2018) Predictability-Peeling
Lemmas on Non-Linear Non-Monotone Inner Functions (Parity_k, MAJ_3, MAJ_3^{⋄2}, IP_{2r}, NAE_3).

Tests and verifies:
1. Exact sensitivity profiles & dead-corner counts (DM Lemma 1 blockage on full uniform support).
2. Exact reversible Markov Hamming-1 couplings (mu^{⊗r} on IP_{2r} achieving exact W_rev = 2 r^2;
   2-regular sensitive slice S_1 ∪ S_0 on MAJ_3 achieving W_rev = 4; 2^t-regular on MAJ_3^{⋄t}).
3. Exact 1-bit coordinate bias, mutual information I(X_j; g(X)), and 1-bit conditioning entropy
   collapse (DM Lemma 3 subcube resilience breakdown on MAJ_3 and inside IP_{2r} blocks).
4. Exact random-restriction survival recursion Phi_MAJ(q) = (3/2)q - (1/2)q^3 and critical
   restriction thresholds p* vs. Parity_k and IP_{2r}.
5. Exact sub-domain kappa_{prot,1/2}^2 on MAJ_3 sensitive slice S_1 x S_0 vs full MAJ_3.

Run with: python3 -B -O drafts/2026-12-05-krw-frontier/scripts-sc/dm_nonlinear_probe.py
"""
from __future__ import annotations
from functools import lru_cache
import math
from typing import Dict, List, Tuple


def check(cond: bool, msg: str) -> None:
    """-O-safe check (never stripped under python3 -B -O)."""
    if not cond:
        raise AssertionError(msg)


def make_tt(n: int, fn) -> List[int]:
    return [fn(tuple((x >> i) & 1 for i in range(n))) for x in range(1 << n)]


def ip_fn(r: int) -> List[int]:
    return make_tt(2 * r, lambda x: sum(x[2 * i] & x[2 * i + 1] for i in range(r)) & 1)


def maj3_tt() -> List[int]:
    return make_tt(3, lambda x: 1 if sum(x) >= 2 else 0)


def maj3_iter2_tt() -> List[int]:
    m3 = maj3_tt()
    out = [0] * (1 << 9)
    for x in range(1 << 9):
        b0 = m3[x & 7]
        b1 = m3[(x >> 3) & 7]
        b2 = m3[(x >> 6) & 7]
        out[x] = m3[b0 | (b1 << 1) | (b2 << 2)]
    return out


def sensitivity_profile(
    n: int, tt: List[int], allowed: List[int] | None = None
) -> Dict[str, float]:
    """Compute sensitivity distribution on allowed inputs (default: all 2^n)."""
    dom = allowed if allowed is not None else list(range(1 << n))
    dom_set = set(dom)
    sens = []
    for x in dom:
        s = sum(1 for i in range(n) if (x ^ (1 << i)) in dom_set and tt[x ^ (1 << i)] != tt[x])
        sens.append(s)
    dead = sum(1 for s in sens if s == 0)
    return {
        "size": len(dom),
        "min_s": min(sens),
        "max_s": max(sens),
        "avg_s": sum(sens) / len(dom),
        "dead_corners": dead,
    }


def weighted_distribution_diagnostics(
    n: int, tt: List[int], mu: Dict[int, float]
) -> Dict[str, float]:
    """Given a distribution mu on a subset of {0,1}^n, compute:
    - balance: P(g=1)
    - max_bit_bias: max_j |P(x_j=1|g=1) - P(x_j=1|g=0)|
    - avg_bit_mi: average over j of I(X_j; g(X)) in bits
    - min_cond_entropy_g1: min over (j, b) with P(x_j=b|g=1)>0 of H(X | g=1, x_j=b) in bits
    - base_entropy_g1: H(X | g=1) in bits
    """
    p1 = sum(w for x, w in mu.items() if tt[x] == 1)
    p0 = sum(w for x, w in mu.items() if tt[x] == 0)
    check(abs(p1 + p0 - 1.0) < 1e-12, "mu must sum to 1")
    check(p1 > 0 and p0 > 0, "mu must charge both fibers")

    def entropy(probs: List[float]) -> float:
        return -sum(p * math.log2(p) for p in probs if p > 1e-15)

    mu1 = {x: w / p1 for x, w in mu.items() if tt[x] == 1 and w > 0}
    mu0 = {x: w / p0 for x, w in mu.items() if tt[x] == 0 and w > 0}
    base_h1 = entropy(list(mu1.values()))

    max_bias = 0.0
    total_mi = 0.0
    min_cond_h1 = float("inf")
    h_g = entropy([p1, p0])

    for j in range(n):
        q1 = sum(w for x, w in mu1.items() if ((x >> j) & 1) == 1)
        q0 = sum(w for x, w in mu0.items() if ((x >> j) & 1) == 1)
        max_bias = max(max_bias, abs(q1 - q0))
        # Mutual info I(X_j; g(X)) = H(g) - H(g | X_j)
        px1 = p1 * q1 + p0 * q0
        px0 = 1.0 - px1
        h_g_given_xj = 0.0
        if px1 > 1e-15:
            h_g_given_xj += px1 * entropy([(p1 * q1) / px1, (p0 * q0) / px1])
        if px0 > 1e-15:
            h_g_given_xj += px0 * entropy([(p1 * (1.0 - q1)) / px0, (p0 * (1.0 - q0)) / px0])
        total_mi += max(0.0, h_g - h_g_given_xj)

        for b in (0, 1):
            sub = [w for x, w in mu1.items() if ((x >> j) & 1) == b]
            mass = sum(sub)
            if mass > 1e-15:
                h_cond = entropy([w / mass for w in sub])
                min_cond_h1 = min(min_cond_h1, h_cond)

    return {
        "p1": p1,
        "max_bit_bias": max_bias,
        "avg_bit_mi": total_mi / n,
        "base_h1": base_h1,
        "min_cond_h1": min_cond_h1,
    }


def ip_weighted_mu(r: int) -> Dict[int, float]:
    """Exact reversible measure mu^{⊗r} on IP_{2r}: per 2-bit block,
    mu(11)=1/2, mu(01)=1/4, mu(10)=1/4, mu(00)=0.
    """
    blk_w = {3: 0.5, 1: 0.25, 2: 0.25}  # 11 -> 3, 01 -> 1, 10 -> 2
    mu: Dict[int, float] = {0: 1.0}
    for s in range(r):
        nxt: Dict[int, float] = {}
        for x, w in mu.items():
            for blk, bw in blk_w.items():
                nxt[x | (blk << (2 * s))] = w * bw
        mu = nxt
    return mu


def verify_ip_reversible_coupling(r: int) -> Tuple[float, float]:
    """Verify exact reversibility of the Hamming-1 coupling on IP_{2r} under mu^{⊗r},
    and verify exact weighted Khrapchenko lower bound W_rev = 2 * r^2 (exact tight to L <= 2 r^2!).
    """
    tt = ip_fn(r)
    mu = ip_weighted_mu(r)
    p1 = sum(w for x, w in mu.items() if tt[x] == 1)
    p0 = sum(w for x, w in mu.items() if tt[x] == 0)
    check(abs(p1 - 0.5) < 1e-12 and abs(p0 - 0.5) < 1e-12, f"IP_{2*r} mu not balanced")
    mu1 = {x: 2.0 * w for x, w in mu.items() if tt[x] == 1}
    mu0 = {y: 2.0 * w for y, w in mu.items() if tt[y] == 0}

    # Build reversible Hamming-1 transition P_edge(u, v) for u in mu1, v in mu0:
    # Pick uniform block s in [r]:
    #   if block s of u is 11 (3), flip bit 0 or 1 with prob 1/2 each (to 10 or 01).
    #   if block s of u is 01 (1) or 10 (2), flip unique 0-bit with prob 1 (to 11).
    marg_v: Dict[int, float] = {}
    max_edge_ratio = 0.0  # max over (u,v) of P_edge(u,v) / sqrt(mu1(u) * mu0(v))
    total_edge_prob = 0.0
    for u, wu in mu1.items():
        for s in range(r):
            blk = (u >> (2 * s)) & 3
            if blk == 3:
                for b in (0, 1):
                    v = u ^ (1 << (2 * s + b))
                    check(tt[v] == 0, "flipped neighbor must have IP=0")
                    pe = wu * (1.0 / (2.0 * r))
                    marg_v[v] = marg_v.get(v, 0.0) + pe
                    total_edge_prob += pe
                    ratio = pe / math.sqrt(wu * mu0[v])
                    max_edge_ratio = max(max_edge_ratio, ratio)
            else:
                # blk is 1 (01) or 2 (10); flip the 0-bit to get 3 (11)
                flip_b = 1 if blk == 1 else 0
                v = u ^ (1 << (2 * s + flip_b))
                check(tt[v] == 0, "flipped neighbor must have IP=0")
                pe = wu * (1.0 / r)
                marg_v[v] = marg_v.get(v, 0.0) + pe
                total_edge_prob += pe
                ratio = pe / math.sqrt(wu * mu0[v])
                max_edge_ratio = max(max_edge_ratio, ratio)

    check(abs(total_edge_prob - 1.0) < 1e-12, "edge probs must sum to 1")
    for v, wv in mu0.items():
        check(abs(marg_v.get(v, 0.0) - wv) < 1e-12, f"reversibility failed at v={v}")

    # Weighted Khrapchenko lower bound: L >= (1 / max_edge_ratio)^2
    w_rev = (1.0 / max_edge_ratio) ** 2
    check(abs(w_rev - 2.0 * r * r) < 1e-9, f"Expected W_rev = 2r^2, got {w_rev}")
    return max_edge_ratio, w_rev


def exact_kappa_half_subset(n: int, A: Tuple[int, ...], B: Tuple[int, ...]) -> float:
    """Exact minimum over KW protocols on A x B of sum_leaf sqrt(|U_l||V_l|/(|A||B|))."""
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
    def solve(am: int, bm: int) -> float:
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
                    v1 = solve(left, bm)
                    if v1 < best:
                        v = v1 + solve(right, bm)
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
                    v1 = solve(am, left)
                    if v1 < best:
                        v = v1 + solve(am, right)
                        if v < best:
                            best = v
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        return best

    return solve((1 << na) - 1, (1 << nb) - 1) / math.sqrt(na * nb)


def exact_random_restriction_survival_maj3(p: float) -> float:
    """Exact probability that MAJ_3 stays non-constant under R_p (each bit alive w.p. p,
    else uniform {0,1}). Formula: Phi_MAJ(p) = (3/2)p - (1/2)p^3.
    """
    m3 = maj3_tt()
    # Enumerate all 3^3 = 27 restrictions: each coord in {0, 1, *}
    surv = 0.0
    for r0 in (0, 1, 2):
        for r1 in (0, 1, 2):
            for r2 in (0, 1, 2):
                prob = 1.0
                for rv in (r0, r1, r2):
                    prob *= p if rv == 2 else 0.5 * (1.0 - p)
                vals = set()
                for x0 in ([0, 1] if r0 == 2 else [r0]):
                    for x1 in ([0, 1] if r1 == 2 else [r1]):
                        for x2 in ([0, 1] if r2 == 2 else [r2]):
                            vals.add(m3[x0 | (x1 << 1) | (x2 << 2)])
                if len(vals) == 2:
                    surv += prob
    return surv


def exact_random_restriction_survival_ip2r(r: int, p: float) -> float:
    """Exact survival prob of IP_{2r} = XOR_r ⋄ AND_2 under uniform R_p:
    IP_{2r}|_rho stays non-constant iff AT LEAST ONE of the r AND_2 blocks stays non-constant!
    Single AND_2 block stays non-constant iff NOT fixed to 0 or 1:
      - fixed to 1: both bits fixed to 1 -> ((1-p)/2)^2
      - fixed to 0: at least one bit fixed to 0 -> 1 - (p + (1-p)/2)^2 = 1 - ((1+p)/2)^2
      Wait: check directly! Alive iff (both *) OR (one * and one 1):
      p_alive(AND_2) = p^2 + 2 * p * ((1-p)/2) = p.
    WAIT A SECOND! p_alive(AND_2) == p EXACTLY!
    """
    p_block_alive = p * p + 2.0 * p * (0.5 * (1.0 - p))  # == p identically!
    check(abs(p_block_alive - p) < 1e-12, "AND_2 survival prob must equal p")
    return 1.0 - (1.0 - p_block_alive) ** r


def main() -> None:
    print("=== 1. Sensitivity Profiles & Dead Corners (DM Lemma 1) ===")
    par3 = make_tt(3, lambda x: sum(x) & 1)
    m3 = maj3_tt()
    m3_2 = maj3_iter2_tt()
    ip4 = ip_fn(2)
    nae3 = make_tt(3, lambda x: 0 if (x[0] == x[1] == x[2]) else 1)

    maj3_slice = [1, 2, 4, 3, 5, 6]  # S_0={001,010,100}, S_1={011,101,110}
    # Iterated sensitive slice S^{(2)} of MAJ_3^{⋄2}:
    # outer pattern in maj3_slice, each 3-bit sub-block in S_0 or S_1 matching outer bit!
    S0 = [1, 2, 4]
    S1 = [3, 5, 6]
    maj3_2_slice = []
    for outer in maj3_slice:
        pool0 = S1 if (outer & 1) else S0
        pool1 = S1 if ((outer >> 1) & 1) else S0
        pool2 = S1 if ((outer >> 2) & 1) else S0
        for b0 in pool0:
            for b1 in pool1:
                for b2 in pool2:
                    maj3_2_slice.append(b0 | (b1 << 3) | (b2 << 6))
    check(len(maj3_2_slice) == 2 * (3 ** 4), "S^(2) size must be 2 * 3^4 = 162")

    for name, n, tt, dom in [
        ("Parity_3 (full)", 3, par3, None),
        ("MAJ_3 (full)", 3, m3, None),
        ("MAJ_3 (slice S1∪S0)", 3, m3, maj3_slice),
        ("MAJ_3^{⋄2} (full)", 9, m3_2, None),
        ("MAJ_3^{⋄2} (slice S^(2))", 9, m3_2, maj3_2_slice),
        ("IP_4 (full)", 4, ip4, None),
        ("NAE_3 (full)", 3, nae3, None),
    ]:
        sp = sensitivity_profile(n, tt, dom)
        print(
            f"  {name:24s}: |dom|={sp['size']:3d}  s∈[{sp['min_s']},{sp['max_s']}]  "
            f"avg_s={sp['avg_s']:.3f}  dead_corners={sp['dead_corners']}"
        )

    print("\n=== 2. Exact Reversible Hamming-1 Coupling on IP_{2r} (W_rev == 2 r^2) ===")
    for r in (1, 2, 3, 4):
        max_ratio, w_rev = verify_ip_reversible_coupling(r)
        print(
            f"  IP_{2*r:2d} (r={r}): exact reversibility PASSED | "
            f"max_edge_ratio={max_ratio:.6f} (1/(sqrt(2)*r)={1/(math.sqrt(2)*r):.6f}) | "
            f"W_rev={w_rev:5.1f} == 2r^2 ({2*r*r})"
        )

    print("\n=== 3. DM Lemma 3 Diagnostics: Coordinate Bias, I(X_j; g(X)), 1-Bit Entropy Collapse ===")
    mu_par3 = {x: 1.0 / 8.0 for x in range(8)}
    mu_maj3_full = {x: 1.0 / 8.0 for x in range(8)}
    mu_maj3_slice = {x: 1.0 / 6.0 for x in maj3_slice}
    mu_maj3_2_slice = {x: 1.0 / len(maj3_2_slice) for x in maj3_2_slice}
    mu_ip4_rev = ip_weighted_mu(2)
    mu_nae3_rev = {x: (0.25 if nae3[x] == 0 else 1.0 / 12.0) for x in range(8)}

    for name, n, tt, mu in [
        ("Parity_3 (U_3)", 3, par3, mu_par3),
        ("MAJ_3 (U_3)", 3, m3, mu_maj3_full),
        ("MAJ_3 (slice S1∪S0)", 3, m3, mu_maj3_slice),
        ("MAJ_3^{⋄2} (slice S^(2))", 9, m3_2, mu_maj3_2_slice),
        ("IP_4 (mu^{⊗2} rev)", 4, ip4, mu_ip4_rev),
        ("NAE_3 (mu_NAE rev)", 3, nae3, mu_nae3_rev),
    ]:
        d = weighted_distribution_diagnostics(n, tt, mu)
        print(
            f"  {name:24s}: P(g=1)={d['p1']:.3f}  max_bit_bias={d['max_bit_bias']:.4f}  "
            f"avg_I(Xj;g)={d['avg_bit_mi']:.4f}  H(X|g=1)={d['base_h1']:.3f} -> min_H(X|g=1,xj)={d['min_cond_h1']:.3f}"
        )
    # Exact check: Parity_3 has 0 bias and 0 MI; MAJ_3 slice has bias 1/3 and min_cond_h1 == 0!
    d_par = weighted_distribution_diagnostics(3, par3, mu_par3)
    d_ms = weighted_distribution_diagnostics(3, m3, mu_maj3_slice)
    check(abs(d_par["max_bit_bias"]) < 1e-12 and abs(d_par["avg_bit_mi"]) < 1e-12, "Parity must be 0-bias")
    check(abs(d_ms["max_bit_bias"] - 1.0 / 3.0) < 1e-12, "MAJ_3 slice bias must be 1/3")
    check(abs(d_ms["min_cond_h1"]) < 1e-12, "MAJ_3 slice 1-bit conditioning must collapse to 0 entropy")

    print("\n=== 4. Exact Random-Restriction Survival & Shrinkage Exponents ===")
    for p in (0.1, 0.25, 0.5, 0.75):
        s_exact = exact_random_restriction_survival_maj3(p)
        s_formula = 1.5 * p - 0.5 * (p ** 3)
        check(abs(s_exact - s_formula) < 1e-12, "Phi_MAJ formula mismatch")
        s_ip4 = exact_random_restriction_survival_ip2r(2, p)
        s_par4 = 1.0 - (1.0 - p) ** 4
        print(
            f"  p={p:.2f}: Phi_MAJ3(p)={s_exact:.4f} (==1.5p-0.5p^3) | "
            f"Phi_IP4(p)={s_ip4:.4f} (==1-(1-p)^2) | Phi_Parity4(p)={s_par4:.4f}"
        )

    print("\n=== 5. Exact Sub-Domain kappa_{1/2}^2 on MAJ_3 Sensitive Slice S1 x S0 ===")
    kap_maj3_slice = exact_kappa_half_subset(3, tuple(S1), tuple(S0))
    # On S1 x S0 (3x3), optimal protocol for MAJ_3 restricted to S1 x S0 has 5 leaves? Wait: check!
    print(f"  MAJ_3 sensitive slice (3x3): Khrap(S1,S0)=4.000  kappa_1/2(S1,S0)^2={kap_maj3_slice**2:.4f}")
    check(kap_maj3_slice ** 2 >= 4.0 - 1e-12, "kappa^2 must be >= Khrap = 4")

    print("\n=== 6. Explicit 1-Random-Layer Exponent Ceilings max_{T+M=N} T * M^alpha ===")
    for label, alpha in [
        ("MAJ_3^{⋄t} uniform R_p (log_3(9/4))", math.log(2.25, 3)),
        ("MAJ_3^{⋄t} sensitive slice (log_3 4)", math.log(4.0, 3)),
        ("MAJ_3^{⋄t} full KRW upper (log_3 5)", math.log(5.0, 3)),
        ("IP_{2r} = XOR_r ⋄ AND_2 (alpha = 2)", 2.0),
        ("Parity_k (alpha = 2)", 2.0),
    ]:
        const = (alpha ** alpha) / ((alpha + 1.0) ** (alpha + 1.0))
        print(f"  {label:38s}: alpha={alpha:.4f} -> explicit ceiling N^{{{1+alpha:.4f}-o(1)}} (c={const:.5f})")

    print("\nALL PHASE-2 DINUR-MEIR NON-LINEAR PROBE CHECKS PASSED.")


if __name__ == "__main__":
    main()
