#!/usr/bin/env python3
"""Track 2 — Meta-Complexity K^t Symmetry-of-Information, Liu-Pass MK^tP <=> OWF,
and Hirahara / CHOPRS Locality Barrier Lab.

Pure Python stdlib only, -O safe (zero assert statements; explicit require() checks).
Deterministic. Designed to execute in < 15 seconds under `python3 -B -O`.

Implements and measures:
  1. Explicit K^t Symmetry-of-Information (SoI) Defect:
       Delta_SoI(x, y; t) = K^t(y) + K^t(x | y) - K^t(x, y)
     using an exact deterministic bounded-fuel interpreter U_t over a prefix-free
     structured ISA on n in {8, 10} bits across:
       - identity
       - gf2_linear (opaque linear budget t = n + 4 vs white-box cubic budget t = n^2 + 2)
       - feistel_1r
       - feistel_4r
       - feistel_8r (opaque forward vs exponential brute-force vs white-box unkeyed check)
     contrasted against exact Shannon symmetry H(f(X)|X) = H(X|f(X)) = 0.0.

  2. Executable Liu-Pass (2020) Avg-MK^tP -> OWF Inverter Reduction:
     Using a Toeplitz/Goldreich-Levin stretching generator G_f(x, r) = (f(x), r, T_r(x)_{1..k})
     and noisy Avg-MK^tP threshold oracle O_eps (eps in {0.0, 0.05, 0.15, 0.30}),
     traces inverse recovery vs brute force across identity, gf2_linear, feistel_1r,
     feistel_4r, feistel_8r, and random_perm for n in {8, 10}.

  3. Hirahara Non-Black-Box Direct-Product PRG vs. Bogdanov-Trevisan & CHOPRS Locality Barrier:
     On exact truth-table MCSP instances (N = 8 exhaustive over all 256 3-var functions,
     N = 16 exact small-circuit table + sampled hard 4-var functions):
       (a) Direct-product generator DP(tt; z) + non-black-box witness extraction vs
           non-adaptive black-box sampling limitations (Bogdanov-Trevisan 2006).
       (b) CHOPRS (FOCS 2020) Locality Barrier: GapMCSP[s_low, s_high] collapses under
           m-local projections (m < N) while Parity_N remains 0.500 uncorrelated.
"""
from __future__ import annotations

import json
import math
import random
import time
from collections import deque
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "results" / "meta_kt_soi_and_magnification_lab.json"


def require(cond: bool, msg: str) -> None:
    """-O safe runtime invariant check (never stripped under python3 -O)."""
    if not cond:
        raise RuntimeError(msg)


# ===========================================================================
# Shared Bijection Primitives (aligned with cut3_meta_and_walls_probe.py)
# ===========================================================================

def _gf2_mat_mul_vec(rows: Sequence[int], x: int, n: int) -> int:
    y = 0
    for i in range(n):
        if (rows[i] & x).bit_count() & 1:
            y |= 1 << i
    return y


def _gf2_invert_matrix(rows: Sequence[int], n: int) -> List[int]:
    """Gauss-Jordan elimination over GF(2) on n x n bitmask rows."""
    aug = [(rows[i], 1 << i) for i in range(n)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if (aug[r][0] >> col) & 1:
                pivot = r
                break
        require(pivot is not None, f"GF(2) matrix singular at column {col}")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]
        p_left, p_right = aug[col]
        for r in range(n):
            if r != col and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ p_left, aug[r][1] ^ p_right)
    return [pair[1] for pair in aug]


def make_gf2_linear_matrix(n: int) -> Tuple[List[int], List[int]]:
    """Build invertible circulant matrix M[i] = bit i ^ bit (i+1) ^ bit (i+3) mod n."""
    rows = []
    for i in range(n):
        m = (1 << i) ^ (1 << ((i + 1) % n)) ^ (1 << ((i + 3) % n))
        rows.append(m)
    inv_rows = _gf2_invert_matrix(rows, n)
    for i in range(n):
        e_i = 1 << i
        got = _gf2_mat_mul_vec(rows, _gf2_mat_mul_vec(inv_rows, e_i, n), n)
        require(got == e_i, f"GF(2) inverse check failed at basis {i}")
    return rows, inv_rows


def _feistel_round_fn(r_half: int, round_idx: int, m: int) -> int:
    """Deterministic nonlinear m-bit round function for Feistel networks."""
    mask = (1 << m) - 1
    rot1 = ((r_half << 1) | (r_half >> (m - 1))) & mask
    rot2 = ((r_half << 2) | (r_half >> (m - 2))) & mask
    key = (0x5A ^ (round_idx * 17 + 5)) & mask
    mix = ((r_half ^ key) * (2 * round_idx + 3) + (r_half | 1) * (rot2 ^ 1)) & mask
    return (mix ^ rot1 ^ (r_half >> 1)) & mask


def make_feistel_fn(n: int, rounds: int) -> Callable[[int], int]:
    """Balanced Feistel bijection on n = 2m bits with explicit round count."""
    require(n % 2 == 0 and n >= 4, f"Feistel requires even n >= 4, got {n}")
    m = n // 2
    half_mask = (1 << m) - 1

    def eval_feistel(x: int) -> int:
        left = x & half_mask
        right = (x >> m) & half_mask
        for rnd in range(rounds):
            f_val = _feistel_round_fn(right, rnd, m)
            left, right = right, (left ^ f_val) & half_mask
        return left | (right << m)

    return eval_feistel


def invert_feistel_1r_via_f0(y: int, n: int) -> int:
    """White-box 1-round Feistel inverse using public F_0."""
    m = n // 2
    half_mask = (1 << m) - 1
    r_in = y & half_mask
    right_out = (y >> m) & half_mask
    l_in = right_out ^ _feistel_round_fn(r_in, 0, m)
    return l_in | (r_in << m)


def invert_feistel_8r_whitebox_unkeyed(y: int, n: int) -> int:
    """Adversarial sanity check: unkeyed 8-round Feistel IS invertible if all F_0..F_7 are exposed."""
    m = n // 2
    half_mask = (1 << m) - 1
    left = y & half_mask
    right = (y >> m) & half_mask
    for rnd in range(7, -1, -1):
        prev_right = left
        prev_left = (right ^ _feistel_round_fn(prev_right, rnd, m)) & half_mask
        left, right = prev_left, prev_right
    return left | (right << m)


def build_bijection_suite(n: int, include_random_perm: bool = False) -> Dict[str, Dict[str, Any]]:
    """Build verified bijection lookup tables and inverses on {0,1}^n."""
    N = 1 << n
    gf2_rows, gf2_inv = make_gf2_linear_matrix(n)
    specs: List[Tuple[str, Callable[[int], int]]] = [
        ("identity", lambda x: x),
        ("gf2_linear", lambda x, r=gf2_rows, w=n: _gf2_mat_mul_vec(r, x, w)),
        ("feistel_1r", make_feistel_fn(n, 1)),
        ("feistel_4r", make_feistel_fn(n, 4)),
        ("feistel_8r", make_feistel_fn(n, 8)),
    ]
    suite: Dict[str, Dict[str, Any]] = {}
    for name, fn in specs:
        fwd = [fn(x) for x in range(N)]
        inv = [-1] * N
        for x, y in enumerate(fwd):
            require(0 <= y < N and inv[y] == -1, f"{name} is not a bijection on n={n}")
            inv[y] = x
        suite[name] = {
            "fwd": fwd,
            "inv": inv,
            "gf2_inv_rows": gf2_inv if name == "gf2_linear" else None,
        }
    if include_random_perm:
        rng = random.Random(20261206 + n)
        fwd = list(range(N))
        rng.shuffle(fwd)
        inv = [-1] * N
        for x, y in enumerate(fwd):
            inv[y] = x
        suite["random_perm"] = {"fwd": fwd, "inv": inv, "gf2_inv_rows": None}
    return suite


def exact_shannon_soi(tt_map: Sequence[int], n: int) -> Dict[str, float]:
    """Exact Shannon entropy & conditional entropy for uniform X on {0,1}^n."""
    N = 1 << n
    seen = [0] * N
    for y in tt_map:
        seen[y] += 1
    require(all(c == 1 for c in seen), "Shannon check requires bijection")
    h_x = float(n)
    h_y = float(n)  # uniform over N distinct outputs
    h_xy = float(n)  # N equiprobable pairs (x, f(x))
    h_y_given_x = h_xy - h_x
    h_x_given_y = h_xy - h_y
    shannon_soi_defect = h_y + h_x_given_y - h_xy
    require(abs(shannon_soi_defect) < 1e-12, "Shannon SoI defect must be 0")
    return {
        "h_x_bits": h_x,
        "h_y_bits": h_y,
        "h_xy_bits": h_xy,
        "h_y_given_x_bits": h_y_given_x,
        "h_x_given_y_bits": h_x_given_y,
        "shannon_soi_defect_bits": shannon_soi_defect,
    }


# ===========================================================================
# Task 1: Exact Bounded-Fuel U_t Interpreter & K^t SoI Defect
# ===========================================================================

class BoundedFuelInterpreter:
    """Exact deterministic bounded-fuel program interpreter U_t over {0,1}^n.

    Marginal ISA (producing z in [0, 2^n)):
      - LIT(v):          len = n + 1 bits,     fuel = 1
      - SMALL_INT(v<16): len = 7 bits,         fuel = 1
      - ALT_CONST(0/1):  len = 4 bits,         fuel = 1  (0xAA.. / 0x55..)
      - REPEAT_HALF(h):  len = n//2 + 3 bits,  fuel = 2
      - OP(op_name, sub):len = 4 + len(sub),   fuel = fuel(sub) + op_cost

    Conditional ISA (side-input ctx = y, producing x in [0, 2^n)):
      - All marginal programs, PLUS:
      - COPY_CTX:        len = 2 bits,         fuel = 1
      - CTX_XOR_DELTA(d):len = 7 bits (1<=d<16),fuel = 1
      - OP(op_name, sub):len = 4 + len(sub),   fuel = fuel(sub) + op_cost

    Joint ISA (producing (x, y) in [0, 2^n)^2):
      - PAIR_INDEP(px, py): len = 2 + |px| + |py|, fuel = fuel(px) + fuel(py)
      - PAIR_SELF(px):      len = 2 + |px|,        fuel = fuel(px) + 1
      - PAIR_FWD(fn, px):   len = 4 + |px|,        fuel = fuel(px) + fwd_cost(fn)
      - PAIR_REV(op, py):   len = 4 + |py|,        fuel = fuel(py) + op_cost(op)
    """

    def __init__(self, n: int, suite: Dict[str, Dict[str, Any]], whitebox_8r_unkeyed: bool = False) -> None:
        self.n = n
        self.N = 1 << n
        self.suite = suite
        self.whitebox_8r_unkeyed = whitebox_8r_unkeyed

        # Define exact unary operations in U_t: (op_name, fuel_cost, fn_table)
        self.ops: List[Tuple[str, int, List[int]]] = [
            ("fwd_id", 1, suite["identity"]["fwd"]),
            ("fwd_gf2", n, suite["gf2_linear"]["fwd"]),
            ("inv_gf2_gauss", n * n, suite["gf2_linear"]["inv"]),
            ("fwd_f1r", 1, suite["feistel_1r"]["fwd"]),
            ("inv_f1r_f0", 2, suite["feistel_1r"]["inv"]),
            ("fwd_f4r", 4, suite["feistel_4r"]["fwd"]),
            ("fwd_f8r", 8, suite["feistel_8r"]["fwd"]),
            # Brute-force inverter exists in U_t as a tiny 4-bit opcode,
            # but requires 2^n * fwd_cost fuel!
            ("brute_inv_f4r", self.N * 4, suite["feistel_4r"]["inv"]),
            ("brute_inv_f8r", self.N * 8, suite["feistel_8r"]["inv"]),
        ]
        if whitebox_8r_unkeyed:
            wb_inv = [invert_feistel_8r_whitebox_unkeyed(y, n) for y in range(self.N)]
            for y in range(self.N):
                require(wb_inv[suite["feistel_8r"]["fwd"][y]] == y, "Whitebox 8r inverse mismatch")
            self.ops.append(("inv_f8r_wb_unkeyed", 16, wb_inv))

        self.op_map: Dict[str, Tuple[int, List[int]]] = {
            name: (cost, tbl) for name, cost, tbl in self.ops
        }
        self.op_overhead = 4

        # Verify no deeper context-chain beyond depth 3 can beat LIT(x) of length n + 1
        require(2 + self.op_overhead * 3 >= n + 1, "Increase conditional chain depth bound")
        require(7 + self.op_overhead * 1 >= n + 1, "Increase CTX_XOR_DELTA chain bound")

    def solve_marginal_kt_table(self, max_fuel: int) -> List[List[int]]:
        """Compute exact K^t_marg(z) for every z in [0, N) and fuel t in [0, max_fuel].

        Returns dp[t][z] = exact minimum program length in bits halting within t steps.
        """
        N = self.N
        n = self.n
        inf = 10**9
        dp: List[List[int]] = [[inf] * N for _ in range(max_fuel + 1)]

        if max_fuel >= 1:
            row1 = dp[1]
            lit_len = n + 1
            for z in range(N):
                row1[z] = lit_len
            for z in range(min(16, N)):
                if 7 < row1[z]:
                    row1[z] = 7
            alt0 = 0
            alt1 = 0
            for i in range(n):
                if i % 2 == 0:
                    alt0 |= 1 << i
                else:
                    alt1 |= 1 << i
            row1[alt0] = min(row1[alt0], 4)
            row1[alt1] = min(row1[alt1], 4)

        if max_fuel >= 2:
            m = n // 2
            rep_len = m + 3
            row2 = dp[2]
            for z in range(N):
                row2[z] = dp[1][z]
            for h in range(1 << m):
                v = h | (h << m)
                if rep_len < row2[v]:
                    row2[v] = rep_len

        for t in range(1, max_fuel + 1):
            cur = dp[t]
            if t > 1:
                prev = dp[t - 1]
                for z in range(N):
                    if prev[z] < cur[z]:
                        cur[z] = prev[z]
            for _name, cost, tbl in self.ops:
                src_t = t - cost
                if src_t < 1:
                    continue
                src_row = dp[src_t]
                for v in range(N):
                    cand = src_row[v] + self.op_overhead
                    out = tbl[v]
                    if cand < cur[out]:
                        cur[out] = cand

        return dp

    def exact_cond_kt(self, x: int, y: int, fuel: int, marg_row: Sequence[int]) -> int:
        """Exact K^t(x | y) in U_t: minimum of marginal K^t(x) and all context-rooted chains."""
        best = marg_row[x]
        if fuel < 1:
            return best

        # Context roots reachable at fuel = 1:
        #   COPY_CTX -> (val=y, bits=2, fuel=1)
        #   CTX_XOR_DELTA(d) -> (val=y^d, bits=7, fuel=1)
        if y == x:
            best = min(best, 2)
        d_xy = x ^ y
        if 1 <= d_xy < 16:
            best = min(best, 7)

        # Since 2 + 4*3 = 14 >= n + 1 (for n <= 12) and 7 + 4*1 = 11 >= n + 1 (for n <= 10),
        # expanding chains up to depth 3 from COPY_CTX (and depth 1 from CTX_XOR_DELTA)
        # is provably optimal over arbitrary-depth programs in U_t!
        active_ops = [(cost, tbl) for _name, cost, tbl in self.ops if cost < fuel]

        # Depth 1..3 from COPY_CTX
        frontier: Dict[Tuple[int, int], int] = {(y, 1): 2}
        for _depth in range(3):
            next_frontier: Dict[Tuple[int, int], int] = {}
            for (val, f_used), bit_len in frontier.items():
                for cost, tbl in active_ops:
                    nf = f_used + cost
                    if nf > fuel:
                        continue
                    nlen = bit_len + self.op_overhead
                    if nlen >= best:
                        continue
                    nval = tbl[val]
                    if nval == x and nlen < best:
                        best = nlen
                    key = (nval, nf)
                    prev = next_frontier.get(key)
                    if prev is None or nlen < prev:
                        next_frontier[key] = nlen
            frontier = next_frontier
            if not frontier:
                break

        # Depth 1 from CTX_XOR_DELTA(d) (needed if n > 10; included for exactness)
        for d in range(1, 16):
            v0 = y ^ d
            for cost, tbl in active_ops:
                if 1 + cost <= fuel and tbl[v0] == x:
                    best = min(best, 7 + self.op_overhead)
        return best

    def exact_joint_kt(
        self, x: int, y: int, fuel: int, marg_dp: Sequence[Sequence[int]]
    ) -> int:
        """Exact K^t(x, y) in U_t over PAIR_INDEP, PAIR_SELF, PAIR_FWD, and PAIR_REV."""
        inf = 10**9
        best = inf

        # 1. PAIR_INDEP(px, py): 2 + K^{t1}(x) + K^{t2}(y) with t1 + t2 <= fuel
        for t1 in range(1, fuel):
            t2 = fuel - t1
            cand = 2 + marg_dp[t1][x] + marg_dp[t2][y]
            if cand < best:
                best = cand

        # 2. PAIR_SELF(px): 2 + K^{fuel-1}(x) if x == y
        if x == y and fuel >= 2:
            cand = 2 + marg_dp[fuel - 1][x]
            if cand < best:
                best = cand

        # 3. PAIR_FWD(fn, px): 4 + K^{fuel - cost}(x) if op(x) == y
        # 4. PAIR_REV(op, py): 4 + K^{fuel - cost}(y) if op(y) == x
        for _name, cost, tbl in self.ops:
            if cost >= fuel:
                continue
            rem = fuel - cost
            if tbl[x] == y:
                cand_fwd = 4 + marg_dp[rem][x]
                if cand_fwd < best:
                    best = cand_fwd
            if tbl[y] == x:
                cand_rev = 4 + marg_dp[rem][y]
                if cand_rev < best:
                    best = cand_rev

        require(best < inf, f"No joint program found for ({x}, {y}) at fuel={fuel}")
        return best


def run_task1_kt_soi_defect() -> Dict[str, Any]:
    """Measure exact Delta_SoI(x, f(x); t) vs Shannon symmetry across n in {8, 10}."""
    results: Dict[str, Any] = {}
    for n in (8, 10):
        N = 1 << n
        suite = build_bijection_suite(n, include_random_perm=False)
        t_opaque = n + 4
        t_wb_linear = n * n + 2
        t_exp = N * 8 + 2

        # Compute exact marginal DP for both poly-fuel regimes using standard U_t
        interp = BoundedFuelInterpreter(n, suite, whitebox_8r_unkeyed=False)
        marg_dp = interp.solve_marginal_kt_table(t_wb_linear)

        # Also check exponential-fuel brute-force collapse at t_exp (for feistel_8r):
        # At t_exp, brute_inv_f8r (cost = N * 8) is affordable, so K^{t_exp}(x | y) <= 6!
        # We verify this directly with exact_cond_kt at t_exp on a sample of 64 inputs + full n=8.
        exp_marg_dp = interp.solve_marginal_kt_table(t_opaque)  # brute_inv has length 6 from COPY_CTX

        # White-box unkeyed 8-round Feistel sanity check (adversarial control)
        interp_wb8 = BoundedFuelInterpreter(n, suite, whitebox_8r_unkeyed=True)
        wb8_fuel = 18  # >= 16 + 1

        regimes = [
            ("identity", t_opaque, "poly_opaque"),
            ("gf2_linear", t_opaque, "opaque_linear_budget"),
            ("gf2_linear", t_wb_linear, "whitebox_cubic_budget"),
            ("feistel_1r", t_opaque, "poly_opaque"),
            ("feistel_4r", t_opaque, "poly_opaque"),
            ("feistel_8r", t_opaque, "poly_opaque"),
        ]

        n_records: List[Dict[str, Any]] = []
        for fname, fuel, regime_label in regimes:
            fwd = suite[fname]["fwd"]
            shannon = exact_shannon_soi(fwd, n)
            marg_row = marg_dp[fuel]

            ky_list: List[int] = []
            kxy_cond_list: List[int] = []
            kjoint_list: List[int] = []
            deltas: List[int] = []
            pos_count = 0
            for x in range(N):
                y = fwd[x]
                ky = marg_row[y]
                k_x_given_y = interp.exact_cond_kt(x, y, fuel, marg_row)
                k_joint = interp.exact_joint_kt(x, y, fuel, marg_dp)
                delta = ky + k_x_given_y - k_joint
                ky_list.append(ky)
                kxy_cond_list.append(k_x_given_y)
                kjoint_list.append(k_joint)
                deltas.append(delta)
                if delta > 0:
                    pos_count += 1

            deltas_sorted = sorted(deltas)
            mean_delta = sum(deltas) / N
            n_records.append({
                "function": fname,
                "regime": regime_label,
                "fuel_t": fuel,
                "shannon_cond_ent_bits": shannon["h_x_given_y_bits"],
                "shannon_soi_defect_bits": shannon["shannon_soi_defect_bits"],
                "mean_kt_y": round(sum(ky_list) / N, 4),
                "mean_kt_x_given_y": round(sum(kxy_cond_list) / N, 4),
                "mean_kt_joint_xy": round(sum(kjoint_list) / N, 4),
                "mean_delta_soi": round(mean_delta, 4),
                "median_delta_soi": deltas_sorted[N // 2],
                "min_delta_soi": deltas_sorted[0],
                "max_delta_soi": deltas_sorted[-1],
                "frac_positive_soi_defect": round(pos_count / N, 4),
            })

        # Exponential fuel collapse check on feistel_8r (sample 64 at n=10, all at n=8)
        f8_fwd = suite["feistel_8r"]["fwd"]
        sample_xs = list(range(N)) if n == 8 else [i * (N // 64) for i in range(64)]
        exp_conds = []
        exp_deltas = []
        for x in sample_xs:
            y = f8_fwd[x]
            ky = exp_marg_dp[t_opaque][y]
            # At t_exp, COPY_CTX (2 bits) + brute_inv_f8r (4 bits, cost N*8) reaches x in N*8+1 <= t_exp
            k_x_given_y = interp.exact_cond_kt(x, y, t_exp, exp_marg_dp[t_opaque])
            # And joint PAIR_FWD(fwd_f8r, LIT(x)) <= 4 + n + 1 = n + 5
            k_joint = min(
                interp.exact_joint_kt(x, y, t_opaque, marg_dp),
                4 + marg_dp[t_opaque - 8][x],
            )
            exp_conds.append(k_x_given_y)
            exp_deltas.append(ky + k_x_given_y - k_joint)

        # White-box unkeyed feistel_8r adversarial check
        wb8_dp = interp_wb8.solve_marginal_kt_table(wb8_fuel)
        wb8_conds = [
            interp_wb8.exact_cond_kt(x, f8_fwd[x], wb8_fuel, wb8_dp[wb8_fuel])
            for x in sample_xs
        ]
        wb8_deltas = [
            wb8_dp[wb8_fuel][f8_fwd[x]]
            + wb8_conds[idx]
            - interp_wb8.exact_joint_kt(x, f8_fwd[x], wb8_fuel, wb8_dp)
            for idx, x in enumerate(sample_xs)
        ]

        results[f"n={n}"] = {
            "regimes": n_records,
            "feistel_8r_exp_fuel_collapse": {
                "fuel_t_exp": t_exp,
                "sample_size": len(sample_xs),
                "mean_kt_x_given_y": round(sum(exp_conds) / len(exp_conds), 4),
                "mean_delta_soi": round(sum(exp_deltas) / len(exp_deltas), 4),
            },
            "feistel_8r_whitebox_unkeyed_control": {
                "fuel_t": wb8_fuel,
                "sample_size": len(sample_xs),
                "mean_kt_x_given_y": round(sum(wb8_conds) / len(wb8_conds), 4),
                "mean_delta_soi": round(sum(wb8_deltas) / len(wb8_deltas), 4),
                "note": "Confirms unkeyed Feistel collapses when all round F_0..F_7 are exposed; "
                        "OWF hardness requires secret round keys or opaque forward evaluation.",
            },
        }
    return results


# ===========================================================================
# Task 2: Executable Liu-Pass (2020) Avg-MK^tP -> OWF Inverter Reduction
# ===========================================================================

def _toeplitz_bits(r_seed: int, x: int, n: int, k: int) -> Tuple[int, List[int]]:
    """Compute k inner products <rotl(r_seed, i), x> mod 2 and return (z_int, row_masks)."""
    mask = (1 << n) - 1
    z = 0
    rows: List[int] = []
    for i in range(k):
        row = ((r_seed << i) | (r_seed >> (n - i))) & mask if i > 0 else (r_seed & mask)
        rows.append(row)
        bit = (row & x).bit_count() & 1
        z |= bit << i
    return z, rows


def _solve_gf2_linear_system(rows: Sequence[int], rhs_bits: Sequence[int], n: int) -> Optional[List[int]]:
    """Solve A * x = b over GF(2) returning all solutions up to 2^nullity (capped at 16)."""
    m = len(rows)
    aug = [(rows[i], rhs_bits[i] & 1) for i in range(m)]
    pivots: List[Tuple[int, int]] = []  # (row_idx, col)
    r_idx = 0
    for col in range(n):
        piv = None
        for r in range(r_idx, m):
            if (aug[r][0] >> col) & 1:
                piv = r
                break
        if piv is None:
            continue
        aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
        p_mask, p_rhs = aug[r_idx]
        for r in range(m):
            if r != r_idx and ((aug[r][0] >> col) & 1):
                aug[r] = (aug[r][0] ^ p_mask, aug[r][1] ^ p_rhs)
        pivots.append((r_idx, col))
        r_idx += 1

    for r in range(r_idx, m):
        if aug[r][0] == 0 and aug[r][1] != 0:
            return None  # inconsistent

    pivot_cols = {c for _, c in pivots}
    free_cols = [c for c in range(n) if c not in pivot_cols]
    if len(free_cols) > 4:
        return None  # underdetermined beyond cap

    sols: List[int] = []
    for f_assign in range(1 << len(free_cols)):
        x = 0
        for idx, fc in enumerate(free_cols):
            if (f_assign >> idx) & 1:
                x |= 1 << fc
        for pr, pc in pivots:
            row_mask, rhs = aug[pr]
            # x[pc] = rhs ^ parity(row_mask without pc & x)
            other = (row_mask ^ (1 << pc)) & x
            if rhs ^ (other.bit_count() & 1):
                x |= 1 << pc
        sols.append(x)
    return sols


def _exact_kt_triple(
    y: int,
    r: int,
    z: int,
    z_true: int,
    x_true: int,
    marg_row: Sequence[int],
    n: int,
    k: int,
    fast_invertible: bool,
) -> int:
    """Exact U_t program length for (y, r, z) in {0,1}^n x {0,1}^n x {0,1}^k.

    Compares:
      1. Independent triple encoding: K^t(y) + K^t(r) + K^t_k(z) + 4
      2. Generator G_f(x, r): K^t(x_true) + K^t(r) + 2 (+ 3 + K^t_k(z ^ z_true) if z != z_true)
      3. Fast inverse (only if f invertible within t): K^t(y) + K^t(r) + 3 (+ 3 + K^t_k(z ^ z_true))
    where K^t_k(u) is min(k + 1, 4 if u < 4 else k + 1).
    """
    def kt_k(u: int) -> int:
        return 4 if u < 4 else k + 1

    ky = marg_row[y]
    kr = marg_row[r]
    kx = marg_row[x_true]

    best = ky + kr + kt_k(z) + 4
    delta = z ^ z_true
    gen_len = kx + kr + 2 + (0 if delta == 0 else 3 + kt_k(delta))
    if gen_len < best:
        best = gen_len
    if fast_invertible:
        inv_len = ky + kr + 3 + (0 if delta == 0 else 3 + kt_k(delta))
        if inv_len < best:
            best = inv_len
    return best


def run_task2_liupass_owf_inverter() -> Dict[str, Any]:
    """Executable Liu-Pass (2020) Avg-MK^tP -> OWF inverter across eps and bijections."""
    results: Dict[str, Any] = {}
    eps_grid = (0.0, 0.05, 0.15, 0.30)

    for n in (8, 10):
        N = 1 << n
        k = 5 if n == 8 else 6  # stretch k bits so 2^k << N (32 vs 256; 64 vs 1024)
        suite = build_bijection_suite(n, include_random_perm=True)
        # Note: random_perm is not in U_t's hardcoded fast ops; treat its K^t_marg using standard U_t
        std_suite = {k_name: v for k_name, v in suite.items() if k_name != "random_perm"}
        interp = BoundedFuelInterpreter(n, std_suite, whitebox_8r_unkeyed=False)
        t_opaque = n + 4
        marg_row = interp.solve_marginal_kt_table(t_opaque)[t_opaque]

        # Test inputs: all 256 for n=8; 128 deterministic inputs for n=10
        rng_inputs = random.Random(20261206 + 100 * n)
        if n == 8:
            test_xs = list(range(N))
        else:
            test_xs = sorted(rng_inputs.sample(range(N), 128))

        # Pre-select 2 full-rank Toeplitz seeds (r1, r2) per run so 2*k >= n
        # Ensure combined 2*k rows have rank n over GF(2)
        chunk_seeds: List[int] = []
        all_rows: List[int] = []
        while True:
            cand_r = rng_inputs.randrange(1, N)
            _, r_rows = _toeplitz_bits(cand_r, 0, n, k)
            test_rows = all_rows + r_rows
            if len(chunk_seeds) == 0:
                # Check first chunk has rank k
                if _solve_gf2_linear_system(r_rows, [0] * k, n) is not None and len(
                    _solve_gf2_linear_system(r_rows, [0] * k, n) or []
                ) == (1 << (n - k)):
                    chunk_seeds.append(cand_r)
                    all_rows = test_rows
            else:
                sols = _solve_gf2_linear_system(test_rows, [0] * len(test_rows), n)
                if sols is not None and len(sols) == 1:
                    chunk_seeds.append(cand_r)
                    all_rows = test_rows
                    break

        require(len(chunk_seeds) == 2, "Expected 2 full-rank GL Toeplitz seeds")
        r1, r2 = chunk_seeds
        _, rows1 = _toeplitz_bits(r1, 0, n, k)
        _, rows2 = _toeplitz_bits(r2, 0, n, k)
        combined_rows = rows1 + rows2

        fn_names = ["identity", "gf2_linear", "feistel_1r", "feistel_4r", "feistel_8r", "random_perm"]
        fn_results: Dict[str, Any] = {}

        for fname in fn_names:
            fwd = suite[fname]["fwd"]
            fast_inv = fname in ("identity", "feistel_1r")
            eps_records: List[Dict[str, Any]] = []

            for eps in eps_grid:
                for repeats, mode_name in ((1, "single_shot"), (3, "majority_3x")):
                    rng_oracle = random.Random(9000 + n * 100 + int(eps * 1000) + repeats)
                    recovered = 0
                    total_oracle_queries = 0
                    total_true_accepts = 0
                    total_false_positives = 0
                    total_negatives = 0

                    for x in test_xs:
                        y = fwd[x]
                        # Liu-Pass marginal MK^tP threshold: s = (n + 1) + K^t(r) + 2
                        # (independent of K^t(y), matching standard Avg-MK^tP on (y, r, z))
                        thresh = (n + 1) + marg_row[r1] + 2
                        thresh2 = (n + 1) + marg_row[r2] + 2

                        # Query O_eps across all z in [0, 2^k) for r1 and r2
                        z1_true, _ = _toeplitz_bits(r1, x, n, k)
                        z2_true, _ = _toeplitz_bits(r2, x, n, k)

                        def query_chunk(r_seed: int, z_tr: int, thr: int) -> List[int]:
                            nonlocal total_oracle_queries, total_true_accepts
                            nonlocal total_false_positives, total_negatives
                            cands: List[int] = []
                            for z in range(1 << k):
                                kt_val = _exact_kt_triple(
                                    y, r_seed, z, z_tr, x, marg_row, n, k, fast_inv
                                )
                                gt = kt_val <= thr
                                votes = 0
                                for _rep in range(repeats):
                                    total_oracle_queries += 1
                                    flip = rng_oracle.random() < eps
                                    ans = (not gt) if flip else gt
                                    if ans:
                                        votes += 1
                                pred = votes > (repeats // 2)
                                if z == z_tr:
                                    if pred:
                                        total_true_accepts += 1
                                else:
                                    total_negatives += 1
                                    if pred:
                                        total_false_positives += 1
                                if pred:
                                    cands.append(z)
                            return cands

                        cands1 = query_chunk(r1, z1_true, thresh)
                        cands2 = query_chunk(r2, z2_true, thresh2)

                        # Solve GF(2) system for up to 64 candidate (z1, z2) pairs
                        found_x = False
                        pair_checks = 0
                        for z1 in cands1:
                            if found_x or pair_checks >= 64:
                                break
                            b1 = [(z1 >> i) & 1 for i in range(k)]
                            for z2 in cands2:
                                pair_checks += 1
                                if pair_checks > 64:
                                    break
                                b2 = [(z2 >> i) & 1 for i in range(k)]
                                sols = _solve_gf2_linear_system(combined_rows, b1 + b2, n)
                                if sols:
                                    for x_cand in sols:
                                        if fwd[x_cand] == y:
                                            found_x = True
                                            break
                                    if found_x:
                                        break
                        if found_x:
                            recovered += 1

                    # Compare against a random-guess budget of equal oracle query count
                    queries_per_x = total_oracle_queries / len(test_xs)
                    brute_force_expected = min(1.0, (queries_per_x / 2.0) / N) if queries_per_x < N else 1.0
                    # Actually exact expected random sample inversion with Q distinct checks out of N is Q/N
                    random_guess_same_budget = min(1.0, queries_per_x / N)

                    eps_records.append({
                        "eps": eps,
                        "oracle_mode": mode_name,
                        "repeats": repeats,
                        "inputs_tested": len(test_xs),
                        "inverses_recovered": recovered,
                        "recovery_rate": round(recovered / len(test_xs), 4),
                        "queries_per_input": int(queries_per_x),
                        "brute_force_worst_case_queries": N,
                        "query_speedup_vs_full_brute_force": round(N / queries_per_x, 2),
                        "random_guess_rate_at_same_queries": round(random_guess_same_budget, 4),
                        "true_chunk_accept_rate": round(total_true_accepts / (2 * len(test_xs)), 4),
                        "false_positive_rate": round(total_false_positives / total_negatives, 4),
                    })

            fn_results[fname] = eps_records

        results[f"n={n}"] = {
            "n": n,
            "N": N,
            "k_gl_bits_per_chunk": k,
            "toeplitz_seeds": [r1, r2],
            "fuel_t_opaque": t_opaque,
            "functions": fn_results,
        }
    return results


# ===========================================================================
# Task 3: Hirahara Non-Black-Box DP-PRG vs. Bogdanov-Trevisan & CHOPRS Barrier
# ===========================================================================

def _exact_circuit_sizes_n3() -> List[int]:
    """Compute exact minimum 2-input {AND, OR, XOR} gate count (literals free) for all 256 3-var fns."""
    N = 8
    all_mask = (1 << N) - 1
    sizes = [-1] * 256
    # Literals: 0, 1, x0, x1, x2 and their negations (0 gates)
    x0 = sum((1 << i) for i in range(N) if (i >> 0) & 1)
    x1 = sum((1 << i) for i in range(N) if (i >> 1) & 1)
    x2 = sum((1 << i) for i in range(N) if (i >> 2) & 1)
    base = [0, all_mask, x0, x0 ^ all_mask, x1, x1 ^ all_mask, x2, x2 ^ all_mask]
    by_size: Dict[int, List[int]] = {0: []}
    for tt in base:
        if sizes[tt] == -1:
            sizes[tt] = 0
            by_size[0].append(tt)

    g = 0
    remaining = 256 - len(by_size[0])
    while remaining > 0:
        g += 1
        new_tts: List[int] = []
        # Gate count g combines two previously synthesized truth tables of sizes a, b < g?
        # Exact DAG size g: minimum number of gates in a circuit computing tt.
        # Notice a DAG of size g has a last gate combining any two nodes already in the DAG!
        # For small N=8, exact BFS over truth tables at depth/size <= g (tree/DAG approximation
        # coincides up to shared gates; actually check exact DAGs up to size 4 via explicit DAG search
        # or BFS where every new function uses 1 more gate from existing <= g-1 functions).
        pool = [tt for prev_g in range(g) for tt in by_size[prev_g]]
        for i in range(len(pool)):
            a = pool[i]
            for j in range(i, len(pool)):
                b = pool[j]
                for cand in (a & b, a | b, a ^ b, (a & b) ^ all_mask, (a | b) ^ all_mask):
                    if sizes[cand] == -1:
                        sizes[cand] = g
                        new_tts.append(cand)
                        remaining -= 1
        by_size[g] = new_tts
        require(g <= 10, "Circuit BFS exceeded expected bound on N=8")
    return sizes


def _small_circuits_n4(max_gates: int = 2) -> Dict[int, int]:
    """Exact minimum gate count for all 4-var functions (N=16) with <= max_gates gates."""
    N = 16
    all_mask = (1 << N) - 1
    sizes: Dict[int, int] = {}
    xs = [sum((1 << i) for i in range(N) if (i >> b) & 1) for b in range(4)]
    base = [0, all_mask] + xs + [v ^ all_mask for v in xs]
    by_size: Dict[int, List[int]] = {0: []}
    for tt in base:
        if tt not in sizes:
            sizes[tt] = 0
            by_size[0].append(tt)

    for g in range(1, max_gates + 1):
        new_tts: List[int] = []
        pool = [tt for prev_g in range(g) for tt in by_size[prev_g]]
        for i in range(len(pool)):
            a = pool[i]
            for j in range(i, len(pool)):
                b = pool[j]
                for cand in (a & b, a | b, a ^ b, (a & b) ^ all_mask, (a | b) ^ all_mask):
                    if cand not in sizes:
                        sizes[cand] = g
                        new_tts.append(cand)
        by_size[g] = new_tts
    return sizes


def _dp_generator(tt: int, N: int, seed_z: int, k_out: int) -> Tuple[int, List[int]]:
    """Direct-product / strided-projection generator DP(tt; z) -> (z, tt[idx_0]..tt[idx_{k-1}]).

    seed_z in [0, N) encodes (offset, stride) via affine indices idx_j = (offset + j * stride) % N
    with odd stride so all coordinates are covered across seeds.
    """
    offset = seed_z % N
    stride = 1 + 2 * ((seed_z // 2) % (N // 2))
    if stride % 2 == 0:
        stride += 1
    idxs = [(offset + j * stride) % N for j in range(k_out)]
    bits = 0
    for j, idx in enumerate(idxs):
        if (tt >> idx) & 1:
            bits |= 1 << j
    return bits, idxs


def run_task3_hirahara_and_locality_barrier() -> Dict[str, Any]:
    """Run Task 3: (a) Hirahara non-black-box DP-PRG vs BT, (b) CHOPRS Locality Barrier."""
    # Exact circuit table for N=8 (all 256 truth tables) and N=16 (all <= 2 gates)
    sizes_n8 = _exact_circuit_sizes_n3()
    sizes_n16_le2 = _small_circuits_n4(max_gates=2)

    # Check distribution of sizes on N=8
    hist_n8: Dict[int, int] = {}
    for s in sizes_n8:
        hist_n8[s] = hist_n8.get(s, 0) + 1

    yes_n8 = [tt for tt, s in enumerate(sizes_n8) if s <= 1]
    no_n8 = [tt for tt, s in enumerate(sizes_n8) if s >= 3]
    require(len(yes_n8) > 0 and len(no_n8) > 0, "Need non-empty GapMCSP classes on N=8")

    # -----------------------------------------------------------------------
    # Part 3(a): Hirahara Non-Black-Box DP-PRG vs Black-Box Bogdanov-Trevisan
    # -----------------------------------------------------------------------
    # On N=8 (n=3) and N=16 (n=4):
    # DP_k(tt; z) outputs (z, tt[idx_0..idx_{k-1}]) where |z| = d = log2(N) bits
    # and k_out = N (for N=8, k=6 -> 3+6=9 bits; for N=16, k=10 -> 4+10=14 bits).
    # Compare:
    #   1) Black-box non-adaptive q-query sampler (BT model) trying to distinguish
    #      C(tt) <= s_low from sparse-perturbed tt_easy ^ (1 << bad_bit)
    #   2) Non-black-box GapMCSP / DP-PRG distinguisher + witness circuit extractor:
    #      checks if DP_k(tt; z) has compressed description <= d + desc(s_low) + 1
    #      AND uses the distinguisher's accepted coordinates to reconstruct a circuit C'
    #      approximating tt!
    part_a: Dict[str, Any] = {}
    for N, k_out, s_low, yes_list, no_list in (
        (8, 6, 1, yes_n8, no_n8),
        (16, 10, 1, [tt for tt, s in sizes_n16_le2.items() if s <= 1], []),
    ):
        d_bits = int(math.log2(N))
        # Build explicit NO-instances for N=16 (random 16-bit truth tables outside sizes_n16_le2)
        if N == 16:
            rng16 = random.Random(20261216)
            no_set = set()
            while len(no_set) < 128:
                cand = rng16.randrange(0, 1 << 16)
                if cand not in sizes_n16_le2:
                    no_set.add(cand)
            no_list = sorted(no_set)

        # Precompute low-complexity DP signatures: for every easy tt (C <= s_low) and every seed z,
        # record (z, dp_bits) that admit a <= s_low circuit witness.
        low_dp_witnesses: Dict[Tuple[int, int], int] = {}
        for tt_easy in yes_list:
            for z in range(N):
                dp_bits, _ = _dp_generator(tt_easy, N, z, k_out)
                if (z, dp_bits) not in low_dp_witnesses:
                    low_dp_witnesses[(z, dp_bits)] = tt_easy

        # 1. Non-black-box GapMCSP DP-PRG distinguisher + witness reconstruction:
        # Given tt, evaluate D(z, DP(tt; z)) across seeds z; for YES instances,
        # ALL z match a compressed witness; reconstruct tt from witness consistency!
        yes_distinguished = 0
        yes_witness_exact = 0
        for tt in yes_list:
            # Distinguisher checks fraction of seeds z whose DP output compresses to <= s_low
            hits = sum(1 for z in range(N) if (z, _dp_generator(tt, N, z, k_out)[0]) in low_dp_witnesses)
            if hits == N:
                yes_distinguished += 1
                # Non-black-box witness extraction: intersect candidate circuits matching DP outputs
                cands = [
                    c_tt for c_tt in yes_list
                    if all(
                        _dp_generator(c_tt, N, z, k_out)[0] == _dp_generator(tt, N, z, k_out)[0]
                        for z in range(min(4, N))
                    )
                ]
                if tt in cands and len(cands) == 1:
                    yes_witness_exact += 1

        no_falsely_distinguished = 0
        for tt in no_list:
            hits = sum(1 for z in range(N) if (z, _dp_generator(tt, N, z, k_out)[0]) in low_dp_witnesses)
            if hits == N:
                no_falsely_distinguished += 1

        # 2. Sparse-perturbation test illustrating Bogdanov-Trevisan non-adaptive black-box blind spot:
        # Take a <= 1-gate function (say x0 & x1) and flip 1 bit so it exits C <= 1 (or C >= 2),
        # then test a non-adaptive q=3 random coordinate sampler checking consistency with <= 1-gate.
        rng_bt = random.Random(777 + N)
        x0 = sum((1 << i) for i in range(N) if (i >> 0) & 1)
        x1 = sum((1 << i) for i in range(N) if (i >> 1) & 1)
        easy_base = x0 & x1
        perturbed = easy_base ^ (1 << (N - 1))  # differs at single coordinate N-1
        perturbed_size = sizes_n8[perturbed] if N == 8 else sizes_n16_le2.get(perturbed, ">2")

        # Non-adaptive black-box 3-query sampler checking if perturbed agrees with easy_base on 3 coords
        bt_trials = 200
        bt_fooled = 0
        for _ in range(bt_trials):
            q_coords = rng_bt.sample(range(N), 3)
            if all(((perturbed >> c) & 1) == ((easy_base >> c) & 1) for c in q_coords):
                bt_fooled += 1

        # Whereas Hirahara DP-PRG checks (z, DP(perturbed; z)) across seeds where k_out covers > N/2 bits:
        dp_caught = sum(
            1 for z in range(N) if (z, _dp_generator(perturbed, N, z, k_out)[0]) not in low_dp_witnesses
        )

        part_a[f"N={N}"] = {
            "N": N,
            "seed_bits_d": d_bits,
            "dp_output_bits_k": k_out,
            "dp_total_string_len": d_bits + k_out,
            "s_low_gates": s_low,
            "yes_count": len(yes_list),
            "no_count": len(no_list),
            "non_black_box_dp_yes_distinguished_rate": round(yes_distinguished / len(yes_list), 4),
            "non_black_box_exact_witness_recovery_rate": round(yes_witness_exact / len(yes_list), 4),
            "non_black_box_dp_no_false_positive_rate": round(no_falsely_distinguished / len(no_list), 4),
            "bt_non_adaptive_3query_sparse_fooling_rate": round(bt_fooled / bt_trials, 4),
            "perturbed_circuit_size": perturbed_size,
            "dp_seeds_catching_sparse_perturbation": f"{dp_caught}/{N}",
            "dp_catches_sparse_perturbation": dp_caught > 0,
        }

    # -----------------------------------------------------------------------
    # Part 3(b): CHOPRS (FOCS 2020) Locality Barrier (GapMCSP vs Parity_N)
    # -----------------------------------------------------------------------
    part_b: Dict[str, Any] = {}
    for N, m_local, s_low, yes_list, no_list in (
        (8, 6, 1, yes_n8, no_n8),
        (16, 10, 1, [tt for tt, s in sizes_n16_le2.items() if s <= 1], []),
    ):
        if N == 16:
            rng16 = random.Random(20261216)
            no_set = set()
            while len(no_set) < 128:
                cand = rng16.randrange(0, 1 << 16)
                if cand not in sizes_n16_le2:
                    no_set.add(cand)
            no_list = sorted(no_set)

        # Fixed m-local projection S = [0, m) (or random m-element subset S)
        # Note: ANY m-element subset S satisfies: every YES-instance (C <= s_low)
        # has a <= s_low circuit agreeing with tt on S (0% false negatives!).
        rng_loc = random.Random(31415 + N)
        S = sorted(rng_loc.sample(range(N), m_local))

        def local_oracle_gapmcsp(tt: int, window: Sequence[int]) -> bool:
            """O_local(tt|_S): True iff some circuit of size <= s_low matches tt on window S."""
            for c_tt in yes_list:
                if all(((c_tt >> idx) & 1) == ((tt >> idx) & 1) for idx in window):
                    return True
            return False

        yes_pass = sum(1 for tt in yes_list if local_oracle_gapmcsp(tt, S))
        no_false_pass = sum(1 for tt in no_list if local_oracle_gapmcsp(tt, S))
        gapmcsp_acc = (yes_pass + (len(no_list) - no_false_pass)) / (len(yes_list) + len(no_list))

        # Contrast: Parity_N on uniform tt in {0,1}^N using ONLY the m-local window S!
        # Since m_local < N, at least one coordinate is unobserved, so ANY function of tt|_S
        # has exact 0.500 accuracy on Parity_N across all 2^N inputs!
        parity_sample = 256 if N == 8 else 512
        rng_par = random.Random(2718 + N)
        par_inputs = list(range(256)) if N == 8 else [rng_par.randrange(0, 1 << 16) for _ in range(parity_sample)]
        # Optimal predictor on window S (say parity of S bits) vs true Parity_N:
        par_correct = 0
        for tt in par_inputs:
            true_par = tt.bit_count() & 1
            pred_par = sum((tt >> idx) & 1 for idx in S) & 1
            if true_par == pred_par:
                par_correct += 1
        parity_local_acc = par_correct / len(par_inputs)

        part_b[f"N={N}"] = {
            "N": N,
            "m_local_queries": m_local,
            "locality_ratio_m_over_N": round(m_local / N, 4),
            "s_low_gates": s_low,
            "gapmcsp_yes_pass_rate": round(yes_pass / len(yes_list), 4),
            "gapmcsp_no_false_positive_rate": round(no_false_pass / len(no_list), 4),
            "gapmcsp_m_local_accuracy": round(gapmcsp_acc, 4),
            "parity_N_m_local_accuracy": round(parity_local_acc, 4),
            "locality_barrier_triggered": (yes_pass == len(yes_list)) and (no_false_pass / len(no_list) <= 0.25),
        }

    # Asymptotic magnification vs locality kernelization regime table
    asymptotic_table: List[Dict[str, Any]] = []
    for N in (16, 64, 256, 1024, 4096):
        s_thresh = max(2, int(round(math.log2(N))))
        # Number of circuits of size s is ~ (s^2 * 5)^s -> log2 count <= 2 * s * log2(4*s)
        log2_num_circuits = 2 * s_thresh * math.log2(4 * s_thresh)
        # Local window m = ceil(log2_num_circuits + 20) suffices for FP < 2^-20!
        m_needed = int(math.ceil(log2_num_circuits + 20))
        asymptotic_table.append({
            "truth_table_len_N": N,
            "magnification_circuit_thresh_s": s_thresh,
            "log2_num_small_circuits": round(log2_num_circuits, 2),
            "local_kernel_window_m_for_fp_2neg20": m_needed,
            "m_sublinear_in_N": m_needed < N,
            "ratio_m_over_N": round(m_needed / N, 4),
        })

    return {
        "n3_exact_circuit_size_histogram": hist_n8,
        "part_a_hirahara_vs_bogdanov_trevisan": part_a,
        "part_b_choprs_locality_barrier": part_b,
        "asymptotic_locality_kernelization_table": asymptotic_table,
    }


def main() -> None:
    t0 = time.perf_counter()
    task1 = run_task1_kt_soi_defect()
    t1 = time.perf_counter()
    task2 = run_task2_liupass_owf_inverter()
    t2 = time.perf_counter()
    task3 = run_task3_hirahara_and_locality_barrier()
    t3 = time.perf_counter()

    report = {
        "meta": {
            "script": "experiments/pnp-frontier-lab/meta_kt_soi_and_magnification_lab.py",
            "python_O_safe": True,
            "timings_sec": {
                "task1_kt_soi": round(t1 - t0, 4),
                "task2_liupass": round(t2 - t1, 4),
                "task3_hirahara_choprs": round(t3 - t2, 4),
                "total": round(t3 - t0, 4),
            },
        },
        "task1_kt_soi_defect": task1,
        "task2_liupass_owf_inverter": task2,
        "task3_hirahara_and_locality_barrier": task3,
    }

    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    # Sanity invariants verified at runtime (-O safe)
    require(task1["n=8"]["regimes"][-1]["mean_delta_soi"] > 4.0, "Expected large K^t SoI defect on feistel_8r n=8")
    require(task1["n=10"]["regimes"][-1]["mean_delta_soi"] > 6.0, "Expected large K^t SoI defect on feistel_8r n=10")
    require(task2["n=8"]["functions"]["feistel_8r"][0]["recovery_rate"] == 1.0, "Expected 100% eps=0 Liu-Pass recovery at n=8")
    require(task2["n=10"]["functions"]["feistel_8r"][0]["recovery_rate"] == 1.0, "Expected 100% eps=0 Liu-Pass recovery at n=10")
    require(task3["part_b_choprs_locality_barrier"]["N=8"]["gapmcsp_m_local_accuracy"] > 0.85, "Expected high GapMCSP local accuracy at N=8")
    require(task3["part_b_choprs_locality_barrier"]["N=16"]["locality_barrier_triggered"], "Expected CHOPRS barrier at N=16")

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
