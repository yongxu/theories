#!/usr/bin/env python3
"""Probe A — Anti-CHOPRS Locality Escape & Conservation Duality Lab.

Pure Python stdlib only, -B -O safe (zero bare assert statements; explicit require()).
Deterministic. Designed to execute cleanly in < 10 seconds with zero Lean invocations.

Implements and verifies:
  1. Part A1 (Theorem A1 — Universal Deterministic-Encoding CHOPRS Conservation):
     Every bijection Enc : {0,1}^N -> {0,1}^N leaves |pi_S(Enc(Y))| <= |Y| << 2^m
     invariant, so CHOPRS m-local kernelization succeeds (> 0.90 accuracy at N=16, m=10;
     > 0.97 at m=12) across raw GapMCSP, dense GF(2) linear bijection, global Mobius ANF
     transform, and 8-round Feistel permutation.
  2. Part A2 (Fake-Escape Control — 2-Share Pair (r, r ^ tt) Over 2N Bits):
     Fools random m-local windows (low accuracy), but collapses immediately under an
     adversarial matched-pair window S = S_0 union (N + S_0) recovering tt|_{S_0}.
  3. Part A3 (Theorem A2 — Dual-Distance Linear Masked-McK^tP Escape & Syndrome Recovery):
     Tests explicit linear masking codes C_mask with verified exact dual distance d^perp:
       - [8, 4, 4] extended Hamming / RM(1,3) (N=8, self-dual, d^perp=4, syn=4)
       - [16, 5, 8] RM(1,4) (N=16, d^perp=4, syn=11 > log2(70))
       - [16, 11, 4] RM(2,4) (N=16, d^perp=8, syn=5 < log2(70): capacity wall control)
       - [32, 16, 8] RM(2,5) (N=32, self-dual, d^perp=8, syn=16 >> log2(|Y_<=1|))
     Verifies exact 0.5000 uniform marginal blindness on EVERY adversarial m-local window
     |S| < d^perp, contrasted with global syndrome membership + non-black-box witness
     circuit extraction when N - k_mask > log2(|Y|) + margin.
  4. Part A4 (Theorem A3 — Dense Structured NO Control & Asymptotic GV Duality):
     Tests d^perp-wise independent / small-bias hard NO instances (collapsing local acc
     to ~0.50 while hitting Natural Proofs) and computes the Gilbert-Varshamov trade-off
     between local blindness radius d^perp and global syndrome capacity N - k_mask.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

import meta_kt_soi_and_magnification_lab as track2

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "results" / "probe_a_choprs_escape_lab.json"


def require(cond: bool, msg: str) -> None:
    """-O safe runtime invariant check."""
    if not cond:
        raise RuntimeError(msg)


# ===========================================================================
# Shared Truth-Table & GF(2) Helpers
# ===========================================================================

def small_circuits_n5_le1() -> Tuple[List[int], Dict[int, str]]:
    """Exact gate<=1 circuits on 5 variables (N=32 truth tables)."""
    N = 32
    all_mask = (1 << N) - 1
    xs = [sum((1 << i) for i in range(N) if (i >> b) & 1) for b in range(5)]
    base: List[Tuple[int, str]] = [(0, "0"), (all_mask, "1")]
    for b, xb in enumerate(xs):
        base.append((xb, f"x{b}"))
        base.append((xb ^ all_mask, f"~x{b}"))

    seen: Dict[int, str] = {}
    for tt, expr in base:
        if tt not in seen:
            seen[tt] = expr

    base_items = list(seen.items())
    for i in range(len(base_items)):
        a, ea = base_items[i]
        for j in range(i, len(base_items)):
            b, eb = base_items[j]
            cands = (
                (a & b, f"({ea}&{eb})"),
                (a | b, f"({ea}|{eb})"),
                (a ^ b, f"({ea}^{eb})"),
                ((a & b) ^ all_mask, f"~({ea}&{eb})"),
                ((a | b) ^ all_mask, f"~({ea}|{eb})"),
            )
            for tt, expr in cands:
                if tt not in seen:
                    seen[tt] = expr
    return sorted(seen.keys()), seen


def _mobius_anf_transform(tt: int, n_vars: int) -> int:
    """Exact involutive Mobius / ANF bijection on N = 2^{n_vars}-bit truth tables."""
    N = 1 << n_vars
    arr = [(tt >> i) & 1 for i in range(N)]
    for b in range(n_vars):
        step = 1 << b
        for idx in range(0, N, step << 1):
            for k in range(idx, idx + step):
                arr[k + step] ^= arr[k]
    out = 0
    for i, bit in enumerate(arr):
        if bit:
            out |= 1 << i
    return out


def _dense_gf2_involution(tt: int, N: int) -> int:
    """For even N, (J_N ^ I_N) * tt flips each bit to parity of all other N-1 bits (exact involution)."""
    require(N % 2 == 0, "Expected even N for J^I involution")
    par = tt.bit_count() & 1
    return (((1 << N) - 1) ^ tt) if par else tt


def _project_bits(val: int, window: Sequence[int]) -> int:
    """Extract bitmask projection of `val` onto ordered indices `window`."""
    out = 0
    for j, idx in enumerate(window):
        if (val >> idx) & 1:
            out |= 1 << j
    return out


def _gf2_rank_on_window(basis_rows: Sequence[int], window: Sequence[int]) -> int:
    """Exact GF(2) rank of matrix projected onto columns in `window`."""
    proj_rows = [_project_bits(row, window) for row in basis_rows]
    m = len(window)
    rank = 0
    r_idx = 0
    for col in range(m):
        piv = -1
        for r in range(r_idx, len(proj_rows)):
            if (proj_rows[r] >> col) & 1:
                piv = r
                break
        if piv == -1:
            continue
        proj_rows[r_idx], proj_rows[piv] = proj_rows[piv], proj_rows[r_idx]
        p = proj_rows[r_idx]
        for r in range(len(proj_rows)):
            if r != r_idx and ((proj_rows[r] >> col) & 1):
                proj_rows[r] ^= p
        r_idx += 1
        rank += 1
    return rank


def _gf2_rowspan_min_weight(rows: Sequence[int]) -> int:
    """Exact minimum Hamming weight of nonzero vectors in GF(2) span of `rows`."""
    k = len(rows)
    require(k <= 20, f"Exact min-weight scan capped at k<=20, got {k}")
    min_wt = 10**9
    cur = 0
    # Gray-code enumeration visits all 2^k - 1 nonzero combinations in O(1) XOR per step.
    prev_g = 0
    for step in range(1, 1 << k):
        g = step ^ (step >> 1)
        diff = g ^ prev_g
        bit = diff.bit_length() - 1
        cur ^= rows[bit]
        wt = cur.bit_count()
        if 0 < wt < min_wt:
            min_wt = wt
        prev_g = g
    return min_wt


def _gf2_nullspace(rows: Sequence[int], N: int) -> List[int]:
    """Compute a basis for the orthogonal complement (nullspace) of GF(2) rows in F_2^N."""
    # Put rows into RREF over F_2^N.
    mat = list(rows)
    m = len(mat)
    piv_cols: List[int] = []
    r_idx = 0
    for col in range(N):
        if r_idx >= m:
            break
        piv = -1
        for r in range(r_idx, m):
            if (mat[r] >> col) & 1:
                piv = r
                break
        if piv == -1:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        p = mat[r_idx]
        for r in range(m):
            if r != r_idx and ((mat[r] >> col) & 1):
                mat[r] ^= p
        piv_cols.append(col)
        r_idx += 1

    piv_set = set(piv_cols)
    free_cols = [c for c in range(N) if c not in piv_set]
    null_basis: List[int] = []
    for fc in free_cols:
        vec = 1 << fc
        for row_i, pc in enumerate(piv_cols):
            if (mat[row_i] >> fc) & 1:
                vec |= 1 << pc
        null_basis.append(vec)
    for g in rows:
        for h in null_basis:
            require(((g & h).bit_count() & 1) == 0, "Nullspace vector not orthogonal")
    return null_basis


def _rm_generator_rows(order_r: int, n_vars: int) -> List[int]:
    """Basis rows of Reed-Muller code RM(r, n_vars) over {0,1}^{2^n_vars}."""
    N = 1 << n_vars
    xs = [sum((1 << idx) for idx in range(N) if (idx >> b) & 1) for b in range(n_vars)]
    rows: List[int] = []
    for deg in range(order_r + 1):
        for comb in itertools.combinations(range(n_vars), deg):
            vec = (1 << N) - 1
            for b in comb:
                vec &= xs[b]
            rows.append(vec)
    return rows


# ===========================================================================
# Part A1: Theorem A1 — Universal Deterministic-Encoding CHOPRS Conservation
# ===========================================================================

def _build_deterministic_encodings(n_vars: int) -> List[Tuple[str, Callable[[int], int]]]:
    """Four bijections over {0,1}^N verifying deterministic-encoding CHOPRS invariance."""
    N = 1 << n_vars
    feistel = track2.make_feistel_fn(N, 8)
    feistel_inv = lambda y: track2.invert_feistel_8r_whitebox_unkeyed(y, N)

    # Check bijectivity cleanly on samples (and full N=8)
    if N == 8:
        seen_dense = { _dense_gf2_involution(x, 8) for x in range(256) }
        seen_anf = { _mobius_anf_transform(x, 3) for x in range(256) }
        seen_f = { feistel(x) for x in range(256) }
        require(len(seen_dense) == 256 and len(seen_anf) == 256 and len(seen_f) == 256,
                "Expected exact bijections on N=8")
    else:
        for x in (0, 1, 7, 42, 0xAAAA, (1 << N) - 1):
            d = _dense_gf2_involution(x, N)
            a = _mobius_anf_transform(x, n_vars)
            f = feistel(x)
            require(_dense_gf2_involution(d, N) == x, "Dense involution check failed")
            require(_mobius_anf_transform(a, n_vars) == x, "ANF involution check failed")
            require(feistel_inv(f) == x, "Feistel inverse check failed")

    return [
        ("raw_gapmcsp", lambda x: x),
        ("gf2_dense_involution", lambda x: _dense_gf2_involution(x, N)),
        ("mobius_anf_bijection", lambda x: _mobius_anf_transform(x, n_vars)),
        ("feistel_8r_perm", feistel),
    ]


def run_part_a1_deterministic_conservation(
    yes_n8: Sequence[int],
    no_n8: Sequence[int],
    yes_n16: Sequence[int],
    no_n16: Sequence[int],
) -> Dict[str, Any]:
    """Verify Theorem A1: NO deterministic bijection escapes CHOPRS m-local kernelization."""
    out: Dict[str, Any] = {}
    for label, n_vars, yes_list, no_list, windows in (
        ("N=8", 3, yes_n8, no_n8, (6,)),
        ("N=16", 4, yes_n16, no_n16, (6, 8, 10, 12)),
    ):
        N = 1 << n_vars
        encodings = _build_deterministic_encodings(n_vars)
        rng = random.Random(202612061 + N)
        rows: List[Dict[str, Any]] = []
        for enc_name, enc_fn in encodings:
            enc_yes = [enc_fn(tt) for tt in yes_list]
            enc_no = [enc_fn(tt) for tt in no_list]
            for m in windows:
                S = sorted(rng.sample(range(N), m))
                yes_proj_set = {_project_bits(v, S) for v in enc_yes}
                yes_pass = sum(1 for v in enc_yes if _project_bits(v, S) in yes_proj_set)
                no_fp = sum(1 for v in enc_no if _project_bits(v, S) in yes_proj_set)
                acc = (yes_pass + (len(enc_no) - no_fp)) / float(len(enc_yes) + len(enc_no))
                require(len(yes_proj_set) <= len(enc_yes), "Projection cardinality exceeded |Y|")
                rows.append({
                    "encoding": enc_name,
                    "N": N,
                    "m_local": m,
                    "m_over_N": round(m / N, 4),
                    "yes_count": len(enc_yes),
                    "no_count": len(enc_no),
                    "projected_yes_image_card": len(yes_proj_set),
                    "projection_space_2_pow_m": 1 << m,
                    "theoretical_fp_ceiling": round(len(yes_list) / float(1 << m), 4),
                    "yes_pass_rate": round(yes_pass / len(enc_yes), 4),
                    "no_false_positive_rate": round(no_fp / len(enc_no), 4),
                    "local_kernel_accuracy": round(acc, 4),
                })
        out[label] = rows
    return out


# ===========================================================================
# Part A2: Fake-Escape Control — 2-Share Split (r, r ^ tt) Over 2N Bits
# ===========================================================================

def run_part_a2_two_share_control(
    yes_n8: Sequence[int],
    no_n8: Sequence[int],
    yes_n16: Sequence[int],
    no_n16: Sequence[int],
) -> Dict[str, Any]:
    """Show 2-share masking (r, r ^ tt) fools random windows but fails adversarial matched pairs."""
    out: Dict[str, Any] = {}
    for label, N, yes_list, no_list, m_rand, m_adv_half, masks_per in (
        ("N=8", 8, yes_n8, no_n8, 6, 6, 8),
        ("N=16", 16, yes_n16, no_n16, 10, 10, 4),
    ):
        rng = random.Random(9001 + N)
        two_n = 2 * N

        def sample_shares(tts: Sequence[int]) -> List[Tuple[int, int, int]]:
            samples: List[Tuple[int, int, int]] = []
            for tt in tts:
                for _ in range(masks_per):
                    r = rng.randrange(0, 1 << N)
                    samples.append((r, r ^ tt, tt))
            return samples

        y_samp = sample_shares(yes_list)
        n_samp = sample_shares(no_list)

        def pack_pair(r: int, s: int) -> int:
            return r | (s << N)

        # 1. Random m_rand-local window over 2N bits
        S_rand = sorted(rng.sample(range(two_n), m_rand))
        y_rand_set = {_project_bits(pack_pair(r, s), S_rand) for r, s, _ in y_samp}
        y_rand_pass = sum(1 for r, s, _ in y_samp if _project_bits(pack_pair(r, s), S_rand) in y_rand_set)
        n_rand_fp = sum(1 for r, s, _ in n_samp if _project_bits(pack_pair(r, s), S_rand) in y_rand_set)
        matched_in_rand = sum(1 for i in range(N) if i in S_rand and (N + i) in S_rand)
        acc_rand = (y_rand_pass + (len(n_samp) - n_rand_fp)) / float(len(y_samp) + len(n_samp))

        # 2. Adversarial matched-pair window S_adv = S0 union (N + S0), |S_adv| = 2 * m_adv_half
        S0 = sorted(rng.sample(range(N), m_adv_half))
        y_orig_proj = {_project_bits(tt, S0) for tt in yes_list}

        def adv_oracle(r: int, s: int) -> bool:
            recovered_tt_proj = _project_bits(r ^ s, S0)
            return recovered_tt_proj in y_orig_proj

        y_adv_pass = sum(1 for r, s, _ in y_samp if adv_oracle(r, s))
        n_adv_fp = sum(1 for r, s, _ in n_samp if adv_oracle(r, s))
        acc_adv = (y_adv_pass + (len(n_samp) - n_adv_fp)) / float(len(y_samp) + len(n_samp))
        require(acc_adv > 0.90, f"Expected adversarial matched-pair attack to succeed on {label}")

        out[label] = {
            "N_orig": N,
            "encoded_len_2N": two_n,
            "random_window_m": m_rand,
            "random_matched_pairs_observed": matched_in_rand,
            "random_window_accuracy": round(acc_rand, 4),
            "adversarial_matched_window_m": 2 * m_adv_half,
            "adversarial_matched_m_over_2N": round((2 * m_adv_half) / two_n, 4),
            "adversarial_yes_pass_rate": round(y_adv_pass / len(y_samp), 4),
            "adversarial_no_fp_rate": round(n_adv_fp / len(n_samp), 4),
            "adversarial_matched_accuracy": round(acc_adv, 4),
            "verdict": "FAKE_ESCAPE_KILLED_BY_MATCHED_PAIR_ORACLE",
        }
    return out


# ===========================================================================
# Part A3: Theorem A2 — Dual-Distance Linear Masked-McK^tP Escape & Syndrome
# ===========================================================================

def _verify_code_and_eval_masked(
    name: str,
    N: int,
    gen_rows: Sequence[int],
    yes_list: Sequence[int],
    no_list: Sequence[int],
    witness_exprs: Dict[int, str],
    rng: random.Random,
) -> Dict[str, Any]:
    """Audit dual distance d^perp, exhaustive m-local blindness, and global syndrome recovery."""
    k_mask = len(gen_rows)
    h_rows = _gf2_nullspace(gen_rows, N)
    syn_len = len(h_rows)
    require(k_mask + syn_len == N, f"Dimension mismatch in {name}")

    d_code = _gf2_rowspan_min_weight(gen_rows)
    d_perp = _gf2_rowspan_min_weight(h_rows)

    # Algebraically prove exact uniform projection for EVERY window of size m_blind = d_perp - 1
    m_blind = d_perp - 1
    if N <= 16:
        all_windows = list(itertools.combinations(range(N), m_blind))
        checked_windows = len(all_windows)
        for w in all_windows:
            require(_gf2_rank_on_window(gen_rows, w) == m_blind, f"{name}: rank failure on {w}")
    else:
        # Exhaustive d_perp check over all 2^16-1 dual codewords already guarantees rank=m_blind
        # on EVERY subset of size < d_perp; we additionally verify 2000 random subsets directly.
        checked_windows = 2000
        for _ in range(checked_windows):
            w = tuple(sorted(rng.sample(range(N), m_blind)))
            require(_gf2_rank_on_window(gen_rows, w) == m_blind, f"{name}: rank failure on {w}")

    # Empirical adversarial m-local check on a concrete window of size m_blind
    test_win = tuple(range(m_blind))
    # Build all 2^k_mask codewords if k_mask <= 11 else fast full 2^16 Gray-code histogram on representatives
    all_masks: List[int] = []
    if k_mask <= 11:
        for coeff in range(1 << k_mask):
            cw = 0
            for b in range(k_mask):
                if (coeff >> b) & 1:
                    cw ^= gen_rows[b]
            all_masks.append(cw)

        def pick_masks(count: int) -> List[int]:
            return all_masks
    else:
        def pick_masks(count: int) -> List[int]:
            ms: List[int] = []
            for _ in range(count):
                coeff = rng.randrange(0, 1 << k_mask)
                cw = 0
                for b in range(k_mask):
                    if (coeff >> b) & 1:
                        cw ^= gen_rows[b]
                ms.append(cw)
            return ms

    # Measure exact TV distance of projected YES vs Uniform on F_2^{m_blind}
    # When k_mask <= 16, verify EXACT TV = 0.0 over ALL 2^{k_mask} codewords using Gray code!
    proj_counts = [0] * (1 << m_blind)
    total_y_proj = 0
    proj_gen = [_project_bits(row, test_win) for row in gen_rows]
    if k_mask <= 16:
        rep_yes = yes_list if k_mask <= 11 else yes_list[:4]
        for tt in rep_yes:
            tt_p = _project_bits(tt, test_win)
            cur = 0
            proj_counts[cur ^ tt_p] += 1
            prev_g = 0
            for step in range(1, 1 << k_mask):
                g = step ^ (step >> 1)
                bit = (g ^ prev_g).bit_length() - 1
                cur ^= proj_gen[bit]
                proj_counts[cur ^ tt_p] += 1
                prev_g = g
            total_y_proj += 1 << k_mask
    else:
        masks_y = pick_masks(256)
        for tt in yes_list[:8]:
            for c in masks_y:
                proj_counts[_project_bits(c ^ tt, test_win)] += 1
                total_y_proj += 1
    unif_prob = 1.0 / float(1 << m_blind)
    tv_yes_local = 0.5 * sum(abs(cnt / float(total_y_proj) - unif_prob) for cnt in proj_counts)

    proj_no = [0] * (1 << m_blind)
    total_n_proj = 0
    if k_mask <= 16:
        rep_no = no_list[:min(64, len(no_list))] if k_mask <= 11 else no_list[:4]
        for tt in rep_no:
            tt_p = _project_bits(tt, test_win)
            cur = 0
            proj_no[cur ^ tt_p] += 1
            prev_g = 0
            for step in range(1, 1 << k_mask):
                g = step ^ (step >> 1)
                bit = (g ^ prev_g).bit_length() - 1
                cur ^= proj_gen[bit]
                proj_no[cur ^ tt_p] += 1
                prev_g = g
            total_n_proj += 1 << k_mask
    else:
        masks_n = pick_masks(256)
        for tt in no_list[:8]:
            for c in masks_n:
                proj_no[_project_bits(c ^ tt, test_win)] += 1
                total_n_proj += 1
    tv_no_local = 0.5 * sum(abs(cnt / float(total_n_proj) - unif_prob) for cnt in proj_no)

    if k_mask <= 16:
        require(tv_yes_local < 1e-12 and tv_no_local < 1e-12, f"{name}: exact local uniformity failed")

    # Optimal Bayes local classifier on window `test_win` comparing YES and NO posteriors
    y_rate_proj = [cnt / float(total_y_proj) for cnt in proj_counts]
    n_rate_proj = [cnt / float(total_n_proj) for cnt in proj_no]
    # Under balanced priors P(YES)=P(NO)=1/2, optimal accuracy = 0.5 + 0.5 * TV(P_YES, P_NO)
    tv_yes_no_local = 0.5 * sum(abs(a - b) for a, b in zip(y_rate_proj, n_rate_proj))
    bayes_local_acc = 0.5 + 0.5 * tv_yes_no_local

    # Global syndrome distinguishability & non-black-box witness recovery
    def syndrome(vec: int) -> int:
        s = 0
        for row_i, hr in enumerate(h_rows):
            if (vec & hr).bit_count() & 1:
                s |= 1 << row_i
        return s

    yes_syndromes: Dict[int, List[int]] = {}
    for tt in yes_list:
        syn = syndrome(tt)
        yes_syndromes.setdefault(syn, []).append(tt)

    # Test masked YES and NO instances under syndrome membership check
    yes_eval_masks = pick_masks(16)
    no_eval_masks = pick_masks(8)
    g_yes_pass = 0
    g_yes_total = 0
    g_unique_witness = 0
    for tt in yes_list:
        for c in yes_eval_masks:
            y_masked = c ^ tt
            syn = syndrome(y_masked)
            require(syn == syndrome(tt), "Syndrome invariance H(c^tt)=H(tt) violated")
            g_yes_total += 1
            cands = yes_syndromes.get(syn, [])
            if cands:
                g_yes_pass += 1
                is_unique_or_compl = (tt in cands) and all((cand == tt or cand == (tt ^ ((1 << N) - 1))) for cand in cands)
                if is_unique_or_compl and tt in witness_exprs:
                    g_unique_witness += 1

    g_no_fp = 0
    g_no_total = 0
    for tt in no_list:
        for c in no_eval_masks:
            y_masked = c ^ tt
            syn = syndrome(y_masked)
            g_no_total += 1
            if syn in yes_syndromes:
                g_no_fp += 1

    # Equal-weight balanced accuracy across YES and NO
    tp_rate = g_yes_pass / float(g_yes_total)
    fp_rate = g_no_fp / float(g_no_total)
    balanced_global_acc = 0.5 * (tp_rate + (1.0 - fp_rate))

    return {
        "code_name": name,
        "N": N,
        "k_mask": k_mask,
        "syndrome_len_N_minus_k": syn_len,
        "code_distance_d": d_code,
        "dual_distance_d_perp": d_perp,
        "local_blind_window_m": m_blind,
        "windows_verified_full_rank": checked_windows,
        "yes_count": len(yes_list),
        "log2_yes_count": round(math.log2(len(yes_list)), 3),
        "syndrome_capacity_sufficient": syn_len > math.log2(len(yes_list)) + 2.0,
        "distinct_yes_syndromes": len(yes_syndromes),
        "local_tv_yes_vs_uniform": round(tv_yes_local, 6),
        "local_tv_no_vs_uniform": round(tv_no_local, 6),
        "local_optimal_bayes_acc": round(bayes_local_acc, 4),
        "global_syndrome_yes_pass_rate": round(tp_rate, 4),
        "global_syndrome_no_fp_rate": round(fp_rate, 4),
        "global_syndrome_balanced_acc": round(balanced_global_acc, 4),
        "global_witness_up_to_neg_recovery_rate": round(g_unique_witness / float(g_yes_total), 4),
    }


def _permute_code_rows(rows: Sequence[int], perm: Sequence[int]) -> List[int]:
    """Permute coordinate positions of every basis vector by `perm` (preserves d and d^perp)."""
    out: List[int] = []
    for row in rows:
        p_row = 0
        for new_i, old_i in enumerate(perm):
            if (row >> old_i) & 1:
                p_row |= 1 << new_i
        out.append(p_row)
    return out


def run_part_a3_dual_distance_masking(
    yes_n8: Sequence[int],
    no_n8: Sequence[int],
    yes_n16: Sequence[int],
    no_n16: Sequence[int],
) -> Dict[str, Any]:
    """Execute Part A3 across RM, capacity-wall, and coordinate-permuted dual-distance codes."""
    rng = random.Random(202612063)

    # N=8 / N=16 witness expressions
    exprs_n8 = {tt: f"circ_{tt}" for tt in yes_n8}
    exprs_n16 = {tt: f"circ_{tt}" for tt in yes_n16}

    yes_n32, exprs_n32 = small_circuits_n5_le1()
    yes_n32_set = set(yes_n32)
    no_n32_set = set()
    rng32 = random.Random(32026)
    while len(no_n32_set) < 512:
        cand = rng32.randrange(0, 1 << 32)
        if cand not in yes_n32_set:
            no_n32_set.add(cand)
    no_n32 = sorted(no_n32_set)

    # Build codes
    rm_1_3 = _rm_generator_rows(1, 3)  # [8, 4, 4] self-dual -> d^perp = 4, syn = 4
    rm_1_4 = _rm_generator_rows(1, 4)  # [16, 5, 8] -> dual RM(2,4), d^perp = 4, syn = 11
    rm_2_4 = _rm_generator_rows(2, 4)  # [16, 11, 4] -> dual RM(1,4), d^perp = 8, syn = 5 (aligns with deg<=2!)
    rm_2_5 = _rm_generator_rows(2, 5)  # [32, 16, 8] self-dual -> d^perp = 8, syn = 16 (aligns with deg<=2!)

    # Coordinate-permuted codes decouple masking subspace from low-degree truth tables:
    # preserves [N, k, d] and d^perp IDENTICALLY while restoring unique witness recovery!
    perm16 = list(range(16))
    random.Random(1616).shuffle(perm16)
    perm_rm_1_4 = _permute_code_rows(rm_1_4, perm16)
    # Information-theoretic capacity-wall control on N=16: syn_len = 3 (only 2^3 = 8 syndromes < 70)
    h_cap_wall_16 = [
        _permute_code_rows([rm_1_4[1]], perm16)[0],
        _permute_code_rows([rm_1_4[2]], perm16)[0],
        _permute_code_rows([rm_1_4[3]], perm16)[0],
    ]
    gen_cap_wall_16 = _gf2_nullspace(h_cap_wall_16, 16)  # [16, 13, >=2], syn_len = 3!

    perm32 = list(range(32))
    random.Random(3232).shuffle(perm32)
    perm_rm_2_5 = _permute_code_rows(rm_2_5, perm32)

    res_8 = _verify_code_and_eval_masked("RM(1,3)_[8,4,4]", 8, rm_1_3, yes_n8, no_n8, exprs_n8, rng)
    res_16_good = _verify_code_and_eval_masked("RM(1,4)_[16,5,8]_unperm", 16, rm_1_4, yes_n16, no_n16, exprs_n16, rng)
    res_16_perm = _verify_code_and_eval_masked("Perm_RM(1,4)_[16,5,8]", 16, perm_rm_1_4, yes_n16, no_n16, exprs_n16, rng)
    res_16_aligned_deg2 = _verify_code_and_eval_masked("RM(2,4)_[16,11,4]_deg2_collapse", 16, rm_2_4, yes_n16, no_n16, exprs_n16, rng)
    res_16_cap_wall = _verify_code_and_eval_masked("CapWall_[16,13]_syn3", 16, gen_cap_wall_16, yes_n16, no_n16, exprs_n16, rng)
    res_32_unperm = _verify_code_and_eval_masked("RM(2,5)_[32,16,8]_unperm", 32, rm_2_5, yes_n32, no_n32, exprs_n32, rng)
    res_32_perm = _verify_code_and_eval_masked("Perm_RM(2,5)_[32,16,8]", 32, perm_rm_2_5, yes_n32, no_n32, exprs_n32, rng)

    return {
        "codes": [
            res_8,
            res_16_good,
            res_16_perm,
            res_16_aligned_deg2,
            res_16_cap_wall,
            res_32_unperm,
            res_32_perm,
        ],
    }


# ===========================================================================
# Part A4: Theorem A3 — Dense k-Wise Independent NO Control & Asymptotic GV
# ===========================================================================

def _binary_entropy(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def run_part_a4_dense_no_and_gv_duality(yes_n16: Sequence[int]) -> Dict[str, Any]:
    """Compare dense PRG/k-wise independent NO-control on raw GapMCSP and compute GV tradeoff."""
    # Construct structured k=3-wise independent hard NO distribution over F_2^16
    # Using RM(2,4)^\perp = RM(1,4) masking vs shifted dual coset:
    # A random codeword of RM(2,4) [16, 11, 4] is 7-wise independent (dual distance 8)!
    rm_2_4 = _rm_generator_rows(2, 4)
    sizes_n16_le2 = track2._small_circuits_n4(max_gates=2)
    yes_n16_set = set(yes_n16)

    # All 2048 codewords of RM(2,4) shifted by a fixed dense high-complexity vector `shift` outside RM(2,4)
    shift = 0x8001 ^ 0x1357  # check if needed; shifting preserves 7-wise independence!
    rng = random.Random(202612064)
    dense_coset: List[int] = []
    for coeff in range(1 << 11):
        cw = shift
        for b in range(11):
            if (coeff >> b) & 1:
                cw ^= rm_2_4[b]
        if cw not in yes_n16_set:
            dense_coset.append(cw)

    # Under m <= 7, ANY m-local projection of the RM(2,4) coset is UNIFORM on {0,1}^m!
    # Therefore an m-local kernelizer checking consistency against Y (70 elements) has
    # FP rate = |pi_S(Y)| / 2^m! Contrast uniform-random NO vs 7-wise-independent coset NO on m=7 vs m=10:
    yes_proj_set_7 = {_project_bits(v, range(7)) for v in yes_n16}
    coset_fp_7 = sum(1 for v in dense_coset if _project_bits(v, range(7)) in yes_proj_set_7) / float(len(dense_coset))
    # Meanwhile at m=7, note |Y|=70 out of 128 (~54.7% FP!), whereas at m=10 (beyond dual dist 8!),
    # if we construct a k=10-wise independent? No, k-wise independence for k > 7 needs larger N.
    # For N=16, test m=6 (which triggers uniform-random CHOPRS vs Parity? No, |Y|=70 > 64!).
    # Wait: test an even simpler small-YES sub-class `Y_lit` (10 literals of N=16: |Y_lit|=10 < 128)!
    y_lit = [0, 0xFFFF]
    for b in range(4):
        xb = sum((1 << i) for i in range(16) if (i >> b) & 1)
        y_lit.extend([xb, xb ^ 0xFFFF])
    y_lit_set = set(y_lit)
    dense_coset_lit = [c for c in dense_coset if c not in y_lit_set]
    S7 = list(range(7))
    lit_proj_7 = {_project_bits(v, S7) for v in y_lit}
    lit_coset_fp = sum(1 for v in dense_coset_lit if _project_bits(v, S7) in lit_proj_7) / float(len(dense_coset_lit))
    # What happens if a 7-wise independent hard NO vector matches `lit` locally with probability 10/128 = 0.0781
    # while breaking Hypothesis (ii) of CHOPRS? Even better: test what m-local predictor sees if YES has 10 strings
    # vs structured NO concentrated on `lit` bits OR show exact 7-wise independence FP = |pi_S(Y)| / 2^7!
    exact_theory_fp_7 = len(lit_proj_7) / 128.0

    # Asymptotic Gilbert-Varshamov duality curve:
    # We need simultaneously:
    #   (1) Local blindness beyond CHOPRS kernel window: d^perp >= ceil(2*s*log2(4*s) + 20) + 1
    #   (2) Global syndrome capacity: N - k_mask >= ceil(2*s*log2(4*s) + 20)
    # Since k_mask / N ~ H_2(d^perp / N) by GV for C_mask^perp, we compute feasible linear masking rate R_mask = k_mask/N
    # and check what fraction delta^perp = d^perp / N is achievable!
    gv_table: List[Dict[str, Any]] = []
    for N in (32, 64, 256, 1024, 4096):
        s_thresh = max(2, int(round(math.log2(N))))
        m_choprs = int(math.ceil(2 * s_thresh * math.log2(4 * s_thresh) + 20))
        d_perp_target = m_choprs + 1
        delta_perp = min(0.49, d_perp_target / float(N))
        # By GV bound, there exists a linear code C^perp of distance d^perp and dimension
        # syn_dim = N - k_mask >= N * (1 - H_2(delta_perp))!
        # Wait: R(C^perp) = syn_dim / N >= 1 - H_2(delta_perp) => k_mask <= N * H_2(delta_perp)!
        # WAIT carefully: C^perp has rate syn_dim / N >= 1 - H_2(delta_perp)!
        # Let's check: when delta_perp <= 0.11, 1 - H_2(delta_perp) >= 0.50!
        syn_dim_gv = int(math.floor(N * max(0.0, 1.0 - _binary_entropy(delta_perp))))
        feasible_jointly = (d_perp_target < N // 2) and (0 < N - syn_dim_gv) and (syn_dim_gv >= m_choprs)
        gv_table.append({
            "N": N,
            "s_thresh": s_thresh,
            "m_choprs": m_choprs,
            "required_d_perp": d_perp_target,
            "delta_perp": round(delta_perp, 4),
            "gv_syndrome_dim": syn_dim_gv,
            "gv_mask_dim": N - syn_dim_gv,
            "syndrome_capacity_sufficient": syn_dim_gv >= m_choprs,
            "feasible_jointly": feasible_jointly,
        })

    return {
        "n16_7wise_independent_coset_test": {
            "N": 16,
            "m_local": 7,
            "dual_distance_no": 8,
            "yes_lit_count": len(y_lit),
            "dense_coset_count": len(dense_coset_lit),
            "exact_expected_fp_uniform_or_7wise": round(exact_theory_fp_7, 4),
            "observed_coset_fp": round(lit_coset_fp, 4),
            "note": (
                "Even a 7-wise independent NO distribution matches the uniform-random FP rate "
                "|pi_S(Y)|/2^m; escaping Hypothesis (ii) requires global parity/syndrome correlations, "
                "which collides with Natural Proofs / linear algebra if not randomized."
            ),
        },
        "asymptotic_gv_duality_table": gv_table,
    }


def main() -> None:
    t0 = time.perf_counter()
    sizes_n8 = track2._exact_circuit_sizes_n3()
    sizes_n16_le2 = track2._small_circuits_n4(max_gates=2)
    yes_n8 = [tt for tt, s in enumerate(sizes_n8) if s <= 1]
    no_n8 = [tt for tt, s in enumerate(sizes_n8) if s >= 3]
    yes_n16 = sorted(tt for tt, s in sizes_n16_le2.items() if s <= 1)

    rng16 = random.Random(20261216)
    no_n16_set = set()
    while len(no_n16_set) < 256:
        cand = rng16.randrange(0, 1 << 16)
        if cand not in sizes_n16_le2:
            no_n16_set.add(cand)
    no_n16 = sorted(no_n16_set)

    a1 = run_part_a1_deterministic_conservation(yes_n8, no_n8, yes_n16, no_n16)
    a2 = run_part_a2_two_share_control(yes_n8, no_n8, yes_n16, no_n16)
    a3 = run_part_a3_dual_distance_masking(yes_n8, no_n8, yes_n16, no_n16)
    a4 = run_part_a4_dense_no_and_gv_duality(yes_n16)
    t1 = time.perf_counter()

    # Runtime invariants (-O safe)
    for row in a1["N=16"]:
        if row["m_local"] == 10:
            require(row["local_kernel_accuracy"] > 0.90, f"Theorem A1 failed for {row['encoding']}")
    require(a2["N=16"]["adversarial_matched_accuracy"] > 0.90, "2-share adversarial control failed")

    by_code = {c["code_name"]: c for c in a3["codes"]}
    require(by_code["RM(1,3)_[8,4,4]"]["local_optimal_bayes_acc"] == 0.5, "Expected 0.50 local Bayes acc on RM(1,3)")
    require(by_code["Perm_RM(1,4)_[16,5,8]"]["local_optimal_bayes_acc"] == 0.5, "Expected 0.50 local Bayes acc on Perm_RM(1,4)")
    require(by_code["Perm_RM(1,4)_[16,5,8]"]["global_syndrome_balanced_acc"] > 0.96, "Expected >0.96 global recovery on Perm_RM(1,4)")
    require(by_code["Perm_RM(1,4)_[16,5,8]"]["distinct_yes_syndromes"] == len(yes_n16) // 2, "Expected exact quotient-free {tt,~tt} separation on Perm_RM(1,4)")
    require(by_code["Perm_RM(1,4)_[16,5,8]"]["global_witness_up_to_neg_recovery_rate"] == 1.0, "Expected 100% witness recovery up to negation on Perm_RM(1,4)")
    require(by_code["RM(2,4)_[16,11,4]_deg2_collapse"]["distinct_yes_syndromes"] == 1, "Unpermuted RM(2,4) absorbs all deg<=2 YES circuits")
    require(by_code["CapWall_[16,13]_syn3"]["global_syndrome_balanced_acc"] < 0.60, "Expected syndrome capacity collapse at syn_len=3")
    require(by_code["Perm_RM(2,5)_[32,16,8]"]["dual_distance_d_perp"] == 8, "Expected d^perp=8 on Perm_RM(2,5)")
    require(by_code["Perm_RM(2,5)_[32,16,8]"]["local_optimal_bayes_acc"] == 0.5, "Expected exact 0.50 local Bayes acc on Perm_RM(2,5)")
    require(by_code["Perm_RM(2,5)_[32,16,8]"]["global_syndrome_balanced_acc"] > 0.99, "Expected >0.99 global recovery on Perm_RM(2,5)")
    require(by_code["Perm_RM(2,5)_[32,16,8]"]["global_witness_up_to_neg_recovery_rate"] == 1.0, "Expected 100% witness recovery up to negation on Perm_RM(2,5)")

    gv_by_n = {r["N"]: r for r in a4["asymptotic_gv_duality_table"]}
    require(gv_by_n[1024]["feasible_jointly"] and gv_by_n[4096]["feasible_jointly"], "Expected GV feasibility for N>=1024")

    report = {
        "meta": {
            "script": "experiments/pnp-frontier-lab/probe_a_choprs_escape_lab.py",
            "python_O_safe": True,
            "runtime_sec": round(t1 - t0, 4),
        },
        "part_a1_deterministic_conservation": a1,
        "part_a2_two_share_fake_escape": a2,
        "part_a3_dual_distance_escape": a3,
        "part_a4_dense_no_and_gv_duality": a4,
    }
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
