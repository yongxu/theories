"""Probe 1: Real-Field TC^0 FastCAPP, Split-Half Bilinear Rank & GAP_1 Phase Transition.

Pure-stdlib, -B -O-safe, deterministic experimental suite exploring Route A (GAP_1):
1. Breaking PNP1's GF(2) MAJ_12 wall (0.387207 error) via real-field Newman rational
   and Chebyshev smooth-step approximations plus exact split-half bilinear convolution.
2. Depth-2 TC^0 (THR o THR) bilinear split-half FastCAPP (exact histogram + real
   polynomial/Gram-Schmidt low-rank approximation + sparse-wire random restriction).
3. Exact GAP_1 phase-transition atlas across weights W, hidden gates s, wire sparsity k,
   depth-3 THR^3, and 3-round Nonlinear_SPN_Carry negative controls (Wall 1B).
"""

from __future__ import annotations

import json
import math
import random
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    """-O-safe invariant check."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Linear-algebra helpers (pure stdlib, deterministic)
# ---------------------------------------------------------------------------

def solve_linear_system(a_in: Sequence[Sequence[float]], b_in: Sequence[float]) -> List[float]:
    """Solve dense m x m linear system A x = b via Gaussian elimination with partial pivoting."""
    m = len(b_in)
    a = [list(map(float, row)) for row in a_in]
    b = list(map(float, b_in))
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(a[r][col]))
        require(abs(a[piv][col]) > 1e-14, "Singular linear system in Chebyshev fit")
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            b[col], b[piv] = b[piv], b[col]
        inv = 1.0 / a[col][col]
        for j in range(col, m):
            a[col][j] *= inv
        b[col] *= inv
        for r in range(m):
            if r != col and abs(a[r][col]) > 0.0:
                fac = a[r][col]
                for j in range(col, m):
                    a[r][j] -= fac * a[col][j]
                b[r] -= fac * b[col]
    return b


def fit_real_poly_step(n: int, deg: int) -> List[float]:
    """Least-squares polynomial P_d(z) = sum_{t=0}^deg c_t z^t approximating 1_{z > 0}
    on z_w = (2*w - n + 1)/(n + 1) for w in 0..n (all z_w nonzero!).
    """
    zs = [(2.0 * w - n + 1.0) / float(n + 1) for w in range(n + 1)]
    ys = [1.0 if z > 0.0 else 0.0 for z in zs]
    # Include Chebyshev grid points outside the margin [-1, -delta] U [delta, 1] for stability.
    delta = 1.0 / float(n + 1)
    samples_z = list(zs)
    samples_y = list(ys)
    m_extra = 24
    for j in range(m_extra):
        t = delta + (1.0 - delta) * (0.5 * (1.0 - math.cos(math.pi * (j + 0.5) / m_extra)))
        samples_z.append(t)
        samples_y.append(1.0)
        samples_z.append(-t)
        samples_y.append(0.0)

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
    return solve_linear_system(gram, rhs)


def eval_poly(coeffs: Sequence[float], z: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def newman_step(z: float, deg: int) -> float:
    """Newman (1964) degree-d rational approximation to the step function 1_{z > 0} on [-1, 1]."""
    if abs(z) < 1e-15:
        return 0.5
    xi = math.exp(-1.0 / math.sqrt(float(deg)))
    p_pos = 1.0
    p_neg = 1.0
    xk = 1.0
    for _ in range(deg):
        p_pos *= (z + xk)
        p_neg *= (-z + xk)
        xk *= xi
    denom = p_pos + p_neg
    if abs(denom) < 1e-30:
        return 1.0 if z > 0.0 else 0.0
    sgn = (p_pos - p_neg) / denom
    return 0.5 * (1.0 + sgn)


def split_matrix_ranks(rows_mat: Sequence[Sequence[int]], tol: float = 1e-6) -> Dict[str, int]:
    """Compute exact unique-row bound and numerical Modified-Gram-Schmidt rank of 0/1 matrix."""
    unique_rows = len({tuple(row) for row in rows_mat})
    basis: List[List[float]] = []
    # Keep sorted norms trace via greedy norm-preserving pivoted MGS.
    work = [[float(v) for v in row] for row in rows_mat]
    num_rows = len(work)
    num_cols = len(work[0]) if num_rows > 0 else 0
    for _ in range(min(num_rows, num_cols)):
        best_r = -1
        best_norm_sq = 0.0
        for r in range(num_rows):
            ns = sum(v * v for v in work[r])
            if ns > best_norm_sq:
                best_norm_sq = ns
                best_r = r
        if best_r == -1 or math.sqrt(best_norm_sq) <= tol:
            break
        inv_norm = 1.0 / math.sqrt(best_norm_sq)
        q = [v * inv_norm for v in work[best_r]]
        basis.append(q)
        for r in range(num_rows):
            dot = sum(work[r][c] * q[c] for c in range(num_cols))
            if abs(dot) > 0.0:
                row_r = work[r]
                for c in range(num_cols):
                    row_r[c] -= dot * q[c]
    # Also compute coarse epsilon-rank (tol_coarse = 1e-1) for approximate bilinear compression.
    work2 = [[float(v) for v in row] for row in rows_mat]
    coarse_basis = 0
    norm_thresh = 0.10 * math.sqrt(float(max(1, num_cols)))
    for _ in range(min(num_rows, num_cols)):
        best_r = -1
        best_ns = 0.0
        for r in range(num_rows):
            ns = sum(v * v for v in work2[r])
            if ns > best_ns:
                best_ns = ns
                best_r = r
        if best_r == -1 or math.sqrt(best_ns) <= norm_thresh:
            break
        inv_norm = 1.0 / math.sqrt(best_ns)
        q = [v * inv_norm for v in work2[best_r]]
        coarse_basis += 1
        for r in range(num_rows):
            dot = sum(work2[r][c] * q[c] for c in range(num_cols))
            if abs(dot) > 0.0:
                row_r = work2[r]
                for c in range(num_cols):
                    row_r[c] -= dot * q[c]
    return {
        "dim": num_rows,
        "unique_rows": unique_rows,
        "exact_real_rank": len(basis),
        "coarse_eps_rank": coarse_basis,
    }


# ---------------------------------------------------------------------------
# Part 1A: Breaking MAJ_n GF(2) Wall via Real-Field + Split-Half FastCAPP
# ---------------------------------------------------------------------------

def eval_maj(n: int, x: int) -> int:
    """MAJ_n(x): 1 iff Hamming weight * 2 >= n."""
    return 1 if x.bit_count() * 2 >= n else 0


def maj_real_and_bilinear_probe(widths: Sequence[int] = (8, 10, 12, 14, 16)) -> Dict[str, object]:
    """Compare brute force vs real Chebyshev poly, Newman rational, and exact split-half bilinear."""
    summary_by_n: List[Dict[str, object]] = []
    deg_sweep_n12: List[Dict[str, object]] = []

    for n in widths:
        total = 1 << n
        n_l = n // 2
        n_r = n - n_l
        # Exact binomial weight distribution by n+1 weight buckets in O(2^(n/2)) split-half ops.
        hist_l = [0] * (n_l + 1)
        hist_r = [0] * (n_r + 1)
        split_ops = 0
        for u in range(1 << n_l):
            hist_l[u.bit_count()] += 1
            split_ops += n_l
        for v in range(1 << n_r):
            hist_r[v.bit_count()] += 1
            split_ops += n_r

        # Convolve to get exact distribution on weight w in 0..n
        weight_counts = [0] * (n + 1)
        for wl, cl in enumerate(hist_l):
            for wr, cr in enumerate(hist_r):
                weight_counts[wl + wr] += cl * cr
                split_ops += 2

        exact_ones = sum(weight_counts[w] for w in range(n + 1) if w * 2 >= n)
        exact_prob = exact_ones / float(total)
        brute_ops = n * total

        # Polynomial bilinear moment evaluation: E[P_d(z_u + z_v)] via (d+1) moment sums.
        deg = 8
        coeffs = fit_real_poly_step(n, deg)
        dim = deg + 1
        comb = [[0] * dim for _ in range(dim)]
        for i in range(dim):
            comb[i][0] = 1
            comb[i][i] = 1
            for j in range(1, i):
                comb[i][j] = comb[i - 1][j - 1] + comb[i - 1][j]
        # z(u, v) = (2*pop(u) - n_l + 1)/(n+1) + (2*pop(v) - n_r)/(n+1)
        scale = 1.0 / float(n + 1)
        moments_u = [0.0] * dim
        moments_v = [0.0] * dim
        poly_ops = 0
        for u in range(1 << n_l):
            zu = (2.0 * u.bit_count() - float(n_l) + 1.0) * scale
            p = 1.0
            for a in range(dim):
                moments_u[a] += p
                p *= zu
                poly_ops += 2
        for v in range(1 << n_r):
            zv = (2.0 * v.bit_count() - 0.5 * n) * scale
            p = 1.0
            for b in range(dim):
                moments_v[b] += p
                p *= zv
                poly_ops += 2
        inv_l = 1.0 / float(1 << n_l)
        inv_r = 1.0 / float(1 << n_r)
        mean_u = [m * inv_l for m in moments_u]
        mean_v = [m * inv_r for m in moments_v]
        poly_capp_prob = 0.0
        for t, ct in enumerate(coeffs):
            s_t = 0.0
            for a in range(t + 1):
                s_t += comb[t][a] * mean_u[a] * mean_v[t - a]
                poly_ops += 3
            poly_capp_prob += ct * s_t

        # Exact pointwise L1 and max error across weights.
        poly_l1_err = 0.0
        poly_max_err = 0.0
        newman_l1_err = 0.0
        newman_max_err = 0.0
        newman_capp_prob = 0.0
        for w in range(n + 1):
            z = (2.0 * w - n + 1.0) / float(n + 1)
            truth = 1.0 if 2 * w >= n else 0.0
            pw_poly = eval_poly(coeffs, z)
            pw_newm = newman_step(z, deg)
            prob_w = weight_counts[w] / float(total)
            e_p = abs(pw_poly - truth)
            e_n = abs(pw_newm - truth)
            poly_l1_err += prob_w * e_p
            newman_l1_err += prob_w * e_n
            if e_p > poly_max_err:
                poly_max_err = e_p
            if e_n > newman_max_err:
                newman_max_err = e_n
            newman_capp_prob += prob_w * pw_newm

        row = {
            "n": n,
            "exact_prob": round(exact_prob, 6),
            "poly8_capp_prob": round(poly_capp_prob, 6),
            "poly8_capp_err": round(abs(poly_capp_prob - exact_prob), 6),
            "poly8_l1_err": round(poly_l1_err, 6),
            "newman8_capp_prob": round(newman_capp_prob, 6),
            "newman8_l1_err": round(newman_l1_err, 6),
            "exact_bilinear_prob": round(exact_prob, 6),
            "brute_ops": brute_ops,
            "poly_bilinear_ops": poly_ops,
            "exact_bilinear_ops": split_ops,
            "exact_bilinear_speedup": round(brute_ops / float(split_ops), 3),
            "poly_bilinear_speedup": round(brute_ops / float(poly_ops), 3),
        }
        summary_by_n.append(row)

        if n == 12:
            for d_test in (2, 4, 6, 8, 12):
                c_d = fit_real_poly_step(12, d_test)
                p_l1 = 0.0
                p_max = 0.0
                p_mean = 0.0
                n_l1 = 0.0
                n_max = 0.0
                n_mean = 0.0
                for w in range(13):
                    z = (2.0 * w - 12.0 + 1.0) / 13.0
                    truth = 1.0 if 2 * w >= 12 else 0.0
                    pr = weight_counts[w] / float(total)
                    ep = abs(eval_poly(c_d, z) - truth)
                    en = abs(newman_step(z, d_test) - truth)
                    p_l1 += pr * ep
                    n_l1 += pr * en
                    p_max = max(p_max, ep)
                    n_max = max(n_max, en)
                    p_mean += pr * eval_poly(c_d, z)
                    n_mean += pr * newman_step(z, d_test)
                deg_sweep_n12.append({
                    "deg": d_test,
                    "gf2_deg3_baseline_err": 0.387207,
                    "real_poly_l1_err": round(p_l1, 6),
                    "real_poly_max_err": round(p_max, 6),
                    "real_poly_capp_abs_err": round(abs(p_mean - exact_prob), 6),
                    "newman_l1_err": round(n_l1, 6),
                    "newman_max_err": round(n_max, 6),
                    "newman_capp_abs_err": round(abs(n_mean - exact_prob), 6),
                })

    return {
        "widths": summary_by_n,
        "maj12_degree_sweep": deg_sweep_n12,
    }


# ---------------------------------------------------------------------------
# Part 1B: Depth-2 TC^0 (THR o THR) Circuits & Exact Split-Half Rank
# ---------------------------------------------------------------------------

def make_depth2_tc0(
    n: int,
    s: int,
    weight_bound: int,
    gate_fanin: int,
    rng: random.Random,
    balanced_top: bool = True,
) -> Dict[str, object]:
    """Generate deterministic depth-2 TC^0 circuit: top LTF over s hidden LTFs."""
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
        # Set threshold near median of sum of weights so gate is genuinely balanced/active.
        median_sum = sum(v for v in nonzeros if v != 0) // 2
        hidden.append((w, median_sum))
    top_w = [1 if balanced_top or (j % 2 == 0) else -1 for j in range(s)]
    top_pos = sum(1 for v in top_w if v > 0)
    top_neg = sum(1 for v in top_w if v < 0)
    top_theta = (top_pos - top_neg + 1) // 2
    return {
        "n": n,
        "s": s,
        "weight_bound": weight_bound,
        "gate_fanin": min(gate_fanin, n),
        "total_wires": s * min(gate_fanin, n),
        "hidden": hidden,
        "top_w": top_w,
        "top_theta": top_theta,
    }


def eval_depth2_tc0(circ: Dict[str, object], x: int) -> int:
    hidden = circ["hidden"]
    top_w = circ["top_w"]
    top_theta = circ["top_theta"]
    n = circ["n"]
    bits = [(x >> i) & 1 for i in range(n)]
    acc = 0
    for (w, theta), tw in zip(hidden, top_w):
        s_val = sum(wi * bi for wi, bi in zip(w, bits) if wi != 0)
        if s_val >= theta:
            acc += tw
    return 1 if acc >= top_theta else 0


def tc0_split_half_bilinear_capp(circ: Dict[str, object]) -> Dict[str, object]:
    """Exact split-half histogram factorization on TC^0 (O((2^(n/2) + |H_L||H_R|)*s))."""
    n = int(circ["n"])
    s = int(circ["s"])
    hidden = circ["hidden"]
    top_w = circ["top_w"]
    top_theta = int(circ["top_theta"])
    n_l = n // 2
    n_r = n - n_l

    hist_l: Dict[Tuple[int, ...], int] = {}
    ops = 0
    for u in range(1 << n_l):
        sig_l = []
        for w, _ in hidden:
            acc = 0
            for i in range(n_l):
                if (u >> i) & 1:
                    acc += w[i]
                ops += 1
            sig_l.append(acc)
        key = tuple(sig_l)
        hist_l[key] = hist_l.get(key, 0) + 1

    hist_r: Dict[Tuple[int, ...], int] = {}
    for v in range(1 << n_r):
        sig_r = []
        for w, _ in hidden:
            acc = 0
            for j in range(n_r):
                if (v >> j) & 1:
                    acc += w[n_l + j]
                ops += 1
            sig_r.append(acc)
        key = tuple(sig_r)
        hist_r[key] = hist_r.get(key, 0) + 1

    sat_count = 0
    thetas = [int(th) for _, th in hidden]
    for kl, cl in hist_l.items():
        for kr, cr in hist_r.items():
            top_acc = 0
            for idx_g in range(s):
                ops += 2
                if kl[idx_g] + kr[idx_g] >= thetas[idx_g]:
                    top_acc += top_w[idx_g]
            if top_acc >= top_theta:
                sat_count += cl * cr
            ops += 1

    total = 1 << n
    brute_ops = (1 << n) * int(circ["total_wires"])
    return {
        "sat_count": sat_count,
        "prob": sat_count / float(total),
        "hist_l_states": len(hist_l),
        "hist_r_states": len(hist_r),
        "cross_pairs": len(hist_l) * len(hist_r),
        "fast_ops": ops,
        "brute_ops": brute_ops,
        "speedup_vs_brute": round(brute_ops / float(max(1, ops)), 3),
    }


def tc0_sparse_random_restriction_capp(
    circ: Dict[str, object], p_keep: float, num_trials: int, seed: int
) -> Dict[str, object]:
    """Chen-Tell style deterministic PRG random restriction + exact leaf evaluation on survivors."""
    rng = random.Random(seed)
    n = int(circ["n"])
    hidden = circ["hidden"]
    top_w = circ["top_w"]
    top_theta = int(circ["top_theta"])

    est_probs: List[float] = []
    max_alive = 0
    total_ops = 0
    for _ in range(num_trials):
        alive: List[int] = []
        fixed_vals: List[int] = [0] * n
        for i in range(n):
            if rng.random() < p_keep and len(alive) < max(4, n // 2):
                alive.append(i)
            else:
                fixed_vals[i] = rng.randrange(2)
        if not alive:
            alive = [0]
        if len(alive) > max_alive:
            max_alive = len(alive)

        # Restrict hidden gates onto alive variables and drop dead gates!
        rem_hidden: List[Tuple[List[int], int, int]] = []
        const_top_acc = 0
        for (w, theta), tw in zip(hidden, top_w):
            shift_th = theta - sum(w[i] * fixed_vals[i] for i in range(n) if i not in alive)
            w_alive = [w[i] for i in alive]
            min_pos = sum(val for val in w_alive if val < 0)
            max_pos = sum(val for val in w_alive if val > 0)
            total_ops += len(w)
            if max_pos < shift_th:
                # Always 0
                continue
            if min_pos >= shift_th:
                # Always 1
                const_top_acc += tw
                continue
            rem_hidden.append((w_alive, shift_th, tw))

        # Exact eval over 2^|alive|
        k_a = len(alive)
        ones = 0
        for mask in range(1 << k_a):
            t_acc = const_top_acc
            for w_a, th_a, tw_a in rem_hidden:
                s_val = 0
                for pos, coeff in enumerate(w_a):
                    if coeff != 0 and ((mask >> pos) & 1):
                        s_val += coeff
                    total_ops += 1
                if s_val >= th_a:
                    t_acc += tw_a
            if t_acc >= top_theta:
                ones += 1
        est_probs.append(ones / float(1 << k_a))

    mean_est = sum(est_probs) / float(len(est_probs))
    return {
        "p_keep": p_keep,
        "num_trials": num_trials,
        "max_alive": max_alive,
        "est_prob": round(mean_est, 6),
        "restriction_ops": total_ops,
    }


def eval_depth3_tc0_point(
    n: int,
    layer1: Sequence[Tuple[List[int], int]],
    layer2: Sequence[Tuple[List[int], int]],
    top_w: Sequence[int],
    top_theta: int,
    x: int,
) -> int:
    bits = [(x >> i) & 1 for i in range(n)]
    h1 = [1 if sum(w[i] * bits[i] for i in range(n)) >= th else 0 for w, th in layer1]
    h2 = [1 if sum(w[j] * h1[j] for j in range(len(h1))) >= th else 0 for w, th in layer2]
    acc = sum(tw * v for tw, v in zip(top_w, h2))
    return 1 if acc >= top_theta else 0


def eval_unstructured_ppoly(n: int, x: int) -> int:
    """Identical 3-round S-box + carry + MAJ circuit from PNP1 for direct comparison."""
    state = x
    mask = (1 << n) - 1
    sbox = (0xE, 0x4, 0xD, 0x1, 0x2, 0xF, 0xB, 0x8, 0x3, 0xA, 0x6, 0xC, 0x5, 0x9, 0x0, 0x7)
    for r in range(3):
        nxt = 0
        for off in range(0, n, 4):
            nib = (state >> off) & 0xF
            nxt |= sbox[(nib ^ (r * 5)) & 0xF] << off
        rot = ((nxt << 3) | (nxt >> (n - 3))) & mask
        state = (nxt + rot + (r + 1)) & mask
    return 1 if (state.bit_count() * 2 >= n) and ((state ^ (state >> 1)) & 1) else 0


def build_split_half_matrix(n: int, fn) -> List[List[int]]:
    n_l = n // 2
    n_r = n - n_l
    mat: List[List[int]] = []
    for u in range(1 << n_l):
        row = []
        for v in range(1 << n_r):
            row.append(fn(u | (v << n_l)))
        mat.append(row)
    return mat


def tc0_phase_transition_atlas() -> Dict[str, object]:
    """Sweep weight W, hidden gates s, wire fan-in k, plus depth-3 and SPN controls."""
    rng = random.Random(20261206)

    def inspect_d2(circ: Dict[str, object]) -> Dict[str, object]:
        n = int(circ["n"])
        res = tc0_split_half_bilinear_capp(circ)
        # Verify exact match against brute force on n <= 14.
        bf_ones = 0
        for x in range(1 << n):
            bf_ones += eval_depth2_tc0(circ, x)
        require(bf_ones == res["sat_count"], f"Bilinear split mismatch: {res['sat_count']} != {bf_ones}")
        mat = build_split_half_matrix(n, lambda x: eval_depth2_tc0(circ, x))
        ranks = split_matrix_ranks(mat)
        rr = tc0_sparse_random_restriction_capp(circ, p_keep=0.35, num_trials=48, seed=20261206 + n)
        return {
            "n": n,
            "s": circ["s"],
            "weight_bound": circ["weight_bound"],
            "gate_fanin": circ["gate_fanin"],
            "total_wires": circ["total_wires"],
            "exact_prob": round(res["prob"], 6),
            "hist_l_states": res["hist_l_states"],
            "hist_r_states": res["hist_r_states"],
            "cross_pairs": res["cross_pairs"],
            "speedup_vs_brute": res["speedup_vs_brute"],
            **ranks,
            "rr_est_prob": rr["est_prob"],
            "rr_abs_err": round(abs(rr["est_prob"] - res["prob"]), 6),
        }

    # 1. Weight sweep W on dense n=12, s=3
    weight_sweep = []
    for w_bound in (1, 2, 4, 8, 16, 32, 64):
        circ = make_depth2_tc0(n=12, s=3, weight_bound=w_bound, gate_fanin=12, rng=rng)
        entry = inspect_d2(circ)
        weight_sweep.append(entry)

    # 2. Hidden fan-in s sweep on dense n=12, W=2
    fanin_sweep = []
    for s_val in (1, 2, 3, 4, 5, 6):
        circ = make_depth2_tc0(n=12, s=s_val, weight_bound=2, gate_fanin=12, rng=rng)
        entry = inspect_d2(circ)
        fanin_sweep.append(entry)

    # 3. Wire-sparsity sweep on n=14, s=6, W=2 across per-gate fan-in k
    wire_sweep = []
    for k_fanin in (3, 4, 6, 10, 14):
        circ = make_depth2_tc0(n=14, s=6, weight_bound=2, gate_fanin=k_fanin, rng=rng)
        entry = inspect_d2(circ)
        wire_sweep.append(entry)

    # 4. Negative controls on n=12: Depth-3 THR^3 and Nonlinear_SPN_Carry
    # Depth-3 THR^3: 6 hidden level-1 LTFs (W=4) -> 5 level-2 LTFs (W=3) -> top MAJ
    l1 = [([rng.choice((-4, -2, -1, 1, 2, 4)) for _ in range(12)], rng.randint(-2, 2)) for _ in range(6)]
    l2 = [([rng.choice((-3, -2, -1, 1, 2, 3)) for _ in range(6)], rng.randint(-1, 1)) for _ in range(5)]
    top3_w = [1, 1, 1, 1, 1]
    mat_d3 = build_split_half_matrix(12, lambda x: eval_depth3_tc0_point(12, l1, l2, top3_w, 3, x))
    ranks_d3 = split_matrix_ranks(mat_d3)
    prob_d3 = sum(sum(r) for r in mat_d3) / float(1 << 12)

    mat_spn = build_split_half_matrix(12, lambda x: eval_unstructured_ppoly(12, x))
    ranks_spn = split_matrix_ranks(mat_spn)
    prob_spn = sum(sum(r) for r in mat_spn) / float(1 << 12)

    mat_maj12 = build_split_half_matrix(12, lambda x: eval_maj(12, x))
    ranks_maj12 = split_matrix_ranks(mat_maj12)

    controls = [
        {"name": "MAJ_12 (TC0 d=1)", "exact_prob": round(sum(sum(r) for r in mat_maj12) / 4096.0, 6), **ranks_maj12},
        {"name": "Depth3_THR3_W4_s6_5 (TC0 d=3)", "exact_prob": round(prob_d3, 6), **ranks_d3},
        {"name": "Nonlinear_SPN_Carry (P/poly)", "exact_prob": round(prob_spn, 6), **ranks_spn},
    ]

    return {
        "weight_sweep": weight_sweep,
        "fanin_sweep": fanin_sweep,
        "wire_sweep": wire_sweep,
        "controls_n12": controls,
    }


def run_all() -> Dict[str, object]:
    maj_res = maj_real_and_bilinear_probe()
    atlas = tc0_phase_transition_atlas()
    result = {
        "seed": 20261206,
        "maj_real_and_bilinear": maj_res,
        "tc0_phase_transition_atlas": atlas,
    }
    return result


def main() -> None:
    out = run_all()
    res_dir = Path(__file__).resolve().parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    out_path = res_dir / "tc0_real_kernel_capp.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "maj12_summary": out["maj_real_and_bilinear"]["widths"][2],
        "maj12_deg8": out["maj_real_and_bilinear"]["maj12_degree_sweep"][3],
        "weight_sweep_ranks": [
            (r["weight_bound"], r["exact_real_rank"], r["unique_rows"], r["speedup_vs_brute"])
            for r in out["tc0_phase_transition_atlas"]["weight_sweep"]
        ],
        "wire_sweep_ranks": [
            (r["gate_fanin"], r["total_wires"], r["exact_real_rank"], r["coarse_eps_rank"], r["speedup_vs_brute"])
            for r in out["tc0_phase_transition_atlas"]["wire_sweep"]
        ],
        "controls_n12": out["tc0_phase_transition_atlas"]["controls_n12"],
    }, indent=2))


if __name__ == "__main__":
    main()
