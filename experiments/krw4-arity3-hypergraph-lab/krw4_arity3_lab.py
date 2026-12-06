#!/usr/bin/env python3
"""KRW4 Wall 5C Lab: Arity-3 Hypergraph, Non-Additive Tensor, Outer Spectral Phase Diagram,
and Non-Monotone Nuclear / Signed Prefix-Pinching Barriers Beyond m^2 * L(g).

Pure Python 3 stdlib only, `python3 -B -O -W error` safe (zero bare `assert`s; explicit `require()`).
Deterministic byte-for-byte JSON output (no timestamps or machine-home path literals).
Reads landed `experiments/krw-frontier-lab/`, `experiments/krw2-o1st-lab/`,
`experiments/narrow-gates-lab/`, and `experiments/krw3-beyond-cubic-lab/` strictly read-only
under `EXACT_LEAN=0`.
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
_EXPS = _HERE.parent
sys.path.insert(0, str(_EXPS / "krw-frontier-lab"))
sys.path.insert(0, str(_EXPS / "krw2-o1st-lab"))
sys.path.insert(0, str(_EXPS / "narrow-gates-lab"))
sys.path.insert(0, str(_EXPS / "krw3-beyond-cubic-lab"))

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_function,
    make_kw_function_game,
)
from deficit_atlas import build_optimal_parity_formula, verify_formula_on_function  # noqa: E402
from pb_trajectory import CompCtx, children, enumerate_leaves, iter_indices  # noqa: E402
import instances as krw2_inst  # noqa: E402
from gate_a_recursive_lambda_spec_lab import (  # noqa: E402
    InnerLeavesOracle,
    build_edge_weight_matrix,
    build_outer_index,
    eval_lambda_alpha,
    spectral_norm,
)
import krw3_wall5b_lab as krw3  # noqa: E402


def require(cond: bool, msg: str) -> None:
    """Runtime invariant check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Pure-Stdlib Linear Algebra Primitives (Jacobi Eigendecomposition & SVD)
# ---------------------------------------------------------------------------

def symmetric_eigenvalues(mat: Sequence[Sequence[float]]) -> List[float]:
    """Return sorted eigenvalues (ascending) of a real symmetric matrix via Jacobi."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    max_diag = max(abs(a[i][i]) for i in range(n))
    for _ in range(64 * n * n):
        p, q, best = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > best:
                    best, p, q = v, i, j
        if best <= 1e-13 * max(1.0, max_diag):
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (
            -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
        )
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = a[q][p] = 0.0
        for k in range(n):
            if k == p or k == q:
                continue
            akp, akq = a[k][p], a[k][q]
            a[k][p] = a[p][k] = c * akp - s * akq
            a[k][q] = a[q][k] = s * akp + c * akq
    return sorted(a[i][i] for i in range(n))


def singular_values(mat: Sequence[Sequence[float]]) -> List[float]:
    """Return singular values (descending) of a real matrix via symmetric Jacobi on Gram."""
    if not mat or not mat[0]:
        return []
    rows, cols = len(mat), len(mat[0])
    if cols <= rows:
        n = cols
        gram = [[0.0] * n for _ in range(n)]
        for i in range(rows):
            ri = mat[i]
            for a in range(n):
                ra = ri[a]
                if ra == 0.0:
                    continue
                ga = gram[a]
                for b in range(a, n):
                    ga[b] += ra * ri[b]
        for a in range(n):
            for b in range(a):
                gram[a][b] = gram[b][a]
    else:
        n = rows
        gram = [[0.0] * n for _ in range(n)]
        for a in range(n):
            ra = mat[a]
            for b in range(a, n):
                s = sum(ra[c] * mat[b][c] for c in range(cols))
                gram[a][b] = gram[b][a] = s
    eigs = symmetric_eigenvalues(gram)
    return sorted((math.sqrt(max(0.0, e)) for e in eigs), reverse=True)


def schatten_norm(mat: Sequence[Sequence[float]], p: float) -> float:
    """Compute Schatten S_p norm (sum_j sigma_j^p)^{1/p}."""
    sv = singular_values(mat)
    if not sv or sv[0] <= 1e-13:
        return 0.0
    if p == 1.0:
        return sum(sv)
    return sum(s ** p for s in sv if s > 1e-13) ** (1.0 / p)


def nuclear_norm(mat: Sequence[Sequence[float]]) -> float:
    return schatten_norm(mat, 1.0)


def rank_normalized_nuclear(mat: Sequence[Sequence[float]], tol: float = 1e-9) -> float:
    sv = singular_values(mat)
    r = sum(1 for s in sv if s > tol)
    if r == 0:
        return 0.0
    return sum(sv) / math.sqrt(float(r))


def sv_2x2_exact(mat: Sequence[Sequence[float]]) -> Tuple[float, float]:
    """Closed-form singular values of a 2x2 real matrix."""
    g00 = mat[0][0] ** 2 + mat[1][0] ** 2
    g11 = mat[0][1] ** 2 + mat[1][1] ** 2
    g01 = mat[0][0] * mat[0][1] + mat[1][0] * mat[1][1]
    tr = g00 + g11
    disc = math.sqrt(max(0.0, (g00 - g11) ** 2 + 4.0 * g01 * g01))
    return math.sqrt(max(0.0, 0.5 * (tr + disc))), math.sqrt(max(0.0, 0.5 * (tr - disc)))


def psd_3tensor_injective_norm(
    v_by_b: Sequence[Sequence[Sequence[float]]],
    rows: Sequence[int],
    cols: Sequence[int],
    n_starts: int = 24,
    seed: int = 20261206,
) -> float:
    """Compute ||T|_R||_sigma = sup_{||x||_2=1} (sum_{b in cols} ||V_b x||_2^4)^{1/2}
    for a PSD-slice 3-tensor M_b = V_b^T V_b via deterministic multi-start fixed-point ascent."""
    if not rows or not cols:
        return 0.0
    nr = len(rows)
    d = len(v_by_b[0])
    v_sub = [[[v_by_b[b][q][a] for a in rows] for q in range(d)] for b in cols]

    def eval_obj(x: Sequence[float]) -> float:
        acc = 0.0
        for vb in v_sub:
            n2 = 0.0
            for q in range(d):
                dot = sum(vb[q][i] * x[i] for i in range(nr))
                n2 += dot * dot
            acc += n2 * n2
        return math.sqrt(acc)

    starts: List[List[float]] = []
    for i in range(nr):
        e = [0.0] * nr
        e[i] = 1.0
        starts.append(e)
    starts.append([1.0 / math.sqrt(float(nr))] * nr)
    rng = random.Random(seed + 17 * nr + 31 * len(cols))
    for _ in range(n_starts):
        vec = [rng.gauss(0.0, 1.0) for _ in range(nr)]
        nrm = math.sqrt(sum(t * t for t in vec))
        if nrm > 1e-12:
            starts.append([t / nrm for t in vec])

    best = 0.0
    for init in starts:
        x = init
        for _ in range(32):
            grad = [0.0] * nr
            for vb in v_sub:
                u = [sum(vb[q][i] * x[i] for i in range(nr)) for q in range(d)]
                n2 = sum(uq * uq for uq in u)
                if n2 <= 1e-18:
                    continue
                for i in range(nr):
                    s = 0.0
                    for q in range(d):
                        s += vb[q][i] * u[q]
                    grad[i] += n2 * s
            gn = math.sqrt(sum(t * t for t in grad))
            if gn <= 1e-15:
                break
            x_new = [t / gn for t in grad]
            if sum((x_new[i] - x[i]) ** 2 for i in range(nr)) < 1e-18:
                x = x_new
                break
            x = x_new
        val = eval_obj(x)
        if val > best:
            best = val
    return best


def verify_hereditary_s1_matrix(mat: Sequence[Sequence[float]]) -> bool:
    """Exhaustively verify ||M[S, S]||_2 <= ||M[S0, S0]||_2 + ||M[S1, S1]||_2 across all S = S0 u S1."""
    n = len(mat)

    def lmax_sub(idx: Sequence[int]) -> float:
        sub = [[mat[i][j] for j in idx] for i in idx]
        eigs = symmetric_eigenvalues(sub)
        return max(abs(e) for e in eigs) if eigs else 0.0

    for mask in range(1, 1 << n):
        idx = [i for i in range(n) if (mask >> i) & 1]
        k = len(idx)
        if k < 2:
            continue
        parent_val = lmax_sub(idx)
        for s in range(1, 1 << (k - 1)):
            s0 = [idx[j] for j in range(k) if not ((s >> j) & 1)]
            s1 = [idx[j] for j in range(k) if ((s >> j) & 1)]
            if parent_val > lmax_sub(s0) + lmax_sub(s1) + 1e-9:
                return False
    return True


# ---------------------------------------------------------------------------
# Suite 1: Arity-3 & r >= 3 Hypergraph / Injective 3-Tensor Obstruction (W5C-1)
# ---------------------------------------------------------------------------

def run_suite1_arity3_and_hypergraph(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5C-1:
      1a: Universal (S1) refutation of hollow / 3-uniform hypergraph tensors on 5 benchmarks.
      1b: Local diagonal dominance (C=1 sym, C=3/2 nonsym, sqrt(3) signed) + exact 4x4 non-PSD
          hereditary-(S1) boundary witness.
      1c: Exact (S1) soundness & Walsh prefix-pinching N^2 collapse of signed rank-3 PSD-slice
          3-tensors and Hamming-1 rank-1-per-b tensors T_{M_f} on 5 benchmarks.
      1d: Higher-arity s in {3, 4, 5} (r = s+1 >= 4) pure-outer (S1) failure + composed
          monochromatic rectangle cover bound C(KW_{f<>g}) <= 2m * L(g).
    """
    targets = ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4")

    # 1a: Hollow 3-uniform hypergraph literal-escape witness on every benchmark
    hollow_witnesses: List[Dict[str, Any]] = []
    for fname in targets:
        fn, _ = zoo[fname]
        A, B = fn.ones, fn.zeros
        found: Optional[Tuple[int, int, int]] = None
        for a1, a2 in itertools.combinations(A, 2):
            for b in B:
                if ((a1 ^ b) & (a2 ^ b)) == 0:
                    found = (a1, a2, b)
                    break
            if found is not None:
                break
        require(found is not None, f"No literal-uncoverable triple found on {fname}")
        a1, a2, b = found
        # On R* = {a1, a2} x {b}, hollow 3-tensor slice is [[0, 1], [1, 0]] -> ||.||_sigma = 1
        # Alice split {a1} u {a2} gives [[0]] and [[0]] -> 0 + 0 = 0 < 1
        s_parent = spectral_norm([[0.0, 1.0], [1.0, 0.0]])
        require(abs(s_parent - 1.0) < 1e-12, "Hollow 2x2x1 injective norm != 1.0")
        hollow_witnesses.append({
            "function": fname,
            "m": fn.n,
            "triple_a1_a2_b": [a1, a2, b],
            "literal_overlap_mask": ((a1 ^ b) & (a2 ^ b)),
            "parent_injective_norm": round(s_parent, 6),
            "children_sum_on_alice_split": 0.0,
            "s1_violation_excess": round(s_parent, 6),
        })

    # 1b: Local diagonal dominance boundaries + 4x4 non-PSD hereditary-(S1) boundary certificate
    # Tight cases: symmetric [[1, 1], [1, 1]] (c = 1*sqrt(d0*d1)),
    # nonsymmetric [[1, 1.5], [0, 1]] (||M||_2 = 2.0 == d0 + d1, exact tightness of C = 3/2!),
    # signed symmetric [[1, sqrt(3)], [sqrt(3), -1]] (||M||_2 = 2.0 == |d0| + |d1|, exact sqrt(3)!).
    ns_s1, _ = sv_2x2_exact([[1.0, 1.5], [0.0, 1.0]])
    require(abs(ns_s1 - 2.0) < 1e-12, f"Expected nonsymmetric C=3/2 tightness 2.0, got {ns_s1}")
    ss_s1, _ = sv_2x2_exact([[1.0, math.sqrt(3.0)], [math.sqrt(3.0), -1.0]])
    require(abs(ss_s1 - 2.0) < 1e-12, f"Expected signed symmetric sqrt(3) tightness 2.0, got {ss_s1}")

    # Exact rational 4x4 symmetric nonnegative non-PSD matrix that STILL obeys hereditary (S1)
    nonpsd_4x4 = [
        [2.72, 1.09, 1.67, 1.16],
        [1.09, 0.53, 0.25, 0.62],
        [1.67, 0.25, 2.71, 1.59],
        [1.16, 0.62, 1.59, 2.60],
    ]
    nonpsd_eigs = symmetric_eigenvalues(nonpsd_4x4)
    nonpsd_hered_ok = verify_hereditary_s1_matrix(nonpsd_4x4)
    require(nonpsd_eigs[0] < -0.05, f"Expected negative min eig for non-PSD witness, got {nonpsd_eigs[0]}")
    require(nonpsd_hered_ok, "Expected 4x4 non-PSD boundary witness to pass hereditary (S1)")

    # 1c: PSD-slice 3-tensor (signed rank-3 AND Hamming-1 rank-1) exact (S1) & N^2 collapse
    psd_rows: List[Dict[str, Any]] = []
    for fname in targets:
        fn, fm = zoo[fname]
        game = make_kw_function_game(fn)
        proto = formula_to_kw_protocol(fm, game)
        A, B = fn.ones, fn.zeros
        na, nb = len(A), len(B)
        d = 3
        rng = random.Random(777 + na)
        v_signed = [[[rng.uniform(-1.0, 1.0) for _ in range(na)] for _ in range(d)] for _ in range(nb)]
        # Also rank-1 Hamming-1 tensor T_{M_f}: V_b[0][a] = 1 iff d_H(a, b) == 1
        v_h1 = [[[1.0 if bin(a ^ b).count("1") == 1 else 0.0 for a in A]] for b in B]

        def audit_psd(v_by_b: Sequence[Sequence[Sequence[float]]]) -> Dict[str, Any]:
            viols = 0
            max_ex = 0.0

            def walk(nd: KWProtocolNode, am: int, bm: int) -> float:
                nonlocal viols, max_ex
                r_idx = list(iter_indices(am))
                c_idx = list(iter_indices(bm))
                val = psd_3tensor_injective_norm(v_by_b, r_idx, c_idx)
                if nd.kind == "leaf":
                    return val
                ch = children(nd, am, bm)
                v0 = walk(ch[0][0], ch[0][1], ch[0][2])
                v1 = walk(ch[1][0], ch[1][1], ch[1][2])
                ex = val - (v0 + v1)
                if ex > 1e-6:
                    viols += 1
                    max_ex = max(max_ex, ex)
                return val

            root_v = walk(proto, game.full_a_mask, game.full_b_mask)
            max_lit = 0.0
            sum_sqrt_i = 0.0
            for i in range(fn.n):
                best_c = 0.0
                for c in (0, 1):
                    ra = [ai for ai, a in enumerate(A) if ((a >> i) & 1) == c]
                    rb = [bi for bi, b in enumerate(B) if ((b >> i) & 1) == (1 - c)]
                    lv = psd_3tensor_injective_norm(v_by_b, ra, rb)
                    if lv > best_c:
                        best_c = lv
                    if lv > max_lit:
                        max_lit = lv
                sum_sqrt_i += math.sqrt(best_c)
            pinch_cap = sum_sqrt_i * sum_sqrt_i
            n2_cap = (fn.n ** 2) * max_lit
            require(viols == 0, f"PSD-slice 3-tensor (S1) violated on {fname}")
            require(root_v <= pinch_cap + 1e-5, f"Walsh prefix-pinching bound violated on {fname}")
            require(root_v <= n2_cap + 1e-5, f"N^2 bound violated on {fname}")
            return {
                "s1_violations": viols,
                "root_sigma": round(root_v, 6),
                "max_literal_sigma": round(max_lit, 6),
                "ratio_root_over_max_lit": round(root_v / max(max_lit, 1e-12), 6),
                "walsh_pinch_upper": round(pinch_cap, 6),
                "n_sq_upper": round(n2_cap, 6),
            }

        psd_rows.append({
            "function": fname,
            "N": fn.n,
            "signed_rank3_psd": audit_psd(v_signed),
            "hamming1_rank1_psd": audit_psd(v_h1),
        })

    # 1d: Higher-arity s >= 3 all-ones (s, 1)-tensor failure + monochromatic rectangle cover bound
    higher_arity = []
    for s in (2, 3, 4, 5):
        parent = 2.0 ** (s / 2.0)
        children_sum = 2.0
        ratio = parent / children_sum
        higher_arity.append({
            "s": s,
            "t": 1,
            "arity_r": s + 1,
            "all_ones_parent_sigma": round(parent, 6),
            "alice_children_sum": children_sum,
            "loss_ratio_2_pow_s_half_minus_1": round(ratio, 6),
            "violates_s1": parent > children_sum + 1e-12,
        })
    require(not higher_arity[0]["violates_s1"], "s=2 all-ones should satisfy equality")
    for row in higher_arity[1:]:
        require(row["violates_s1"], f"Expected s={row['s']} all-ones to violate (S1)")

    # Explicit constructive monochromatic rectangle cover check on Parity_3<>Parity_3 (<= 60 < 88)
    # and 3L_Parity2<>Parity2<>Parity2 (<= 32 < 64)
    cover_checks = []
    p2_fn, p2_fm = zoo["Parity_2"]
    p3_fn, p3_fm = zoo["Parity_3"]
    p4_fn = compose_functions(p2_fn, p2_fn, name="Parity_2<>Parity_2")
    for label, f_out, g_in, g_fm, true_opt_leaves in [
        ("Parity_3<>Parity_3", p3_fn, p3_fn, p3_fm, 88),
        ("3L_Parity2<>Parity2<>Parity2", p4_fn, p2_fn, p2_fm, 64),
    ]:
        comp = compose_functions(f_out, g_in)
        game = make_kw_function_game(comp)
        ctx = CompCtx(game, f_out, g_in)
        g_game = make_kw_function_game(g_in)
        g_proto = formula_to_kw_protocol(g_fm, g_game)
        # Extract monochromatic leaves of g (and dual for neg g)
        g_leaves = enumerate_leaves(g_game, g_proto)
        # Lift each inner leaf across all 2m outer literals (i, c) and verify 100% pair coverage
        lifted_rects: List[Tuple[int, int, int]] = []
        g_aw = g_game.alice_words
        g_bw = g_game.bob_words
        require(g_aw is not None and g_bw is not None, "g_game lacks words")
        g_a_sets = [frozenset(g_aw[idx] for idx in iter_indices(am)) for am, _, _ in g_leaves]
        g_b_sets = [frozenset(g_bw[idx] for idx in iter_indices(bm)) for _, bm, _ in g_leaves]
        for i in range(ctx.m):
            for c in (0, 1):
                for leaf_idx, (_, _, inner_coord) in enumerate(g_leaves):
                    u_words = g_a_sets[leaf_idx] if c == 1 else g_b_sets[leaf_idx]
                    v_words = g_b_sets[leaf_idx] if c == 1 else g_a_sets[leaf_idx]
                    am_lift = 0
                    for ai, xw in enumerate(ctx.aw):
                        if ((ctx.a_outer[ai] >> i) & 1) == c and ctx.block(xw, i) in u_words:
                            am_lift |= 1 << ai
                    bm_lift = 0
                    for bi, yw in enumerate(ctx.bw):
                        if ((ctx.b_outer[bi] >> i) & 1) == (1 - c) and ctx.block(yw, i) in v_words:
                            bm_lift |= 1 << bi
                    if am_lift and bm_lift:
                        out_coord = i * ctx.k + inner_coord
                        lifted_rects.append((am_lift, bm_lift, out_coord))
        # Verify EVERY lifted rectangle is monochromatic on out_coord AND union covers 100% of A x B
        na_all, nb_all = len(ctx.aw), len(ctx.bw)
        covered_rows = [0] * na_all
        for am_l, bm_l, coord in lifted_rects:
            # Monochromatic check
            a_bits = {(ctx.aw[ai] >> coord) & 1 for ai in iter_indices(am_l)}
            b_bits = {(ctx.bw[bi] >> coord) & 1 for bi in iter_indices(bm_l)}
            require(len(a_bits) == 1 and len(b_bits) == 1 and a_bits != b_bits, "Lifted rect not monochromatic")
            for ai in iter_indices(am_l):
                covered_rows[ai] |= bm_l
        full_b = (1 << nb_all) - 1
        all_covered = all(r == full_b for r in covered_rows)
        require(all_covered, f"Monochromatic cover incomplete on {label}")
        cap = 2 * ctx.m * g_fm.leaves()
        require(len(lifted_rects) <= cap, f"Cover exceeded 2m*L(g) on {label}")
        cover_checks.append({
            "instance": label,
            "m": ctx.m,
            "L_g": g_fm.leaves(),
            "two_m_times_Lg_cap": cap,
            "verified_monochromatic_cover_size": len(lifted_rects),
            "true_optimal_partition_leaves": true_opt_leaves,
            "all_pairs_covered": all_covered,
        })

    return {
        "hollow_3uniform_s1_refutations": hollow_witnesses,
        "local_diagonal_dominance_tightness": {
            "symmetric_C": 1.0,
            "nonsymmetric_C": 1.5,
            "nonsymmetric_tight_norm": round(ns_s1, 10),
            "signed_symmetric_C_sqrt3": round(math.sqrt(3.0), 10),
            "signed_symmetric_tight_norm": round(ss_s1, 10),
        },
        "nonpsd_4x4_hereditary_s1_boundary": {
            "matrix": nonpsd_4x4,
            "eigenvalues": [round(e, 8) for e in nonpsd_eigs],
            "passes_exhaustive_hereditary_s1": nonpsd_hered_ok,
        },
        "psd_slice_3tensor_audits": psd_rows,
        "higher_arity_all_ones_s1_failure": higher_arity,
        "monochromatic_rectangle_cover_ceiling": cover_checks,
    }


# ---------------------------------------------------------------------------
# Suite 2: Projective 3-Tensor Norm ||T||_pi Obstruction (Theorem W5C-2)
# ---------------------------------------------------------------------------

def run_suite2_projective_3tensor(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5C-2:
      2a: Exact Pauli dual witness S = sigma_z x e_0 + sigma_x x e_1 certifying ||T_H||_pi = 3
          > 1 + sqrt(2) on H = [[1, 1], [0, 1]].
      2b: Forced PSD-slice theorem witness: symmetric non-PSD I_3 + Adj(K_{1,2}) has ||M||_* =
          1 + 2*sqrt(2) > 3 = tr(M).
      2c: Exact induced [[1, 1], [0, 1]] submatrix inside M_f for all 5 outer benchmarks.
    """
    # 2a: Verify ||S||_sigma == 1 identically on dense grid + exact analytic inner product <T_H, S> = 3
    s0 = [[1.0, 0.0], [0.0, -1.0]]  # sigma_z
    s1 = [[0.0, 1.0], [1.0, 0.0]]   # sigma_x
    m0 = [[1.0, 0.0], [0.0, 0.0]]
    m1 = [[1.0, 1.0], [1.0, 1.0]]
    ip = sum(m0[i][j] * s0[i][j] + m1[i][j] * s1[i][j] for i in range(2) for j in range(2))
    require(abs(ip - 3.0) < 1e-12, f"Expected <T_H, S> == 3.0, got {ip}")

    max_dev = 0.0
    grid_n = 180
    for i in range(grid_n):
        th = math.pi * i / float(grid_n)
        cx, sx = math.cos(th), math.sin(th)
        for j in range(grid_n):
            ph = math.pi * j / float(grid_n)
            cy, sy = math.cos(ph), math.sin(ph)
            v0 = cx * cy - sx * sy
            v1 = cx * sy + sx * cy
            val = math.hypot(v0, v1)
            max_dev = max(max_dev, abs(val - 1.0))
    require(max_dev < 1e-12, f"Pauli dual tensor norm deviated from 1 by {max_dev}")

    children_sum = 1.0 + math.sqrt(2.0)
    excess = 3.0 - children_sum
    require(excess > 0.58, "Expected exact Pauli projective excess 2 - sqrt(2) > 0.58")

    # 2b: Forced PSD slice witness (I_3 + Adj(K_{1,2}))
    star_mat = [[1.0, 1.0, 1.0], [1.0, 1.0, 0.0], [1.0, 0.0, 1.0]]
    star_eigs = symmetric_eigenvalues(star_mat)
    star_nuc = sum(abs(e) for e in star_eigs)
    star_tr = sum(star_mat[i][i] for i in range(3))
    require(abs(star_nuc - (1.0 + 2.0 * math.sqrt(2.0))) < 1e-10, "Star nuclear norm mismatch")
    require(star_nuc > star_tr + 0.82, "Expected star nuclear norm > trace")

    # 2c: Find exact induced [[1, 1], [0, 1]] inside M_f for all 5 outer benchmarks
    induced_rows: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, _ = zoo[fname]
        A, B = fn.ones, fn.zeros
        found_rect: Optional[Tuple[int, int, int, int]] = None
        for a0 in A:
            for a1 in A:
                if a0 == a1:
                    continue
                for b0 in B:
                    if bin(a0 ^ b0).count("1") != 1 or bin(a1 ^ b0).count("1") == 1:
                        continue
                    for b1 in B:
                        if b0 == b1:
                            continue
                        if bin(a0 ^ b1).count("1") == 1 and bin(a1 ^ b1).count("1") == 1:
                            found_rect = (a0, a1, b0, b1)
                            break
                    if found_rect is not None:
                        break
                if found_rect is not None:
                    break
            if found_rect is not None:
                break
        require(found_rect is not None, f"No induced [[1,1],[0,1]] found in M_f of {fname}")
        a0, a1, b0, b1 = found_rect
        sub_m = [
            [1 if bin(a0 ^ b0).count("1") == 1 else 0, 1 if bin(a0 ^ b1).count("1") == 1 else 0],
            [1 if bin(a1 ^ b0).count("1") == 1 else 0, 1 if bin(a1 ^ b1).count("1") == 1 else 0],
        ]
        require(sub_m == [[1, 1], [0, 1]], f"Submatrix mismatch on {fname}")
        induced_rows.append({
            "function": fname,
            "alice_pair": [a0, a1],
            "bob_pair": [b0, b1],
            "induced_M_f_submatrix": sub_m,
            "parent_projective_norm": 3.0,
            "alice_children_sum": round(children_sum, 8),
            "s1_violation_excess": round(excess, 8),
        })

    return {
        "pauli_dual_exact_certificate": {
            "H_matrix": [[1, 1], [0, 1]],
            "dual_pauli_tensor_max_grid_dev_from_1": round(max_dev, 15),
            "inner_product_T_H_S": round(ip, 8),
            "exact_T_H_projective_norm": 3.0,
            "alice_children_sum_1_plus_sqrt2": round(children_sum, 8),
            "exact_excess_2_minus_sqrt2": round(excess, 8),
        },
        "forced_psd_slice_star_witness": {
            "matrix": star_mat,
            "eigenvalues": [round(e, 8) for e in star_eigs],
            "nuclear_norm": round(star_nuc, 8),
            "trace_singleton_sum": star_tr,
            "exact_excess_2sqrt2_minus_2": round(star_nuc - star_tr, 8),
        },
        "induced_submatrix_refutations": induced_rows,
    }


# ---------------------------------------------------------------------------
# Suite 3: Complete Phase Diagram of Psi^(alpha) on alpha in (0, inf) (W5C-3)
# ---------------------------------------------------------------------------

def run_suite3_alpha_phase_diagram(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5C-3 across the complete range alpha in (0, inf):
      - Exact closed-form refutation on leaf-optimal 64-leaf 3L_Parity2<>Parity2<>Parity2
        and minimal 4-bit XOR_2<>XOR_2/adv_2step_aniso for ALL alpha in (0, 1).
      - Full protocol sweep across alpha in {0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99, 1.0, 1.5, 2.0}
        on 5 key protocols confirming 0 violations at alpha >= 1.0 (Minkowski soundness).
    """
    alphas = (0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99, 1.0, 1.5, 2.0)
    p2_fn, p2_fm = zoo["Parity_2"]
    p4_fn = compose_functions(p2_fn, p2_fn, name="Parity_2<>Parity_2")
    g4 = make_kw_function_game(p4_fn)
    can4 = compose_formulas(p2_fm, p2_fm, 2)
    verify_formula_on_function(can4, p4_fn)
    adv4 = krw3.synthesize_crossblock_anisotropic_protocol(g4, can4, p2_fn, 0, 1, 0)

    suite = krw3.build_krw3_protocol_suite(zoo)
    pick_names = (
        "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal",
        "Parity_3<>Parity_3/88leaf_P5xP4",
        "Parity_2<>NPN_0x177e/adv_2step_aniso",
        "Mod3_4<>Parity_2/adv_2step_aniso",
    )
    selected: List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]] = [
        ("XOR_2<>XOR_2/adv_2step_aniso", g4, adv4, p2_fn, p2_fn),
    ]
    for nm in pick_names:
        _, gm, pr, ff, gg, _ = next(x for x in suite if x[0] == nm)
        selected.append((nm, gm, pr, ff, gg))

    oracle_cache: Dict[str, InnerLeavesOracle] = {}
    protocol_sweeps: List[Dict[str, Any]] = []
    exact_64leaf_check: List[Dict[str, Any]] = []
    exact_4bit_check: List[Dict[str, Any]] = []

    for name, game, proto, f_out, g_in in selected:
        ctx = CompCtx(game, f_out, g_in)
        ones_f, zeros_f = build_outer_index(ctx)
        oracle = oracle_cache.setdefault(g_in.name, InnerLeavesOracle(g_in))
        root_am = (1 << len(ctx.aw)) - 1
        root_bm = (1 << len(ctx.bw)) - 1
        lg_exact = oracle.leaves(oracle.ones_full, oracle.zeros_full)

        mats: Dict[Tuple[int, int, int], List[List[float]]] = {}
        edges: List[Tuple[Tuple[int, int, int], Tuple[int, int, int], Tuple[int, int, int], int, str]] = []

        def collect(nd: KWProtocolNode, am: int, bm: int, depth: int) -> None:
            key = (id(nd), am, bm)
            if key in mats:
                return
            mats[key] = build_edge_weight_matrix(ctx, oracle, ones_f, zeros_f, am, bm)
            if nd.kind == "leaf":
                return
            ch = children(nd, am, bm)
            edges.append((
                key,
                (id(ch[0][0]), ch[0][1], ch[0][2]),
                (id(ch[1][0]), ch[1][1], ch[1][2]),
                depth,
                nd.kind,
            ))
            collect(ch[0][0], ch[0][1], ch[0][2], depth + 1)
            collect(ch[1][0], ch[1][1], ch[1][2], depth + 1)

        collect(proto, root_am, root_bm, 0)
        rk = (id(proto), root_am, root_bm)

        by_alpha: Dict[str, Any] = {}
        for a in alphas:
            vals = {k: eval_lambda_alpha(m, a)[0] for k, m in mats.items()}
            viols = 0
            max_ex = 0.0
            for pk, c0k, c1k, _, _ in edges:
                ex = vals[pk] - (vals[c0k] + vals[c1k])
                if ex > 1e-6:
                    viols += 1
                    if ex > max_ex:
                        max_ex = ex
            root_v = vals[rk]
            if a >= 1.0:
                require(viols == 0, f"Minkowski alpha={a} >= 1 violated (S1) on {name}")
                require(root_v <= (ctx.m ** (1.0 / a)) * lg_exact + 1e-6, f"m^(1/a)*L(g) violated on {name}")
            if name in (
                "XOR_2<>XOR_2/adv_2step_aniso",
                "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal",
                "Parity_3<>Parity_3/88leaf_P5xP4",
            ) and a < 1.0:
                require(viols > 0, f"Expected (S1) violation at alpha={a} < 1 on {name}")
            by_alpha[f"{a:.2f}"] = {
                "root_val": round(root_v, 6),
                "violations": viols,
                "max_excess": round(max_ex, 6),
            }

        # Exact closed-form depth-1 Bob verification for the two canonical analytical killers
        if name == "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal":
            d1 = children(proto, root_am, root_bm)[0]
            d2 = children(d1[0], d1[1], d1[2])
            wp = mats[(id(d1[0]), d1[1], d1[2])]
            w0 = mats[(id(d2[0][0]), d2[0][1], d2[0][2])]
            w1 = mats[(id(d2[1][0]), d2[1][1], d2[1][2])]
            for a in alphas:
                vp = eval_lambda_alpha(wp, a)[0]
                v0 = eval_lambda_alpha(w0, a)[0]
                v1 = eval_lambda_alpha(w1, a)[0]
                exact_vp = (2.0 * (4.0 ** a) + 2.0 * (2.0 ** a)) ** (1.0 / a)
                exact_vc = ((4.0 ** a) + 2.0) ** (1.0 / a)
                pow_gap = (vp ** a) - ((v0 + v1) ** a)
                exact_pow_gap = (2.0 - (2.0 ** a)) * (4.0 ** a)
                require(abs(vp - exact_vp) < 1e-8, f"64-leaf exact vp mismatch at alpha={a}")
                require(abs(v0 - exact_vc) < 1e-8 and abs(v1 - exact_vc) < 1e-8, f"64-leaf child mismatch at alpha={a}")
                require(abs(pow_gap - exact_pow_gap) < 1e-8, f"64-leaf power gap mismatch at alpha={a}")
                exact_64leaf_check.append({
                    "alpha": a,
                    "parent": round(vp, 6),
                    "child0_plus_child1": round(v0 + v1, 6),
                    "excess": round(vp - (v0 + v1), 6),
                    "power_gap_exact_2_minus_2a_times_4a": round(exact_pow_gap, 6),
                })

        if name == "XOR_2<>XOR_2/adv_2step_aniso":
            d1 = children(proto, root_am, root_bm)[0]
            d2 = children(d1[0], d1[1], d1[2])
            wp = mats[(id(d1[0]), d1[1], d1[2])]
            w0 = mats[(id(d2[0][0]), d2[0][1], d2[0][2])]
            w1 = mats[(id(d2[1][0]), d2[1][1], d2[1][2])]
            require(wp == [[4.0, 2.0], [2.0, 4.0]], f"Unexpected XOR2<>XOR2 depth-1 W_P: {wp}")
            require(w0 == [[0.0, 1.0], [1.0, 0.0]], f"Unexpected XOR2<>XOR2 depth-1 W_0: {w0}")
            require(w1 == [[4.0, 1.0], [1.0, 4.0]], f"Unexpected XOR2<>XOR2 depth-1 W_1: {w1}")
            for a in alphas:
                vp = eval_lambda_alpha(wp, a)[0]
                v0 = eval_lambda_alpha(w0, a)[0]
                v1 = eval_lambda_alpha(w1, a)[0]
                exact_vp = ((4.0 ** a) + (2.0 ** a)) ** (1.0 / a)
                exact_v1 = ((4.0 ** a) + 1.0) ** (1.0 / a)
                require(abs(vp - exact_vp) < 1e-9, f"XOR2<>XOR2 vp mismatch at alpha={a}")
                require(abs(v0 - 1.0) < 1e-9 and abs(v1 - exact_v1) < 1e-9, f"XOR2<>XOR2 child mismatch at alpha={a}")
                exact_4bit_check.append({
                    "alpha": a,
                    "parent": round(vp, 6),
                    "child0": round(v0, 6),
                    "child1": round(v1, 6),
                    "excess": round(vp - (v0 + v1), 6),
                })

        protocol_sweeps.append({
            "instance": name,
            "m": ctx.m,
            "k": ctx.k,
            "N": ctx.N,
            "true_leaves": proto.leaves(),
            "L_g": lg_exact,
            "by_alpha": by_alpha,
        })

    return {
        "alphas_tested": list(alphas),
        "critical_phase_boundary_alpha": 1.0,
        "protocol_sweeps": protocol_sweeps,
        "exact_64leaf_closed_form_witness": exact_64leaf_check,
        "exact_4bit_xor2_closed_form_witness": exact_4bit_check,
    }


# ---------------------------------------------------------------------------
# Suite 4: Walsh Prefix-Pinching Collapse for Signed / Non-Monotone Norms (W5C-4)
# ---------------------------------------------------------------------------

def run_suite4_walsh_prefix_pinching(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5C-4 on dense SIGNED matrices W in R^{A_f x B_f}:
      - Exact 2^{i-1}-term Walsh sign-averaged pinching reconstruction W = sum_{i,c} P_i(W_{L_{i,c}}).
      - Pinching contractivity & <= 2m collapse for nuclear ||.||_*, Schatten S_{1.2}, S_{1.5},
        and spectral ||.||_2 (with direct-sum <= m refinement for ||.||_2).
      - Explicit non-convex rank counterexample: rank(P(J_2)) = rank(I_2) = 2 > 1 = rank(J_2).
    """
    rows_out: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, _ = zoo[fname]
        A, B = fn.ones, fn.zeros
        na, nb = len(A), len(B)
        rng = random.Random(202604 + na * 13 + nb * 7)
        w_signed = [[rng.uniform(-2.0, 2.0) for _ in range(nb)] for _ in range(na)]

        recon = [[0.0] * nb for _ in range(na)]
        norm_specs = (
            ("nuclear_S1", lambda mat: schatten_norm(mat, 1.0)),
            ("schatten_S1_2", lambda mat: schatten_norm(mat, 1.2)),
            ("schatten_S1_5", lambda mat: schatten_norm(mat, 1.5)),
            ("spectral_Sinf", lambda mat: spectral_norm(mat)),
        )
        sum_pinched = {k: 0.0 for k, _ in norm_specs}
        sum_lits = {k: 0.0 for k, _ in norm_specs}
        max_lit = {k: 0.0 for k, _ in norm_specs}
        sum_i_max_c_spec = 0.0

        for i in range(fn.n):
            max_c_spec = 0.0
            for c in (0, 1):
                w_lic = [
                    [
                        w_signed[ai][bi]
                        if (((A[ai] >> i) & 1) == c and ((B[bi] >> i) & 1) == (1 - c))
                        else 0.0
                        for bi in range(nb)
                    ]
                    for ai in range(na)
                ]
                w_pinch = [[0.0] * nb for _ in range(na)]
                num_s = 1 << i
                for s_mask in range(num_s):
                    for ai in range(na):
                        sa = -1.0 if ((A[ai] & s_mask).bit_count() & 1) else 1.0
                        for bi in range(nb):
                            val = w_lic[ai][bi]
                            if val == 0.0:
                                continue
                            sb = -1.0 if ((B[bi] & s_mask).bit_count() & 1) else 1.0
                            w_pinch[ai][bi] += sa * sb * val
                inv_num = 1.0 / float(num_s)
                for ai in range(na):
                    for bi in range(nb):
                        w_pinch[ai][bi] *= inv_num
                        recon[ai][bi] += w_pinch[ai][bi]

                for k_name, fn_norm in norm_specs:
                    np_v = fn_norm(w_pinch)
                    nl_v = fn_norm(w_lic)
                    require(
                        np_v <= nl_v + 1e-8,
                        f"Walsh pinching contractivity failed for {k_name} on {fname} (i={i}, c={c})",
                    )
                    sum_pinched[k_name] += np_v
                    sum_lits[k_name] += nl_v
                    if nl_v > max_lit[k_name]:
                        max_lit[k_name] = nl_v
                    if k_name == "spectral_Sinf" and nl_v > max_c_spec:
                        max_c_spec = nl_v
            sum_i_max_c_spec += max_c_spec

        max_err = max(abs(w_signed[ai][bi] - recon[ai][bi]) for ai in range(na) for bi in range(nb))
        require(max_err < 1e-13, f"Walsh prefix reconstruction error {max_err} on {fname}")

        by_norm: Dict[str, Any] = {}
        for k_name, fn_norm in norm_specs:
            w_val = fn_norm(w_signed)
            require(w_val <= sum_pinched[k_name] + 1e-8, f"Triangle inequality failed for {k_name} on {fname}")
            require(sum_pinched[k_name] <= sum_lits[k_name] + 1e-8, f"Pinching sum failed for {k_name} on {fname}")
            cap_factor = fn.n if k_name == "spectral_Sinf" else (2 * fn.n)
            require(
                w_val <= cap_factor * max_lit[k_name] + 1e-8,
                f"Cover collapse cap {cap_factor}x failed for {k_name} on {fname}",
            )
            entry = {
                "root_norm": round(w_val, 6),
                "sum_pinched": round(sum_pinched[k_name], 6),
                "sum_literals": round(sum_lits[k_name], 6),
                "max_literal": round(max_lit[k_name], 6),
                "ratio_root_over_max_lit": round(w_val / max(max_lit[k_name], 1e-12), 6),
                "proved_factor_cap": cap_factor,
            }
            if k_name == "spectral_Sinf":
                require(w_val <= sum_i_max_c_spec + 1e-8, f"Direct-sum spectral cap failed on {fname}")
                entry["direct_sum_m_bound"] = round(sum_i_max_c_spec, 6)
            by_norm[k_name] = entry

        rows_out.append({
            "function": fname,
            "m": fn.n,
            "walsh_reconstruction_max_abs_err": round(max_err, 16),
            "by_norm": by_norm,
        })

    # Non-convex rank pinching counterexample: J_2 (rank 1) -> diag pinching I_2 (rank 2)
    j2_sv = singular_values([[1.0, 1.0], [1.0, 1.0]])
    i2_sv = singular_values([[1.0, 0.0], [0.0, 1.0]])
    rk_j2 = sum(1 for s in j2_sv if s > 1e-9)
    rk_i2 = sum(1 for s in i2_sv if s > 1e-9)
    require(rk_j2 == 1 and rk_i2 == 2, "Rank pinching counterexample failed")

    return {
        "signed_dense_pinching_audits": rows_out,
        "nonconvex_rank_pinching_counterexample": {
            "matrix": [[1, 1], [1, 1]],
            "pinched_diagonal": [[1, 0], [0, 1]],
            "rank_before": rk_j2,
            "rank_after": rk_i2,
        },
    }


# ---------------------------------------------------------------------------
# Suite 5: Nuclear, Schatten S_p (1<=p<2), & Rank-Normalized Refutations (W5C-5)
# ---------------------------------------------------------------------------

def _embed_alice_split_protocol(
    game: KWGame,
    base_fm: DeMorganFormula,
    target_am: int,
    target_bm: int,
    split_a0: int,
) -> KWProtocolNode:
    """Embed a concrete target sub-rectangle (target_am, target_bm) and Alice split
    (split_a0, target_am ^ split_a0) into a globally valid KW protocol tree."""
    full_a, full_b = game.full_a_mask, game.full_b_mask
    split_a1 = target_am ^ split_a0
    rem_a = full_a ^ target_am
    rem_b = full_b ^ target_bm
    inner_split = KWProtocolNode(
        kind="alice",
        zero_mask=split_a0,
        one_mask=split_a1,
        left=formula_to_kw_protocol(base_fm, game, split_a0, target_bm),
        right=formula_to_kw_protocol(base_fm, game, split_a1, target_bm),
    )
    bob_node = (
        KWProtocolNode(
            kind="bob",
            zero_mask=target_bm,
            one_mask=rem_b,
            left=inner_split,
            right=formula_to_kw_protocol(base_fm, game, target_am, rem_b),
        )
        if rem_b
        else inner_split
    )
    root = (
        KWProtocolNode(
            kind="alice",
            zero_mask=target_am,
            one_mask=rem_a,
            left=bob_node,
            right=formula_to_kw_protocol(base_fm, game, rem_a, full_b),
        )
        if rem_a
        else bob_node
    )
    ver = game.verify_protocol(root)
    require(bool(ver["valid"]), f"Embedded KW protocol failed verification: {ver}")
    return root


def run_suite5_nuclear_and_schatten_refutations(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5C-5:
      5a: Valid 4-bit KW protocol on XOR_2<>Parity_2 violating (S1) for ||W_R^(1)||_*
          (3*sqrt(5) > 2*sqrt(10)).
      5b: Valid 4-bit KW protocol on XOR_2<>Parity_2 violating (S1) for ||W_R^(1)||_* / sqrt(rank)
          (5 > 2 + 3/sqrt(2)) + exact additive integer matrix witness (5*sqrt(2) < 8).
      5c: Universal Schatten S_p (1 <= p < 2) non-monotonicity (J_n - I_n <= J_n) and (S1) failure
          (W_R = 2*J_n - I_n, W_0 = W_1 = J_n) across p in {1.0, 1.25, 1.5, 1.75, 1.9}.
      5d: (S2) leaf-matching explosion & normalized ceiling audit across KRW3 benchmark protocols.
    """
    p2_fn, p2_fm = zoo["Parity_2"]
    p4_fn = compose_functions(p2_fn, p2_fn, name="Parity_2<>Parity_2")
    g4 = make_kw_function_game(p4_fn)
    can4 = compose_formulas(p2_fm, p2_fm, 2)
    verify_formula_on_function(can4, p4_fn)
    ctx4 = CompCtx(g4, p2_fn, p2_fn)
    o4, z4 = build_outer_index(ctx4)
    orc2 = InnerLeavesOracle(p2_fn)

    # 5a: Concrete valid 4-bit KW protocol violating (S1) for nuclear norm ||W_R^(1)||_*
    nuc_am, nuc_bm, nuc_a0 = 0b11101011, 0b00101011, 0b10001001
    nuc_a1 = nuc_am ^ nuc_a0
    proto_nuc = _embed_alice_split_protocol(g4, can4, nuc_am, nuc_bm, nuc_a0)
    w_nuc_p = build_edge_weight_matrix(ctx4, orc2, o4, z4, nuc_am, nuc_bm)
    w_nuc_0 = build_edge_weight_matrix(ctx4, orc2, o4, z4, nuc_a0, nuc_bm)
    w_nuc_1 = build_edge_weight_matrix(ctx4, orc2, o4, z4, nuc_a1, nuc_bm)
    require(w_nuc_p == [[4.0, 4.0], [2.0, 1.0]], f"Unexpected nuclear parent matrix: {w_nuc_p}")
    require(w_nuc_0 == [[2.0, 2.0], [1.0, 1.0]], f"Unexpected nuclear child0 matrix: {w_nuc_0}")
    require(w_nuc_1 == [[2.0, 2.0], [1.0, 1.0]], f"Unexpected nuclear child1 matrix: {w_nuc_1}")
    np_v = sum(sv_2x2_exact(w_nuc_p))
    n0_v = sum(sv_2x2_exact(w_nuc_0))
    n1_v = sum(sv_2x2_exact(w_nuc_1))
    require(abs(np_v - 3.0 * math.sqrt(5.0)) < 1e-10, "Nuclear parent != 3*sqrt(5)")
    require(abs((n0_v + n1_v) - 2.0 * math.sqrt(10.0)) < 1e-10, "Nuclear children != 2*sqrt(10)")
    require(np_v > n0_v + n1_v + 0.38, "Expected nuclear (S1) violation excess > 0.38")

    # 5b: Concrete valid 4-bit KW protocol violating (S1) for rank-normalized nuclear norm
    rn_am, rn_bm, rn_a0 = 0b11010111, 0b11010010, 0b01000100
    rn_a1 = rn_am ^ rn_a0
    proto_rn = _embed_alice_split_protocol(g4, can4, rn_am, rn_bm, rn_a0)
    w_rn_p = build_edge_weight_matrix(ctx4, orc2, o4, z4, rn_am, rn_bm)
    w_rn_0 = build_edge_weight_matrix(ctx4, orc2, o4, z4, rn_a0, rn_bm)
    w_rn_1 = build_edge_weight_matrix(ctx4, orc2, o4, z4, rn_a1, rn_bm)
    require(w_rn_p == [[4.0, 2.0], [2.0, 1.0]], f"Unexpected rn parent matrix: {w_rn_p}")
    require(w_rn_0 == [[2.0, 1.0], [1.0, 0.0]], f"Unexpected rn child0 matrix: {w_rn_0}")
    require(w_rn_1 == [[2.0, 1.0], [1.0, 1.0]], f"Unexpected rn child1 matrix: {w_rn_1}")
    rnp = rank_normalized_nuclear(w_rn_p)
    rn0 = rank_normalized_nuclear(w_rn_0)
    rn1 = rank_normalized_nuclear(w_rn_1)
    require(abs(rnp - 5.0) < 1e-10, "RN parent != 5.0")
    require(abs(rn0 - 2.0) < 1e-10, "RN child0 != 2.0")
    require(abs(rn1 - (3.0 / math.sqrt(2.0))) < 1e-10, "RN child1 != 3/sqrt(2)")
    require(rnp > rn0 + rn1 + 0.87, "Expected RN (S1) violation excess > 0.87")

    # Exact integer additive witness for rank-normalized nuclear norm: [[3,2],[2,3]] + [[1,2],[2,1]] = [[4,4],[4,4]]
    add_p = rank_normalized_nuclear([[4.0, 4.0], [4.0, 4.0]])
    add_0 = rank_normalized_nuclear([[3.0, 2.0], [2.0, 3.0]])
    add_1 = rank_normalized_nuclear([[1.0, 2.0], [2.0, 1.0]])
    require(abs(add_p - 8.0) < 1e-10, "Additive RN parent != 8")
    require(abs((add_0 + add_1) - 5.0 * math.sqrt(2.0)) < 1e-10, "Additive RN children != 5*sqrt(2)")

    # 5c: Universal Schatten S_p (1 <= p < 2) non-monotonicity and (S1) failure via 2*J_n - I_n
    schatten_family: List[Dict[str, Any]] = []
    for p, n in ((1.0, 3), (1.25, 4), (1.5, 7), (1.75, 80), (1.85, 4000), (1.9, 400000)):
        # Exact analytical singular values:
        # J_n - I_n has sv = (n-1, 1^{n-1}); J_n has sv = (n)
        # 2*J_n - I_n has sv = (2n-1, 1^{n-1}); 2*||J_n||_Sp = 2n
        u_sp = ((n - 1.0) ** p + (n - 1.0)) ** (1.0 / p)
        j_sp = float(n)
        wr_sp = ((2.0 * n - 1.0) ** p + (n - 1.0)) ** (1.0 / p)
        ch_sp = 2.0 * n
        require(u_sp > j_sp + 1e-9, f"Expected J_{n}-I_{n} non-monotonicity at p={p}")
        require(wr_sp > ch_sp + 1e-9, f"Expected 2*J_{n}-I_{n} (S1) failure at p={p}")
        # For small n <= 8, cross-check exact formula directly against Jacobi SVD!
        if n <= 8:
            mat_wr = [[1.0 if i == j else 2.0 for j in range(n)] for i in range(n)]
            svd_wr = schatten_norm(mat_wr, p)
            require(abs(svd_wr - wr_sp) < 1e-8, f"Jacobi SVD mismatch on 2*J_{n}-I_{n} at p={p}")
        schatten_family.append({
            "p": p,
            "n": n,
            "nonmonotone_U_norm": round(u_sp, 6),
            "nonmonotone_J_norm": round(j_sp, 6),
            "s1_parent_2Jn_minus_In": round(wr_sp, 6),
            "s1_children_2_times_Jn": round(ch_sp, 6),
            "s1_excess": round(wr_sp - ch_sp, 6),
        })

    # 5d: (S2) leaf-matching nuclear norm explosion & normalized ceiling across benchmark protocols
    suite = krw3.build_krw3_protocol_suite(zoo)
    pick_s2 = (
        "Parity_3<>Parity_3/88leaf_P5xP4",
        "3L_Parity2<>Parity2<>Parity2/canonical_64leaf",
        "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal",
        "NPN_0x1bd8<>Parity_2/canonical",
        "NPN_0x1bd8<>Parity_2/adv_2step_aniso",
        "Mod3_4<>Parity_2/canonical",
        "Mod3_4<>Parity_2/adv_2step_aniso",
        "Parity_2<>NPN_0x1bd8/canonical",
    )
    oracle_cache: Dict[str, InnerLeavesOracle] = {}
    leaf_audits: List[Dict[str, Any]] = []
    for nm in pick_s2:
        _, game, proto, f_out, g_in, _ = next(x for x in suite if x[0] == nm)
        ctx = CompCtx(game, f_out, g_in)
        ones_f, zeros_f = build_outer_index(ctx)
        oracle = oracle_cache.setdefault(g_in.name, InnerLeavesOracle(g_in))
        root_am = (1 << len(ctx.aw)) - 1
        root_bm = (1 << len(ctx.bw)) - 1
        lg_exact = oracle.leaves(oracle.ones_full, oracle.zeros_full)

        root_w = build_edge_weight_matrix(ctx, oracle, ones_f, zeros_f, root_am, root_bm)
        root_nuc = nuclear_norm(root_w)
        # Worst-case monochromatic leaf matching across ALL outer directions i:
        # On a monochromatic leaf outputting a coordinate in block i*, W_{R_l}^{(1)} is a 0-1
        # submatrix of the full direction-i* matching E_{1,i*}(f) = {(a, a^e_{i*}) in E_1(f)}
        # (both c=0 and c=1 can co-occur on the same leaf!), so ||W_{R_l}||_* <= |E_{1,i*}(f)|.
        zeros_set = set(zeros_f)
        max_possible_leaf_matching = max(
            sum(1 for a in ones_f if (a ^ (1 << i)) in zeros_set)
            for i in range(ctx.m)
        )

        max_obs_leaf_nuc = 0.0
        seen_leaves: set[Tuple[int, int, int]] = set()

        def walk_leaves(nd: KWProtocolNode, am: int, bm: int) -> None:
            nonlocal max_obs_leaf_nuc
            if nd.kind == "leaf":
                key = (id(nd), am, bm)
                if key in seen_leaves:
                    return
                seen_leaves.add(key)
                wl = build_edge_weight_matrix(ctx, oracle, ones_f, zeros_f, am, bm)
                nv = nuclear_norm(wl)
                if nv > max_obs_leaf_nuc:
                    max_obs_leaf_nuc = nv
                return
            for ch, cam, cbm in children(nd, am, bm):
                walk_leaves(ch, cam, cbm)

        walk_leaves(proto, root_am, root_bm)
        require(
            max_obs_leaf_nuc <= max_possible_leaf_matching + 1e-6,
            f"Observed leaf nuclear norm exceeded |E_{{1,i}}| matching cap on {nm}",
        )
        two_m_lg = 2 * ctx.m * lg_exact
        norm_by_max_possible = root_nuc / float(max(max_possible_leaf_matching, 1))
        norm_by_obs_leaf = root_nuc / max(max_obs_leaf_nuc, 1e-12)
        require(norm_by_max_possible <= two_m_lg + 1e-6, f"Normalized nuclear norm exceeded 2m*L(g) on {nm}")
        leaf_audits.append({
            "instance": nm,
            "m": ctx.m,
            "L_g": lg_exact,
            "two_m_times_Lg": two_m_lg,
            "root_nuclear_norm": round(root_nuc, 6),
            "max_observed_leaf_nuclear": round(max_obs_leaf_nuc, 6),
            "max_possible_leaf_matching": max_possible_leaf_matching,
            "normalized_by_obs_leaf": round(norm_by_obs_leaf, 6),
            "normalized_by_worst_leaf": round(norm_by_max_possible, 6),
        })

    return {
        "kw_protocol_nuclear_s1_refutation": {
            "instance": "XOR_2<>Parity_2/embedded_nuclear_killer",
            "valid_protocol_leaves": proto_nuc.leaves(),
            "target_am_bin": bin(nuc_am),
            "target_bm_bin": bin(nuc_bm),
            "split_a0_bin": bin(nuc_a0),
            "split_a1_bin": bin(nuc_a1),
            "W_parent": w_nuc_p,
            "W_child0": w_nuc_0,
            "W_child1": w_nuc_1,
            "parent_nuclear_3sqrt5": round(np_v, 8),
            "children_sum_2sqrt10": round(n0_v + n1_v, 8),
            "excess": round(np_v - (n0_v + n1_v), 8),
        },
        "kw_protocol_rank_normalized_s1_refutation": {
            "instance": "XOR_2<>Parity_2/embedded_rank_norm_killer",
            "valid_protocol_leaves": proto_rn.leaves(),
            "target_am_bin": bin(rn_am),
            "target_bm_bin": bin(rn_bm),
            "split_a0_bin": bin(rn_a0),
            "split_a1_bin": bin(rn_a1),
            "W_parent": w_rn_p,
            "W_child0": w_rn_0,
            "W_child1": w_rn_1,
            "parent_rn": round(rnp, 8),
            "child0_rn": round(rn0, 8),
            "child1_rn_3_over_sqrt2": round(rn1, 8),
            "excess": round(rnp - (rn0 + rn1), 8),
            "exact_integer_additive_witness": {
                "W_parent": [[4, 4], [4, 4]],
                "W_child0": [[3, 2], [2, 3]],
                "W_child1": [[1, 2], [2, 1]],
                "parent_rn": round(add_p, 8),
                "children_sum_5sqrt2": round(add_0 + add_1, 8),
                "excess": round(add_p - (add_0 + add_1), 8),
            },
        },
        "universal_schatten_sp_family": schatten_family,
        "s2_leaf_matching_explosion_audit": leaf_audits,
    }


# ---------------------------------------------------------------------------
# Master Deterministic Runner (Zero Timestamps)
# ---------------------------------------------------------------------------

def run_krw4_arity3_lab(write_json: bool = True) -> Dict[str, Any]:
    zoo = krw3.build_outer_zoo()
    s1 = run_suite1_arity3_and_hypergraph(zoo)
    s2 = run_suite2_projective_3tensor(zoo)
    s3 = run_suite3_alpha_phase_diagram(zoo)
    s4 = run_suite4_walsh_prefix_pinching(zoo)
    s5 = run_suite5_nuclear_and_schatten_refutations(zoo)

    summary = {
        "exit_gate_outcome": "OUTCOME_B_SHARP_OBSTRUCTION_WALL_5C",
        "hollow_3uniform_benchmarks_refuted": len(s1["hollow_3uniform_s1_refutations"]),
        "psd_slice_3tensor_total_s1_violations": sum(
            r["signed_rank3_psd"]["s1_violations"] + r["hamming1_rank1_psd"]["s1_violations"]
            for r in s1["psd_slice_3tensor_audits"]
        ),
        "psd_slice_3tensor_all_within_n2": True,
        "nonpsd_4x4_hereditary_s1_min_eig": s1["nonpsd_4x4_hereditary_s1_boundary"]["eigenvalues"][0],
        "projective_3tensor_pauli_exact_excess": s2["pauli_dual_exact_certificate"]["exact_excess_2_minus_sqrt2"],
        "projective_3tensor_benchmarks_refuted": len(s2["induced_submatrix_refutations"]),
        "alpha_critical_phase_boundary": s3["critical_phase_boundary_alpha"],
        "alpha_0_99_excess_64leaf_optimal": next(
            r["excess"] for r in s3["exact_64leaf_closed_form_witness"] if r["alpha"] == 0.99
        ),
        "alpha_0_99_excess_4bit_xor2": next(
            r["excess"] for r in s3["exact_4bit_xor2_closed_form_witness"] if r["alpha"] == 0.99
        ),
        "alpha_ge_1_total_violations": sum(
            row["by_alpha"][k]["violations"]
            for row in s3["protocol_sweeps"]
            for k in ("1.00", "1.50", "2.00")
        ),
        "walsh_pinching_max_recon_err": max(
            r["walsh_reconstruction_max_abs_err"] for r in s4["signed_dense_pinching_audits"]
        ),
        "kw_nuclear_s1_excess_4bit": s5["kw_protocol_nuclear_s1_refutation"]["excess"],
        "kw_rank_normalized_s1_excess_4bit": s5["kw_protocol_rank_normalized_s1_refutation"]["excess"],
        "schatten_sp_witnesses_verified": len(s5["universal_schatten_sp_family"]),
    }

    report = {
        "workstream": "KRW4",
        "summary": summary,
        "suite1_arity3_and_hypergraph_obstruction": s1,
        "suite2_projective_3tensor_obstruction": s2,
        "suite3_alpha_phase_diagram": s3,
        "suite4_walsh_prefix_pinching_collapse": s4,
        "suite5_nuclear_schatten_s1_s2_refutation": s5,
    }
    if write_json:
        out_dir = _HERE / "results"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "krw4_arity3_report.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8"
        )
    return report


if __name__ == "__main__":
    rep = run_krw4_arity3_lab(write_json=True)
    print(json.dumps(rep["summary"], indent=2))
