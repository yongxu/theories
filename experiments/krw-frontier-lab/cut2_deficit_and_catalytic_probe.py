#!/usr/bin/env python3
"""Cut 2: Deficit Iteration & Catalytic Reuse Probe.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).
Tests the Claude Fable upper-bound / residual-reuse hypothesis (`贯` / Cook-Mertz):

  Probe A: Iterated Depth & Log-Leaf Deficit on NM4_Sk, OR_m ⋄ NM4_Sk (m in {2,3,4,5,6,8}),
           NM4_Sk^{⋄ t} (t=1..5), and (OR_3 ⋄ NM4_Sk)^{⋄ t} (t=1..4).
           Separates imbalance-rebalancing depth deficit from genuine log-leaf
           sub-multiplicativity (L(f ⋄ g) < L(f) * L(g)).

  Probe B: Parity_3^{⋄ t} = Parity_{3^t} (t=1..6) exact Rychkov/Khrapchenko leaf counts
           and asymptotic rate log2(10/9)*t vs Parity_2^{⋄ t} (zero deficit), plus
           systematic 3-bit/4-bit balanced & unbalanced small-function deficit search
           using kw_solver.py (plus constructive OR_5 ⋄ MAJ_3 balanced-inner witness).

  Probe C: Concrete verified Cook-Mertz / Ben-Or-Cleve 3-register catalytic evaluation
           `r <- r + c * f(.) mod m` on height-h binary trees over Z_m (m in {2,3}, h in {2,3,4}),
           contrasted explicitly with DAG-to-De-Morgan-formula subtree duplication on
           Parity, OR, XOR_2 ⋄ MAJ_3, XOR_2 ⋄ NM3_Bal, Parity_m ⋄ NM3_Bal, and layered DAGs.
"""
from __future__ import annotations

import heapq
import json
import math
import random
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from kw_solver import (
    BooleanFunction,
    DeMorganFormula,
    compose_formulas,
    compose_functions,
    khrapchenko_bound,
    make_function,
    require,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    standard_functions,
)


# ---------------------------------------------------------------------------
# Generic Formula Builders & Verification Helpers
# ---------------------------------------------------------------------------

def build_balanced_op_tree(op: str, items: Sequence[DeMorganFormula]) -> DeMorganFormula:
    require(len(items) >= 1, "Empty item list for balanced tree")
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return DeMorganFormula(
        op,
        left=build_balanced_op_tree(op, items[:mid]),
        right=build_balanced_op_tree(op, items[mid:]),
    )


def build_huffman_depth_op_tree(op: str, items: Sequence[DeMorganFormula]) -> DeMorganFormula:
    """Optimal-depth binary parenthesization of an associative `op` over `items`.

    Repeatedly merges the two minimum-depth subtrees so the resulting binary tree
    achieves exact minimum depth ceil(log2(sum_i 2^{depth(item_i)})).
    """
    require(len(items) >= 1, "Empty item list for Huffman depth merge")
    heap: List[Tuple[int, int, DeMorganFormula]] = []
    uid = 0
    for item in items:
        heapq.heappush(heap, (item.depth(), uid, item))
        uid += 1
    while len(heap) > 1:
        d1, _, f1 = heapq.heappop(heap)
        d2, _, f2 = heapq.heappop(heap)
        merged = DeMorganFormula(op, left=f1, right=f2)
        nd = 1 + max(d1, d2)
        require(merged.depth() == nd, "Depth tracking mismatch during Huffman merge")
        heapq.heappush(heap, (nd, uid, merged))
        uid += 1
    return heap[0][2]


def verify_formula_exhaustive(form: DeMorganFormula, fn: BooleanFunction) -> int:
    """Verify `form` against `fn.tt` on all 2^n inputs; returns checked vector count."""
    require(fn.n <= 12, f"Exhaustive verification restricted to n <= 12, got {fn.n}")
    for x, expected in enumerate(fn.tt):
        got = form.eval_word(x)
        require(got == expected, f"Mismatch on {fn.name} at x={x}: got {got}, expected {expected}")
    return len(fn.tt)


def verify_formula_vs_oracle(
    form: DeMorganFormula,
    n: int,
    oracle_fn: Callable[[int], int],
    name: str,
    seed: int = 20261206,
    num_random: int = 256,
) -> Dict[str, Any]:
    """Verify large-n formula deterministically on boundary + seeded random + variable-sensitivity tests."""
    rng = random.Random(seed)
    vectors: List[int] = [0, (1 << n) - 1]
    # Single-bit hot and single-bit cold probes (sampled if n is very large)
    step = 1 if n <= 256 else max(1, n // 64)
    for i in range(0, n, step):
        vectors.append(1 << i)
        vectors.append(((1 << n) - 1) ^ (1 << i))
    # Alternating bit patterns
    alt0 = 0
    for i in range(0, n, 2):
        alt0 |= 1 << i
    vectors.append(alt0)
    vectors.append(((1 << n) - 1) ^ alt0)
    for _ in range(num_random):
        vectors.append(rng.getrandbits(n))

    for x in vectors:
        got = form.eval_word(x)
        exp = oracle_fn(x) & 1
        require(got == exp, f"Oracle mismatch on {name} at x={hex(x)}: got {got}, expected {exp}")

    return {"vectors_checked": len(vectors), "seed": seed, "passed": True}


def count_sensitive_variables_exhaustive(fn: BooleanFunction) -> int:
    n = fn.n
    tt = fn.tt
    total = 0
    for i in range(n):
        bit = 1 << i
        if any(tt[x] != tt[x ^ bit] for x in range(1 << n)):
            total += 1
    return total


# ---------------------------------------------------------------------------
# Probe A: NM4_Sk, OR_m ⋄ NM4_Sk, NM4_Sk^{⋄ t}, (OR_3 ⋄ NM4_Sk)^{⋄ t}
# ---------------------------------------------------------------------------

def nm4_sk_eval_bits(a: int, b: int, c: int, d: int) -> int:
    return (a | (b & (1 - c) & d)) & 1


def build_nm4_sk_formula(offset: int = 0) -> DeMorganFormula:
    a = DeMorganFormula("lit", var=offset + 0, neg=False)
    b = DeMorganFormula("lit", var=offset + 1, neg=False)
    nc = DeMorganFormula("lit", var=offset + 2, neg=True)
    d = DeMorganFormula("lit", var=offset + 3, neg=False)
    return DeMorganFormula("or", left=a, right=DeMorganFormula("and", left=DeMorganFormula("and", left=b, right=nc), right=d))


def build_or_m_nm4_sk_formula(m: int) -> DeMorganFormula:
    """Build exact minimum-depth AND minimum-leaf De Morgan formula for OR_m ⋄ NM4_Sk.

    Separates each block into a_i (depth 0) and T_i = b_i & ~c_i & d_i (depth 2),
    then builds the optimal-depth OR-tree via Huffman depth merge.
    """
    items: List[DeMorganFormula] = []
    for i in range(m):
        base = 4 * i
        items.append(DeMorganFormula("lit", var=base + 0, neg=False))
        b = DeMorganFormula("lit", var=base + 1, neg=False)
        nc = DeMorganFormula("lit", var=base + 2, neg=True)
        d = DeMorganFormula("lit", var=base + 3, neg=False)
        items.append(DeMorganFormula("and", left=DeMorganFormula("and", left=b, right=nc), right=d))
    return build_huffman_depth_op_tree("or", items)


def oracle_or_m_nm4_sk(m: int, x: int) -> int:
    for i in range(m):
        blk = (x >> (4 * i)) & 15
        if nm4_sk_eval_bits(blk & 1, (blk >> 1) & 1, (blk >> 2) & 1, (blk >> 3) & 1):
            return 1
    return 0


def build_nm4_sk_iterated_read_once_optimal(t: int) -> Tuple[DeMorganFormula, int]:
    """Construct exact read-once optimal-depth formula for NM4_Sk^{⋄ t} and return (formula, W_root).

    By Gurvich's co-tree uniqueness theorem, every read-once binary De Morgan formula
    for NM4_Sk^{⋄ t} is a binary parenthesization of the canonical alternating OR/AND co-tree,
    so minimum read-once depth equals ceil(log2(W(t))) where W(t) = (4/7)*8^t + 3/7.
    """
    require(t >= 1, "t must be >= 1")

    def rec(level: int, offset: int, negated: bool) -> Tuple[List[DeMorganFormula], int]:
        """Return (top_level_children_of_root_op, span_vars) where root_op is 'and' if negated else 'or'."""
        if level == 1:
            a = DeMorganFormula("lit", var=offset + 0, neg=negated)
            b = DeMorganFormula("lit", var=offset + 1, neg=negated)
            c = DeMorganFormula("lit", var=offset + 2, neg=(not negated))
            d = DeMorganFormula("lit", var=offset + 3, neg=negated)
            if not negated:
                term = DeMorganFormula("and", left=DeMorganFormula("and", left=b, right=c), right=d)
                return [a, term], 4
            else:
                term = DeMorganFormula("or", left=DeMorganFormula("or", left=b, right=c), right=d)
                return [a, term], 4

        span_sub = 4 ** (level - 1)
        ch_a, sa = rec(level - 1, offset, negated)
        ch_b, sb = rec(level - 1, offset + span_sub, negated)
        ch_c, sc = rec(level - 1, offset + 2 * span_sub, not negated)
        ch_d, sd = rec(level - 1, offset + 3 * span_sub, negated)
        require(sa == span_sub and sb == span_sub and sc == span_sub and sd == span_sub, "Span mismatch")

        if not negated:
            # g_t = g_{t-1}(A) | (g_{t-1}(B) & ~g_{t-1}(C) & g_{t-1}(D))
            # Root is OR; ~g_{t-1}(C) is AND-rooted so ch_c merges directly with f_b, f_d!
            f_b = build_huffman_depth_op_tree("or", ch_b)
            f_d = build_huffman_depth_op_tree("or", ch_d)
            m_node = build_huffman_depth_op_tree("and", ch_c + [f_b, f_d])
            return ch_a + [m_node], 4 * span_sub
        else:
            # ~g_t = ~g_{t-1}(A) & (~g_{t-1}(B) | g_{t-1}(C) | ~g_{t-1}(D))
            f_b = build_huffman_depth_op_tree("and", ch_b)
            f_d = build_huffman_depth_op_tree("and", ch_d)
            m_node = build_huffman_depth_op_tree("or", ch_c + [f_b, f_d])
            return ch_a + [m_node], 4 * span_sub

    top_children, total_vars = rec(t, 0, False)
    require(total_vars == 4 ** t, "Unexpected variable span")
    w_root = sum(1 << ch.depth() for ch in top_children)
    form = build_huffman_depth_op_tree("or", top_children)
    return form, w_root


def oracle_nm4_sk_iter(t: int, x: int) -> int:
    if t == 0:
        return x & 1
    span = 4 ** (t - 1)
    mask = (1 << span) - 1
    a = oracle_nm4_sk_iter(t - 1, x & mask)
    b = oracle_nm4_sk_iter(t - 1, (x >> span) & mask)
    c = oracle_nm4_sk_iter(t - 1, (x >> (2 * span)) & mask)
    d = oracle_nm4_sk_iter(t - 1, (x >> (3 * span)) & mask)
    return nm4_sk_eval_bits(a, b, c, d)


def build_or3_nm4_iterated_read_once_optimal(t: int) -> Tuple[DeMorganFormula, int]:
    """Construct exact read-once optimal-depth formula for (OR_3 ⋄ NM4_Sk)^{⋄ t}."""
    require(t >= 1, "t must be >= 1")

    def rec(level: int, offset: int, negated: bool) -> Tuple[List[DeMorganFormula], int]:
        if level == 1:
            children: List[DeMorganFormula] = []
            for i in range(3):
                base = offset + 4 * i
                a = DeMorganFormula("lit", var=base + 0, neg=negated)
                b = DeMorganFormula("lit", var=base + 1, neg=negated)
                c = DeMorganFormula("lit", var=base + 2, neg=(not negated))
                d = DeMorganFormula("lit", var=base + 3, neg=negated)
                children.append(a)
                if not negated:
                    children.append(DeMorganFormula("and", left=DeMorganFormula("and", left=b, right=c), right=d))
                else:
                    children.append(DeMorganFormula("or", left=DeMorganFormula("or", left=b, right=c), right=d))
            return children, 12

        span_sub = 12 ** (level - 1)
        all_children: List[DeMorganFormula] = []
        for i in range(3):
            blk_off = offset + i * 4 * span_sub
            ch_a, _ = rec(level - 1, blk_off, negated)
            ch_b, _ = rec(level - 1, blk_off + span_sub, negated)
            ch_c, _ = rec(level - 1, blk_off + 2 * span_sub, not negated)
            ch_d, _ = rec(level - 1, blk_off + 3 * span_sub, negated)
            all_children.extend(ch_a)
            if not negated:
                f_b = build_huffman_depth_op_tree("or", ch_b)
                f_d = build_huffman_depth_op_tree("or", ch_d)
                all_children.append(build_huffman_depth_op_tree("and", ch_c + [f_b, f_d]))
            else:
                f_b = build_huffman_depth_op_tree("and", ch_b)
                f_d = build_huffman_depth_op_tree("and", ch_d)
                all_children.append(build_huffman_depth_op_tree("or", ch_c + [f_b, f_d]))
        return all_children, 12 * span_sub

    top_children, total_vars = rec(t, 0, False)
    require(total_vars == 12 ** t, "Unexpected span for (OR_3 ⋄ NM4_Sk)^{⋄ t}")
    w_root = sum(1 << ch.depth() for ch in top_children)
    form = build_huffman_depth_op_tree("or", top_children)
    return form, w_root


def oracle_or3_nm4_iter(t: int, x: int) -> int:
    if t == 0:
        return x & 1
    span = 12 ** (t - 1)
    mask = (1 << span) - 1
    out = 0
    for i in range(3):
        base = i * 4
        a = oracle_or3_nm4_iter(t - 1, (x >> (base * span)) & mask)
        b = oracle_or3_nm4_iter(t - 1, (x >> ((base + 1) * span)) & mask)
        c = oracle_or3_nm4_iter(t - 1, (x >> ((base + 2) * span)) & mask)
        d = oracle_or3_nm4_iter(t - 1, (x >> ((base + 3) * span)) & mask)
        out |= nm4_sk_eval_bits(a, b, c, d)
        if out:
            return 1
    return 0


def verify_sensitizing_witnesses_nm4_iter(form: DeMorganFormula, t: int) -> int:
    """Verify constructively that all 4^t variables of NM4_Sk^{⋄ t} are sensitive!

    For any variable i in 0..4^t-1, construct an input x where flipping bit i flips the output.
    """
    n = 4 ** t

    def make_pair(level: int, target_idx: int) -> Tuple[int, int]:
        """Return (x_zero, x_one) in {0,1}^{4^level} such that eval(x_zero)=0 and eval(x_one)=1
        and x_zero ^ x_one == (1 << target_idx)."""
        if level == 0:
            require(target_idx == 0, "Base target_idx must be 0")
            return 0, 1
        span = 4 ** (level - 1)
        blk = target_idx // span
        local_idx = target_idx % span
        # Standard neutralizing assignments for NM4_Sk(A, B, C, D) = A | (B & ~C & D):
        # all-0 gives 0; (A=0, B=1, C=0, D=1) gives 1.
        # Need fixed val=0 sub-block and val=1 sub-block:
        # Actually all-zeros has NM4_Sk^{⋄ level}(0)=0, and all-ones? Wait:
        # Check NM4_Sk(1,1,1,1) = 1 | (1 & 0 & 1) = 1! And NM4_Sk(0,0,0,0) = 0!
        all1_blk = (1 << span) - 1
        z_local, o_local = make_pair(level - 1, local_idx)
        if blk == 0:
            # Set B=0, C=0, D=0 so A controls output directly
            return z_local, o_local
        elif blk == 1:
            # Set A=0, C=0, D=all1(val=1) so B controls output
            return (z_local << span) | (all1_blk << (3 * span)), (o_local << span) | (all1_blk << (3 * span))
        elif blk == 2:
            # Set A=0, B=all1(val=1), D=all1(val=1) so ~C controls output
            x0 = (all1_blk << span) | (z_local << (2 * span)) | (all1_blk << (3 * span))
            x1 = (all1_blk << span) | (o_local << (2 * span)) | (all1_blk << (3 * span))
            return x0, x1
        else:
            # blk == 3: Set A=0, B=all1(val=1), C=0 so D controls output
            x0 = (all1_blk << span) | (z_local << (3 * span))
            x1 = (all1_blk << span) | (o_local << (3 * span))
            return x0, x1

    for idx in range(n):
        x0, x1 = make_pair(t, idx)
        require((x0 ^ x1) == (1 << idx), "Sensitivity witness pair differs at wrong bit")
        v0 = form.eval_word(x0)
        v1 = form.eval_word(x1)
        require(v0 != v1, f"Variable {idx} failed sensitivity check on NM4_Sk^{t}")
    return n


def run_probe_a() -> Dict[str, Any]:
    fns = standard_functions()
    cache: Dict[int, Any] = {}
    nm4 = fns["NM4_Sk"]
    or3 = fns["OR_3"]

    # Check base NM4_Sk exact stats
    d_nm4 = solve_exact_demorgan_depth(nm4, max_depth=4, layer_cache=cache)
    l_nm4 = solve_exact_demorgan_leaves(nm4, max_leaves=8)
    require(d_nm4["min_depth"] == 3 and l_nm4["min_leaves"] == 4, "Base NM4_Sk stats mismatch")

    # A1: OR_m ⋄ NM4_Sk for m in {2, 3, 4, 5, 6, 8}
    or_m_records: List[Dict[str, Any]] = []
    for m in (2, 3, 4, 5, 6, 8):
        n = 4 * m
        d_or_m = math.ceil(math.log2(m))
        l_or_m = m
        naive_d = d_or_m + 3
        naive_l = 4 * m
        form = build_or_m_nm4_sk_formula(m)
        got_d = form.depth()
        got_l = form.leaves()
        require(got_l == 4 * m, f"OR_{m} ⋄ NM4_Sk expected {4*m} leaves, got {got_l}")

        # Verify formula truth table
        if n <= 12:
            or_m_fn = make_function(f"OR_{m}", m, lambda x: 0 if x == 0 else 1)
            comp_fn = compose_functions(or_m_fn, nm4)
            checked = verify_formula_exhaustive(form, comp_fn)
            sens = count_sensitive_variables_exhaustive(comp_fn)
            require(sens == n, f"Expected all {n} vars sensitive on OR_{m} ⋄ NM4_Sk")
            ver_info: Dict[str, Any] = {"mode": "exhaustive", "vectors_checked": checked}
        else:
            ver_info = verify_formula_vs_oracle(
                form, n, lambda x, mm=m: oracle_or_m_nm4_sk(mm, x), f"OR_{m} ⋄ NM4_Sk", seed=1000 + m
            )
            ver_info["mode"] = "deterministic_oracle_and_sensitivity"
            # Verify sensitivity of all n variables constructively
            for blk_i in range(m):
                base = 4 * blk_i
                # a_i sensitive at x=0
                require(form.eval_word(0) == 0 and form.eval_word(1 << base) == 1, "a_i not sensitive")
                # b_i, ~c_i, d_i sensitive around (b_i=1, c_i=0, d_i=1)
                hot = (1 << (base + 1)) | (1 << (base + 3))
                require(form.eval_word(hot) == 1, "T_i hot failed")
                require(form.eval_word(hot ^ (1 << (base + 1))) == 0, "b_i not sensitive")
                require(form.eval_word(hot ^ (1 << (base + 2))) == 0, "c_i not sensitive")
                require(form.eval_word(hot ^ (1 << (base + 3))) == 0, "d_i not sensitive")

        # Exact depth lower bound proof
        kraft_w = 5 * m
        ceil_log_4m = math.ceil(math.log2(4 * m))
        if m == 2:
            d_chk = solve_exact_demorgan_depth(comp_fn, max_depth=3, layer_cache=cache)
            require(d_chk["min_depth"] is None and d_chk["lower_bound"] >= 4, "OR_2 ⋄ NM4_Sk must need D>=4")
            lb_proof = "Exact DP max_depth=3 infeasible -> D_exact=4 (also L>=8 forces read-once where 5*2=10>8)."
        elif m in (4, 8):
            lb_proof = (
                f"All {n}=2^{ceil_log_4m} vars sensitive => L>={n}; any depth-{ceil_log_4m} formula has "
                f"<={n} leaves hence must be read-once, where Kraft weight 5m={kraft_w}>{n}=2^{ceil_log_4m} -> D_exact={got_d}."
            )
        else:
            lb_proof = f"All {n} vars sensitive => L>={n} > 2^{ceil_log_4m - 1} => D>={ceil_log_4m}, matched constructively."

        or_m_records.append({
            "name": f"OR_{m} ⋄ NM4_Sk",
            "m": m,
            "total_n": n,
            "D_OR_m": d_or_m,
            "D_NM4_Sk": 3,
            "naive_D_sum": naive_d,
            "exact_D": got_d,
            "delta_D": naive_d - got_d,
            "L_OR_m": l_or_m,
            "L_NM4_Sk": 4,
            "naive_L_prod": naive_l,
            "exact_L": got_l,
            "delta_log2_L": round(math.log2(naive_l) - math.log2(got_l), 6),
            "read_once_kraft_weight": kraft_w,
            "kraft_capacity_at_ceil_log2_4m": 1 << ceil_log_4m,
            "rebalance_fits": (kraft_w <= (1 << ceil_log_4m)),
            "lower_bound_proof": lb_proof,
            "verification": ver_info,
        })

    # A2: Iterated NM4_Sk^{⋄ t} for t = 1..5
    nm4_iter_records: List[Dict[str, Any]] = []
    for t in range(1, 6):
        n = 4 ** t
        form_ro, w_root = build_nm4_sk_iterated_read_once_optimal(t)
        d_ro = form_ro.depth()
        l_exact = form_ro.leaves()
        require(l_exact == 4 ** t, f"Expected 4^{t} leaves, got {l_exact}")
        # Check closed-form Kraft recurrence W(t) = (4/7)*8^t + 3/7
        w_formula = (4 * (8 ** t) + 3) // 7
        require(w_root == w_formula, f"Kraft weight mismatch at t={t}: {w_root} != {w_formula}")
        require(w_root > (1 << (3 * t - 1)) and w_root <= (1 << (3 * t)), "W(t) must force D_ro = 3t")
        require(d_ro == 3 * t, f"Expected D_ro = {3*t}, got {d_ro}")

        if n <= 12:
            checked = verify_formula_exhaustive(form_ro, nm4)
            ver_info = {"mode": "exhaustive", "vectors_checked": checked}
        else:
            ver_info = verify_formula_vs_oracle(
                form_ro, n, lambda x, tt=t: oracle_nm4_sk_iter(tt, x), f"NM4_Sk^{t}", seed=2000 + t
            )
            ver_info["mode"] = "deterministic_oracle_and_sensitivity"
        sens_count = verify_sensitizing_witnesses_nm4_iter(form_ro, t)
        require(sens_count == n, "Not all variables sensitive in NM4_Sk^{⋄ t}")

        naive_d = 3 * t
        naive_l = 4 ** t
        bonet_buss_ub = round(1.73 * math.log2(l_exact), 4)
        nm4_iter_records.append({
            "t": t,
            "total_n": n,
            "D_single": 3,
            "t_times_D": naive_d,
            "D_read_once_exact": d_ro,
            "delta_D_read_once": naive_d - d_ro,
            "kraft_root_weight_W": w_root,
            "kraft_ratio_W_over_2_pow_3t": round(w_root / (1 << (3 * t)), 6),
            "L_exact": l_exact,
            "t_times_log2_L": round(t * math.log2(4), 6),
            "log2_L_exact": round(math.log2(l_exact), 6),
            "delta_log2_L": round(t * math.log2(4) - math.log2(l_exact), 6),
            "bonet_buss_general_depth_ub_1_73_log2L": bonet_buss_ub,
            "sensitive_vars_verified": sens_count,
            "verification": ver_info,
        })

    # A3: Iterated (OR_3 ⋄ NM4_Sk)^{⋄ t} for t = 1..4
    or3_nm4_fn = compose_functions(or3, nm4)
    h_iter_records: List[Dict[str, Any]] = []
    for t in range(1, 5):
        n = 12 ** t
        form_ro, w_root = build_or3_nm4_iterated_read_once_optimal(t)
        d_ro = form_ro.depth()
        l_exact = form_ro.leaves()
        require(l_exact == 12 ** t, f"Expected 12^{t} leaves, got {l_exact}")
        require(d_ro == 4 * t, f"Expected D_ro = {4*t}, got {d_ro}")
        require(w_root > (1 << (4 * t - 1)) and w_root <= (1 << (4 * t)), "W_h(t) must force D_ro = 4t")

        if t == 1:
            checked = verify_formula_exhaustive(form_ro, or3_nm4_fn)
            ver_info = {"mode": "exhaustive", "vectors_checked": checked}
        else:
            # For t=4 (n=20736), keep random sample modest (64 vectors) for fast execution
            n_rand = 128 if t <= 3 else 48
            ver_info = verify_formula_vs_oracle(
                form_ro,
                n,
                lambda x, tt=t: oracle_or3_nm4_iter(tt, x),
                f"(OR_3 ⋄ NM4_Sk)^{t}",
                seed=3000 + t,
                num_random=n_rand,
            )
            ver_info["mode"] = "deterministic_oracle"

        t_times_d_h1 = 4 * t
        t_times_unrebalanced_5 = 5 * t
        h_iter_records.append({
            "t": t,
            "total_n": n,
            "D_h1": 4,
            "t_times_D_h1": t_times_d_h1,
            "t_times_unrebalanced_OR3_plus_NM4": t_times_unrebalanced_5,
            "D_read_once_exact": d_ro,
            "delta_D_vs_h1": t_times_d_h1 - d_ro,
            "delta_D_vs_unrebalanced_5t": t_times_unrebalanced_5 - d_ro,
            "delta_D_rate_vs_5t": round((t_times_unrebalanced_5 - d_ro) / t, 6),
            "kraft_root_weight_W": w_root,
            "kraft_ratio_W_over_2_pow_4t": round(w_root / (1 << (4 * t)), 6),
            "L_exact": l_exact,
            "log2_L_exact": round(math.log2(l_exact), 6),
            "ceil_log2_L": math.ceil(math.log2(l_exact)),
            "delta_log2_L": round(t * math.log2(12) - math.log2(l_exact), 6),
            "verification": ver_info,
        })

    return {
        "or_m_compose_nm4_sk": or_m_records,
        "nm4_sk_iterated": nm4_iter_records,
        "or3_nm4_sk_iterated": h_iter_records,
        "diagnosis": {
            "nm4_sk_alone_read_once_deficit": "0 for all t=1..5; W(t) = (4/7)*8^t + 3/7 > 2^{3t-1} traps D_ro = 3t.",
            "or_m_nm4_sk_threshold": "Delta_D = +1 iff 5m <= 2^{ceil(log2(4m))} (holds for m=3,5,6; FAILS for m=2,4,8).",
            "iterated_or3_nm4_sk_split": (
                "Saves t bits against 5t (1 bit per OR_3 ⋄ NM4_Sk block via 1-shot imbalance recovery), "
                "but saves 0 read-once bits against 4t (W_t / 16^t -> 0.923 > 0.5) and 0 log-leaf bits (L = 12^t)."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Probe B: Parity_3^{⋄ t} Rychkov/Khrapchenko Rate & Balanced-Inner Grid Search
# ---------------------------------------------------------------------------

def rychkov_parity_optimal_leaves_dp(max_n: int) -> Tuple[List[int], List[int]]:
    """Compute exact minimum De Morgan leaf counts R(N) for Parity_N via Khrapchenko-Rychkov DP."""
    dp = [0] * (max_n + 1)
    split = [0] * (max_n + 1)
    dp[1] = 1
    split[1] = 0
    for n in range(2, max_n + 1):
        best = 1 << 60
        best_a = 1
        for a in range(1, n // 2 + 1):
            cand = 2 * (dp[a] + dp[n - a])
            if cand < best:
                best = cand
                best_a = a
        dp[n] = best
        split[n] = best_a
    # Verify exact match with Rychkov closed form 2^k * (3*N - 2^{k+1})
    for n in range(1, max_n + 1):
        k = n.bit_length() - 1
        closed = (1 << k) * (3 * n - (1 << (k + 1)))
        require(dp[n] == closed, f"Rychkov closed form mismatch at n={n}: {dp[n]} != {closed}")
    return dp, split


def build_optimal_parity_formula_general(vars_list: Sequence[int], split_table: Sequence[int]) -> DeMorganFormula:
    n = len(vars_list)
    require(n >= 1, "Empty vars_list")
    if n == 1:
        return DeMorganFormula("lit", var=vars_list[0], neg=False)
    mid = split_table[n]
    p_left = build_optimal_parity_formula_general(vars_list[:mid], split_table)
    p_right = build_optimal_parity_formula_general(vars_list[mid:], split_table)
    t1 = DeMorganFormula("and", left=p_left, right=p_right.negate())
    t2 = DeMorganFormula("and", left=p_left.negate(), right=p_right)
    return DeMorganFormula("or", left=t1, right=t2)


def build_or5_maj3_rebalanced_formula() -> DeMorganFormula:
    """Balanced-inner positive depth-deficit witness: OR_5 ⋄ MAJ_3 (n=15).

    D(OR_5) = 3, D(MAJ_3) = 3 => naive D = 6, L = 25.
    MAJ_3(a,b,c) = (a & b) | (c & (a | b)) has OR children of depths 1 and 2 (Kraft weight 2+4=6).
    Under OR_5, 5 blocks give total Kraft weight 5*6 = 30 <= 32 = 2^5 => D = 5 < 6 (Delta_D = +1!), L = 25!
    """
    items: List[DeMorganFormula] = []
    for i in range(5):
        base = 3 * i
        a = DeMorganFormula("lit", var=base + 0, neg=False)
        b = DeMorganFormula("lit", var=base + 1, neg=False)
        c = DeMorganFormula("lit", var=base + 2, neg=False)
        items.append(DeMorganFormula("and", left=a, right=b))
        items.append(DeMorganFormula("and", left=c, right=DeMorganFormula("or", left=a, right=b)))
    return build_huffman_depth_op_tree("or", items)


def run_probe_b() -> Dict[str, Any]:
    # B1: Parity_3^{⋄ t} (t = 1..6) vs Parity_2^{⋄ t} (t = 1..6)
    max_n = 3 ** 6  # 729
    dp, split = rychkov_parity_optimal_leaves_dp(max_n)

    parity3_records: List[Dict[str, Any]] = []
    asym_rate = math.log2(10.0 / 9.0)
    for t in range(1, 7):
        n = 3 ** t
        l_opt = dp[n]
        naive_l = 10 ** t
        khr_lb = n * n  # 9^t
        delta_log_l = math.log2(naive_l) - math.log2(l_opt)
        rate = delta_log_l / t
        ratio_to_n2 = l_opt / khr_lb
        require(1.0 <= ratio_to_n2 <= 1.125 + 1e-12, f"Parity Rychkov ratio out of [1, 9/8]: {ratio_to_n2}")

        ver_info: Dict[str, Any] = {"mode": "rychkov_dp_exact"}
        if t <= 4:
            form = build_optimal_parity_formula_general(list(range(n)), split)
            require(form.leaves() == l_opt, f"Constructive Parity_{n} leaves {form.leaves()} != {l_opt}")
            if t <= 2:
                fn = make_function(f"Parity_{n}", n, lambda x: x.bit_count() & 1)
                chk = verify_formula_exhaustive(form, fn)
                ver_info = {"mode": "exhaustive", "vectors_checked": chk, "formula_depth": form.depth()}
            else:
                v_chk = verify_formula_vs_oracle(
                    form, n, lambda x: x.bit_count() & 1, f"Parity_{n}", seed=4000 + t, num_random=128
                )
                v_chk["mode"] = "deterministic_oracle"
                v_chk["formula_depth"] = form.depth()
                ver_info = v_chk

        parity3_records.append({
            "t": t,
            "N": n,
            "L_optimal_rychkov": l_opt,
            "L_naive_10_pow_t": naive_l,
            "khrapchenko_N_squared": khr_lb,
            "ratio_L_over_N_squared": round(ratio_to_n2, 6),
            "delta_log2_L": round(delta_log_l, 6),
            "delta_log2_L_per_t": round(rate, 6),
            "asymptotic_limit_log2_10_over_9": round(asym_rate, 6),
            "verification": ver_info,
        })

    parity2_records: List[Dict[str, Any]] = []
    for t in range(1, 7):
        n = 2 ** t
        l_opt = dp[n]
        naive_l = 4 ** t
        khr_lb = n * n
        require(l_opt == naive_l and l_opt == khr_lb, f"Parity_{n} must have zero deficit")
        parity2_records.append({
            "t": t,
            "N": n,
            "L_optimal": l_opt,
            "L_naive_4_pow_t": naive_l,
            "khrapchenko_N_squared": khr_lb,
            "delta_log2_L": 0.0,
        })

    # B2: Systematic balanced/unbalanced small-function search
    fns = standard_functions()
    cache: Dict[int, Any] = {}
    outers = ["XOR_2", "OR_2", "OR_3", "AND_3", "MAJ_3", "MUX_3"]
    inners = ["MUX_3", "MAJ_3", "NAE_3", "NM3_Bal", "NM3_Cyc", "Bent_4", "Tribes_2x2", "NM4_Sk"]

    base_d: Dict[str, int] = {}
    base_l: Dict[str, int] = {}
    for name in set(outers) | set(inners):
        fn = fns[name]
        dr = solve_exact_demorgan_depth(fn, max_depth=4, layer_cache=cache)
        lr = solve_exact_demorgan_leaves(fn, max_leaves=16)
        require(dr["min_depth"] is not None and lr["min_leaves"] is not None, f"Missing base stats for {name}")
        base_d[name] = dr["min_depth"]
        base_l[name] = lr["min_leaves"]

    grid_records: List[Dict[str, Any]] = []
    for f_name in outers:
        for g_name in inners:
            f = fns[f_name]
            g = fns[g_name]
            n = f.n * g.n
            naive_d = base_d[f_name] + base_d[g_name]
            naive_l = base_l[f_name] * base_l[g_name]
            g_balanced = (len(g.ones) == len(g.zeros))

            if n <= 9:
                comp = compose_functions(f, g)
                khr = khrapchenko_bound(comp)["bound"]
                khr_l = math.ceil(khr - 1e-12) if khr > 0 else 0
                sens = count_sensitive_variables_exhaustive(comp)
                lb_l = max(khr_l, sens)
                lb_d = math.ceil(math.log2(lb_l)) if lb_l > 1 else 0

                exact_d: Optional[int] = None
                d_cap = 4 if n <= 6 else 3
                target_d = min(naive_d - 1, d_cap)
                if lb_d < naive_d and target_d >= 1:
                    d_res = solve_exact_demorgan_depth(comp, max_depth=target_d, layer_cache=cache)
                    if d_res["min_depth"] is not None:
                        exact_d = d_res["min_depth"]
                        lb_d = exact_d
                    else:
                        lb_d = max(lb_d, d_res["lower_bound"])
                        if lb_d >= naive_d:
                            exact_d = naive_d
                else:
                    exact_d = naive_d
                    lb_d = naive_d

                exact_l: Optional[int] = None
                ub_l = naive_l
                if lb_l >= naive_l:
                    exact_l = naive_l
                    lb_l = naive_l
                elif n <= 6 and naive_l <= 16:
                    bcap = 6 if (f_name == "OR_2" and g_name == "MUX_3") else min(5, (naive_l - 1) // 2 + 1)
                    lc = solve_exact_demorgan_leaves(comp, max_leaves=naive_l - 1, build_cap=bcap)
                    if lc["min_leaves"] is not None:
                        exact_l = lc["min_leaves"]
                        ub_l = exact_l
                        lb_l = exact_l
                    else:
                        if lc.get("upper_leaves") is not None and lc["upper_leaves"] < ub_l:
                            ub_l = lc["upper_leaves"]
                        lb_l = max(lb_l, lc["searched_up_to"] + 1)
                        if lb_l >= ub_l:
                            exact_l = ub_l
                            lb_l = ub_l

                grid_records.append({
                    "name": comp.name,
                    "outer": f_name,
                    "inner": g_name,
                    "n": n,
                    "inner_balanced": g_balanced,
                    "D_f": base_d[f_name],
                    "D_g": base_d[g_name],
                    "naive_D": naive_d,
                    "D_exact": exact_d,
                    "D_lb": lb_d,
                    "D_ub": exact_d if exact_d is not None else naive_d,
                    "delta_D_proven": (naive_d - exact_d) if exact_d is not None else None,
                    "L_f": base_l[f_name],
                    "L_g": base_l[g_name],
                    "naive_L": naive_l,
                    "L_exact": exact_l,
                    "L_lb": lb_l,
                    "L_ub": ub_l,
                    "khrapchenko": round(khr, 6),
                    "sensitive_vars": sens,
                    "solver_scope": "exact_dp",
                })
            else:
                # n == 12: fast exact truth table (4096) for Khrapchenko + sensitivity + known witness
                comp = compose_functions(f, g)
                khr = khrapchenko_bound(comp)["bound"]
                khr_l = math.ceil(khr - 1e-12) if khr > 0 else 0
                sens = count_sensitive_variables_exhaustive(comp)
                lb_l = max(khr_l, sens)
                lb_d = math.ceil(math.log2(lb_l)) if lb_l > 1 else 0
                exact_d = None
                ub_d = naive_d
                exact_l = None
                if f_name == "OR_3" and g_name == "NM4_Sk":
                    or3_nm4_form = build_or_m_nm4_sk_formula(3)
                    verify_formula_exhaustive(or3_nm4_form, comp)
                    exact_d = or3_nm4_form.depth()
                    ub_d = exact_d
                    lb_d = exact_d
                    exact_l = or3_nm4_form.leaves()
                    lb_l = exact_l
                elif lb_d >= naive_d:
                    exact_d = naive_d
                    lb_d = naive_d
                grid_records.append({
                    "name": comp.name,
                    "outer": f_name,
                    "inner": g_name,
                    "n": n,
                    "inner_balanced": g_balanced,
                    "D_f": base_d[f_name],
                    "D_g": base_d[g_name],
                    "naive_D": naive_d,
                    "D_exact": exact_d,
                    "D_lb": lb_d,
                    "D_ub": ub_d,
                    "delta_D_proven": (naive_d - exact_d) if exact_d is not None else None,
                    "L_f": base_l[f_name],
                    "L_g": base_l[g_name],
                    "naive_L": naive_l,
                    "L_exact": exact_l,
                    "L_lb": lb_l,
                    "L_ub": naive_l,
                    "khrapchenko": round(khr, 6),
                    "sensitive_vars": sens,
                    "solver_scope": "khrapchenko_sensitivity_and_witness",
                })

    # Also test constructive balanced-inner imbalance-rebalancing witness: OR_5 ⋄ MAJ_3 (n = 15)
    or5_maj3_form = build_or5_maj3_rebalanced_formula()
    require(or5_maj3_form.depth() == 5 and or5_maj3_form.leaves() == 25, "OR_5 ⋄ MAJ_3 shape mismatch")

    def oracle_or5_maj3(x: int) -> int:
        for i in range(5):
            blk = (x >> (3 * i)) & 7
            if blk.bit_count() >= 2:
                return 1
        return 0

    or5_maj3_ver = verify_formula_vs_oracle(or5_maj3_form, 15, oracle_or5_maj3, "OR_5 ⋄ MAJ_3", seed=5005)
    # Verify all 15 variables are sensitive -> L >= 15 -> even if L>=15 gives D>=4, check L=25 > 16 => D=5!
    # Actually MAJ_3 has 2-var prime implicants, and OR_5 ⋄ MAJ_3 is monotone with 15 minterms of size 2;
    # any monotone formula needs >= 15? Wait: we check all 15 vars sensitive explicitly:
    for i in range(5):
        base = 3 * i
        # Setting 2 bits in block i (others 0) gives 1; dropping either bit gives 0!
        for u, v in ((0, 1), (0, 2), (1, 2)):
            pair = (1 << (base + u)) | (1 << (base + v))
            require(or5_maj3_form.eval_word(pair) == 1, "MAJ_3 minterm failed")
            require(or5_maj3_form.eval_word(pair ^ (1 << (base + u))) == 0, "var not sensitive")

    or5_maj3_witness = {
        "name": "OR_5 ⋄ MAJ_3",
        "outer": "OR_5",
        "inner": "MAJ_3",
        "inner_balanced": True,
        "n": 15,
        "D_OR_5": 3,
        "D_MAJ_3": 3,
        "naive_D": 6,
        "achieved_D": 5,
        "delta_D_achieved": 1,
        "naive_L": 25,
        "achieved_L": 25,
        "delta_log2_L": 0.0,
        "mechanism": "Pure tree-imbalance rebalancing: MAJ_3 OR-children have depths (1,2) => Kraft weight 6; 5*6=30<=32.",
        "verification": or5_maj3_ver,
    }

    exact_zero_delta_in_grid = [r["name"] for r in grid_records if r["delta_D_proven"] == 0]
    positive_delta_in_grid = [r["name"] for r in grid_records if (r["delta_D_proven"] or 0) > 0]
    balanced_inner_exact_zero = [r["name"] for r in grid_records if r["inner_balanced"] and r["delta_D_proven"] == 0]
    balanced_inner_positive = [r["name"] for r in grid_records if r["inner_balanced"] and (r["delta_D_proven"] or 0) > 0]

    return {
        "parity3_iterated": parity3_records,
        "parity2_iterated": parity2_records,
        "small_grid_search": grid_records,
        "balanced_inner_imbalance_witness": or5_maj3_witness,
        "summary": {
            "grid_total_pairs": len(grid_records),
            "exact_zero_delta_D_count": len(exact_zero_delta_in_grid),
            "positive_delta_D_in_grid": positive_delta_in_grid,
            "balanced_inner_exact_zero_delta_D": balanced_inner_exact_zero,
            "balanced_inner_positive_delta_D_in_grid": balanced_inner_positive,
            "balanced_inner_outside_grid_witness": "OR_5 ⋄ MAJ_3 (n=15, Delta_D=+1, L=25, pure Kraft imbalance 5*6=30<=32)",
            "parity3_asymptotic_rate_bits_per_layer": round(asym_rate, 6),
        },
    }


# ---------------------------------------------------------------------------
# Probe C: Catalytic / Residual Reuse (`r <- r + f(.)`) vs. De Morgan Duplication
# ---------------------------------------------------------------------------

class AlgTreeNode:
    """Binary arithmetic tree over Z_m with linear (a*L + b*R) and bilinear (L * R) gates."""

    def __init__(
        self,
        kind: str,  # "leaf" | "lin" | "mul"
        var_idx: Optional[int] = None,
        a_coeff: int = 1,
        b_coeff: int = 1,
        left: Optional["AlgTreeNode"] = None,
        right: Optional["AlgTreeNode"] = None,
    ) -> None:
        self.kind = kind
        self.var_idx = var_idx
        self.a_coeff = a_coeff
        self.b_coeff = b_coeff
        self.left = left
        self.right = right

    def eval_direct(self, xs: Sequence[int], mod_m: int) -> int:
        if self.kind == "leaf":
            require(self.var_idx is not None, "Leaf missing var_idx")
            return xs[self.var_idx] % mod_m
        require(self.left is not None and self.right is not None, "Malformed AlgTreeNode")
        lv = self.left.eval_direct(xs, mod_m)
        rv = self.right.eval_direct(xs, mod_m)
        if self.kind == "lin":
            return (self.a_coeff * lv + self.b_coeff * rv) % mod_m
        if self.kind == "mul":
            return (lv * rv) % mod_m
        raise RuntimeError(f"Unknown AlgTreeNode kind: {self.kind}")


def build_height_h_tree(h: int, mode: str, mod_m: int) -> AlgTreeNode:
    """Build deterministic height-h complete binary tree over Z_m.

    mode == "all_mul": every internal gate is multiplication (worst-case non-linear tree).
    mode == "alternating": even levels are linear (a*L + b*R), odd levels are multiplication (L*R).
    """
    def rec(depth_left: int, leaf_offset: int, level_idx: int) -> Tuple[AlgTreeNode, int]:
        if depth_left == 0:
            return AlgTreeNode("leaf", var_idx=leaf_offset), leaf_offset + 1
        l_node, nxt = rec(depth_left - 1, leaf_offset, level_idx + 1)
        r_node, nxt2 = rec(depth_left - 1, nxt, level_idx + 1)
        if mode == "all_mul" or (mode == "alternating" and (depth_left % 2 == 1)):
            return AlgTreeNode("mul", left=l_node, right=r_node), nxt2
        a_c = 1
        b_c = (2 % mod_m) if mod_m == 3 and (level_idx % 2 == 1) else 1
        return AlgTreeNode("lin", a_coeff=a_c, b_coeff=b_c, left=l_node, right=r_node), nxt2

    root, total_leaves = rec(h, 0, 0)
    require(total_leaves == (1 << h), "Unexpected leaf count in height-h tree")
    return root


def catalytic_eval_add(
    node: AlgTreeNode,
    target_reg: int,
    coeff: int,
    xs: Sequence[int],
    regs: List[int],
    mod_m: int,
    stats: Dict[str, int],
) -> None:
    """Ben-Or-Cleve / Cook-Mertz style 3-register catalytic evaluation:

      regs[target_reg] <- (regs[target_reg] + coeff * val(node)) mod mod_m

    preserving BOTH other registers in `regs` (length 3) identically, with ZERO erasure!
    """
    c = coeff % mod_m
    if c == 0:
        return
    if node.kind == "leaf":
        require(node.var_idx is not None, "Leaf missing var_idx")
        regs[target_reg] = (regs[target_reg] + c * xs[node.var_idx]) % mod_m
        stats["leaf_reads"] += 1
        stats["reg_ops"] += 1
        return

    require(node.left is not None and node.right is not None, "Malformed AlgTreeNode")
    if node.kind == "lin":
        catalytic_eval_add(node.left, target_reg, (c * node.a_coeff) % mod_m, xs, regs, mod_m, stats)
        catalytic_eval_add(node.right, target_reg, (c * node.b_coeff) % mod_m, xs, regs, mod_m, stats)
        return

    # Multiplication gate: choose the other two registers as dirty catalysts (cat_a, cat_b)
    others = [idx for idx in range(3) if idx != target_reg]
    cat_a, cat_b = others[0], others[1]

    # Exact 10-step catalytic bilinear identity:
    # (a0 + x)(b0 + y) - a0(b0 + y) - (a0 + x)b0 + a0 b0 = x*y (mod m)
    catalytic_eval_add(node.left, cat_a, 1, xs, regs, mod_m, stats)
    catalytic_eval_add(node.right, cat_b, 1, xs, regs, mod_m, stats)
    regs[target_reg] = (regs[target_reg] + c * regs[cat_a] * regs[cat_b]) % mod_m
    stats["reg_ops"] += 1

    catalytic_eval_add(node.left, cat_a, mod_m - 1, xs, regs, mod_m, stats)
    regs[target_reg] = (regs[target_reg] - c * regs[cat_a] * regs[cat_b]) % mod_m
    stats["reg_ops"] += 1

    catalytic_eval_add(node.right, cat_b, mod_m - 1, xs, regs, mod_m, stats)
    catalytic_eval_add(node.left, cat_a, 1, xs, regs, mod_m, stats)
    regs[target_reg] = (regs[target_reg] - c * regs[cat_a] * regs[cat_b]) % mod_m
    stats["reg_ops"] += 1

    catalytic_eval_add(node.left, cat_a, mod_m - 1, xs, regs, mod_m, stats)
    regs[target_reg] = (regs[target_reg] + c * regs[cat_a] * regs[cat_b]) % mod_m
    stats["reg_ops"] += 1


def enumerate_mod_vectors(n_vars: int, mod_m: int, max_samples: int, seed: int) -> List[Tuple[int, ...]]:
    total = mod_m ** n_vars
    if total <= max_samples:
        out: List[Tuple[int, ...]] = []
        for idx in range(total):
            v = idx
            tup = []
            for _ in range(n_vars):
                tup.append(v % mod_m)
                v //= mod_m
            out.append(tuple(tup))
        return out
    rng = random.Random(seed)
    out = [tuple([0] * n_vars), tuple([1] * n_vars), tuple([mod_m - 1] * n_vars)]
    while len(out) < max_samples:
        out.append(tuple(rng.randrange(mod_m) for _ in range(n_vars)))
    return out


def verify_catalytic_suite() -> List[Dict[str, Any]]:
    records: List[Dict[str, Any]] = []
    for mod_m in (2, 3):
        for h in (2, 3, 4):
            for mode in ("alternating", "all_mul"):
                tree = build_height_h_tree(h, mode=mode, mod_m=mod_m)
                n_leaves = 1 << h
                # Test across ALL m^3 initial catalyst states (r0, c1, c2) on deterministic input vectors
                x_vectors = enumerate_mod_vectors(n_leaves, mod_m, max_samples=16, seed=6000 + 100 * mod_m + h)
                init_states = enumerate_mod_vectors(3, mod_m, max_samples=27, seed=1)
                total_runs = 0
                leaf_reads_per_run = -1
                reg_ops_per_run = -1
                for xs in x_vectors:
                    expected = tree.eval_direct(xs, mod_m)
                    for r0, c1, c2 in init_states:
                        regs = [r0, c1, c2]
                        stats = {"leaf_reads": 0, "reg_ops": 0}
                        catalytic_eval_add(tree, 0, 1, xs, regs, mod_m, stats)
                        require(
                            regs[0] == (r0 + expected) % mod_m,
                            f"Catalytic target mismatch (mod={mod_m}, h={h}, mode={mode})",
                        )
                        require(
                            regs[1] == c1 and regs[2] == c2,
                            f"Catalytic restoration failed (mod={mod_m}, h={h}, mode={mode}): {(regs[1], regs[2])} != {(c1, c2)}",
                        )
                        if leaf_reads_per_run == -1:
                            leaf_reads_per_run = stats["leaf_reads"]
                            reg_ops_per_run = stats["reg_ops"]
                        else:
                            require(leaf_reads_per_run == stats["leaf_reads"], "Non-oblivious leaf reads")
                        total_runs += 1
                records.append({
                    "mod_m": mod_m,
                    "height_h": h,
                    "mode": mode,
                    "tree_leaves": n_leaves,
                    "registers_used": 3,
                    "erased_registers": 0,
                    "initial_catalyst_states_tested": len(init_states),
                    "input_vectors_tested": len(x_vectors),
                    "total_verified_runs": total_runs,
                    "leaf_reads_per_eval": leaf_reads_per_run,
                    "register_ops_per_eval": reg_ops_per_run,
                    "revisit_blowup_ratio_reads_over_leaves": round(leaf_reads_per_run / n_leaves, 4),
                })
    return records


def build_layered_fanout2_dag_witnesses(max_h: int = 5) -> List[Dict[str, Any]]:
    """Explicit O(h)-gate DAG using fanout-2 reuse (XOR-chain / MAJ-XOR step) vs De Morgan unfolding.

    DAG at height h:
      g_0 = x_0
      g_i = (g_{i-1} & ~y_i) | (~g_{i-1} & y_i)   (an XOR gate reusing g_{i-1} and ~g_{i-1} twice!)
    Wait: in a DAG, g_i uses 1 XOR gate (or 3 De Morgan gates: g_{i-1}, ~g_{i-1} share the wire g_{i-1}),
    so total DAG size is 3*h De Morgan gates (or h XOR gates) on n = h+1 variables.
    Wait: Parity_{h+1} has cross-block cancellation down to Rychkov(h+1) = Theta(h^2),
    whereas replacing y_i with independent NM3_Bal(blk_i) blocks gives:
      DAG gates = 6*(h+1) + 3*h = O(h),
      De Morgan formula lower bound = Khrapchenko(Parity_{h+1} ⋄ NM3_Bal) = 4*(h+1)^2,
      and naive DAG-to-tree unfolding without cancellation has 6 * (2^{h+1} - 1) leaves (exponential 2^h!).
    """
    fns = standard_functions()
    nm3_bal = fns["NM3_Bal"]
    khr_nm3 = khrapchenko_bound(nm3_bal)["bound"]  # 4.0
    require(abs(khr_nm3 - 4.0) < 1e-9, "NM3_Bal Khrapchenko must be 4.0")

    rows: List[Dict[str, Any]] = []
    for h in range(1, max_h + 1):
        m = h + 1  # number of NM3_Bal blocks
        # DAG size: each block NM3_Bal needs 5 gates (6 leaves); chaining h XORs needs 3*h De Morgan gates (or h XOR gates).
        dag_demorgan_gates = 5 * m + 3 * h
        dag_input_reads = 6 * m
        # Naive unfolding of chained g_i = (g_{i-1} & ~B_i) | (~g_{i-1} & B_i) into a De Morgan tree:
        # U(1) = 6, U(m) = 2 * U(m-1) + 2 * 6 => U(m) = 9 * 2^m - 12 (exponential 2^m!)
        unfolded_chain_leaves = 6
        for _ in range(2, m + 1):
            unfolded_chain_leaves = 2 * unfolded_chain_leaves + 12
        # Even WITH optimal tree rebalancing (balanced Parity_m ⋄ NM3_Bal):
        # Every De Morgan formula MUST have >= Khr(Parity_m ⋄ NM3_Bal) = 4 * m^2 leaves!
        khr_lb = int(round(4.0 * m * m))
        # Balanced XOR-tree unfolding gives L(Parity_m) * L(NM3_Bal) leaves (can merge across Parity_m)
        dp, _ = rychkov_parity_optimal_leaves_dp(m)
        balanced_unfolded_leaves = dp[m] * 6
        rows.append({
            "h_layers": h,
            "num_blocks_m": m,
            "total_vars_n": 3 * m,
            "dag_demorgan_gates_O_m": dag_demorgan_gates,
            "dag_input_reads_O_m": dag_input_reads,
            "naive_chain_unfolded_leaves_exp_2_pow_m": unfolded_chain_leaves,
            "balanced_parity_tree_leaves": balanced_unfolded_leaves,
            "exact_khrapchenko_formula_lb_4_m_sq": khr_lb,
            "exponential_unfolding_ratio": round(unfolded_chain_leaves / dag_input_reads, 3),
            "irreducible_quadratic_blowup_ratio": round(khr_lb / dag_input_reads, 3),
        })
    return rows


def run_probe_c() -> Dict[str, Any]:
    catalytic_runs = verify_catalytic_suite()
    fns = standard_functions()
    dp, _ = rychkov_parity_optimal_leaves_dp(32)

    # Witness contrast table: Parity, OR, XOR_2 ⋄ MAJ_3, XOR_2 ⋄ NM3_Bal
    witness_comparisons: List[Dict[str, Any]] = []

    # 1. Parity_n for n in {2, 3, 4, 8, 9, 16}
    for n in (2, 3, 4, 8, 9, 16):
        witness_comparisons.append({
            "witness": f"Parity_{n}",
            "n": n,
            "catalytic_or_dag_space_bits": 1,
            "catalytic_or_dag_leaf_reads": n,
            "catalytic_or_dag_gates": max(1, n - 1),
            "demorgan_formula_leaves_exact": dp[n],
            "khrapchenko_lb": n * n,
            "cancellation_saves_vs_naive_chain": (3 * (1 << (n - 1)) - 2) - dp[n] if n <= 16 else None,
            "blowup_mechanism": "Linear XOR over Z_2 needs 1 accumulator bit & n reads; De Morgan duplicates both arms at each XOR -> Theta(n^2) minimum leaves.",
        })

    # 2. OR_n for n in {2, 4, 8, 16}
    for n in (2, 4, 8, 16):
        h = n.bit_length() - 1
        # In 3-register catalytic all-mul evaluation of 1 - prod(1 - x_i) mod 2, height h -> 6^h leaf reads!
        cat_reads = 6 ** h
        witness_comparisons.append({
            "witness": f"OR_{n}",
            "n": n,
            "catalytic_3reg_space_bits": 3,
            "catalytic_3reg_leaf_reads_all_mul": cat_reads,
            "demorgan_formula_leaves_exact": n,
            "demorgan_formula_depth_exact": h,
            "blowup_mechanism": "De Morgan OR_n is already an O(n)-leaf tree; 3-register catalytic bilinear reuse saves registers (O(1) space) by repeating leaf reads O(6^h) times.",
        })

    # 3 & 4. XOR_2 ⋄ MAJ_3 and XOR_2 ⋄ NM3_Bal (plus scaled Parity_4 ⋄ NM3_Bal)
    for f_n, g_n in (("XOR_2", "MAJ_3"), ("XOR_2", "NM3_Bal")):
        f, g = fns[f_n], fns[g_n]
        comp = compose_functions(f, g)
        khr = khrapchenko_bound(comp)["bound"]
        l_g = 5 if g_n == "MAJ_3" else 6
        dag_reads = 2 * l_g
        naive_formula_l = 4 * l_g
        # Exact depth is 5 (proved in Probe B)
        witness_comparisons.append({
            "witness": comp.name,
            "n": comp.n,
            "dag_space_bits_for_inner_wires": 2,
            "dag_inner_leaf_evals_no_dup": dag_reads,
            "demorgan_formula_naive_leaves": naive_formula_l,
            "demorgan_formula_khrapchenko_lb": math.ceil(khr - 1e-12),
            "demorgan_formula_exact_depth": 5,
            "blowup_mechanism": (
                f"XOR_2 duplicates both {g_n} wires (+ and - polarities), preventing sharing across disjoint blocks; "
                f"Khrapchenko={khr:.2f} rigorously forbids shrinking below {math.ceil(khr - 1e-12)} leaves."
            ),
        })

    layered_dag_rows = build_layered_fanout2_dag_witnesses(max_h=5)

    return {
        "cook_mertz_3reg_catalytic_runs": catalytic_runs,
        "witness_comparisons": witness_comparisons,
        "layered_fanout2_dag_vs_formula": layered_dag_rows,
        "structural_conclusion": (
            "Catalytic reuse `r <- r + f(.) mod m` eliminates destructive register erasure (constant 3 registers "
            "independent of height h), but it is a space-vs-recomputation tradeoff on DAGs/trees: unfolding "
            "catalytic or fanout-2 DAG reuse into a De Morgan formula / KW tree duplicates subtrees exponentially "
            "(or quadratically even after optimal Parity algebraic cancellation), never beating L(g)^t without "
            "cross-block cancellation."
        ),
    }


def main() -> None:
    t_start = time.time()
    probe_a = run_probe_a()
    t_a = time.time() - t_start

    t_b0 = time.time()
    probe_b = run_probe_b()
    t_b = time.time() - t_b0

    t_c0 = time.time()
    probe_c = run_probe_c()
    t_c = time.time() - t_c0

    total_sec = round(time.time() - t_start, 3)

    payload = {
        "schema_version": "krw_cut2_probe_v1",
        "elapsed_sec": {
            "probe_a": round(t_a, 3),
            "probe_b": round(t_b, 3),
            "probe_c": round(t_c, 3),
            "total": total_sec,
        },
        "probe_a_iterated_imbalance": probe_a,
        "probe_b_parity_and_balanced_search": probe_b,
        "probe_c_catalytic_vs_tree_duplication": probe_c,
    }

    out_path = Path(__file__).resolve().parent / "results" / "cut2_deficit_and_catalytic_probe.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print("=== CUT 2: DEFICIT ITERATION & CATALYTIC REUSE PROBE ===")
    print(f"Total elapsed: {total_sec:.3f}s (A={t_a:.3f}s, B={t_b:.3f}s, C={t_c:.3f}s)")
    print("\n--- Probe A1: OR_m ⋄ NM4_Sk ---")
    for r in probe_a["or_m_compose_nm4_sk"]:
        print(
            f"  {r['name']:14s} n={r['total_n']:2d} D={r['exact_D']} (naive {r['naive_D_sum']}) "
            f"Delta_D={r['delta_D']:+d} L={r['exact_L']:2d} (naive {r['naive_L_prod']:2d}) "
            f"Kraft={r['read_once_kraft_weight']}/{r['kraft_capacity_at_ceil_log2_4m']}"
        )
    print("\n--- Probe A2: NM4_Sk^{⋄ t} (Read-Once Exact) ---")
    for r in probe_a["nm4_sk_iterated"]:
        print(
            f"  t={r['t']} n={r['total_n']:4d} D_ro={r['D_read_once_exact']:2d} (3t={r['t_times_D']:2d}) "
            f"Delta_D_ro={r['delta_D_read_once']} L={r['L_exact']:4d} Delta_logL={r['delta_log2_L']} "
            f"W/2^3t={r['kraft_ratio_W_over_2_pow_3t']}"
        )
    print("\n--- Probe A3: (OR_3 ⋄ NM4_Sk)^{⋄ t} (Read-Once Exact) ---")
    for r in probe_a["or3_nm4_sk_iterated"]:
        print(
            f"  t={r['t']} n={r['total_n']:5d} D_ro={r['D_read_once_exact']:2d} (4t={r['t_times_D_h1']:2d}, 5t={r['t_times_unrebalanced_OR3_plus_NM4']:2d}) "
            f"Delta_vs_4t={r['delta_D_vs_h1']} Delta_vs_5t={r['delta_D_vs_unrebalanced_5t']} "
            f"L={r['L_exact']:5d} Delta_logL={r['delta_log2_L']}"
        )
    print("\n--- Probe B1: Parity_3^{⋄ t} vs 10^t ---")
    for r in probe_b["parity3_iterated"]:
        print(
            f"  t={r['t']} N={r['N']:3d} L_opt={r['L_optimal_rychkov']:6d} 10^t={r['L_naive_10_pow_t']:7d} "
            f"L/N^2={r['ratio_L_over_N_squared']:.6f} Delta_logL={r['delta_log2_L']:.6f} rate={r['delta_log2_L_per_t']:.6f}"
        )
    print("\n--- Probe B2 Summary ---")
    print(json.dumps(probe_b["summary"], indent=2))
    print("\n--- Probe C: Catalytic 3-Register Verification (sample) ---")
    for r in probe_c["cook_mertz_3reg_catalytic_runs"]:
        print(
            f"  Z_{r['mod_m']} h={r['height_h']} mode={r['mode']:11s} runs={r['total_verified_runs']:3d} "
            f"regs={r['registers_used']} erased={r['erased_registers']} leaf_reads={r['leaf_reads_per_eval']}/{r['tree_leaves']}"
        )
    print(f"\nWrote JSON results to: {out_path}")


if __name__ == "__main__":
    main()
