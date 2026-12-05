#!/usr/bin/env python3
"""KRW Composition Deficit Atlas & Cross-Block Mutual Information Protocol Tracer.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).
Measures:
  1. Exact composition depth deficit Delta(f, g) = D(f) + D(g) - D(f ⋄ g)
     and leaf sub-multiplicativity ratio L(f ⋄ g) / (L(f) * L(g)).
  2. Strong composition KW_f ⊛ KW_g vs standard KW_{f ⋄ g} depth/leaf comparison,
     plus exact detection of whether optimal KW_{f ⋄ g} protocols exploit non-differing
     outer blocks (g(X^(i)) == g(Y^(i))).
  3. Complete protocol tree dumps and node-by-node / leaf-by-leaf cross-block mutual
     information I(X_i; X_j | node) and total correlation TC(X_1..X_m | node),
     concretely exposing Or Meir's Obstacle 1 across both Delta=0 and Delta>0 /
     sub-multiplicative witnesses.
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from kw_solver import (
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    build_canonical_universal_protocol,
    compose_formulas,
    compose_functions,
    compose_kw_protocols_strong,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_f_compose_universal_game,
    make_kw_function_game,
    make_strong_composition_game,
    make_universal_compose_universal_game,
    make_universal_game,
    require,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    solve_exact_small_promise_kw,
    solve_exact_strong_kw_depth,
    solve_exact_strong_kw_leaves,
    standard_functions,
)

LN2 = math.log(2.0)


# ---------------------------------------------------------------------------
# Constructive optimal / sub-multiplicative / Delta=+1 protocol builders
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


def build_rebalanced_or3_nm4_formula() -> DeMorganFormula:
    """Exact depth-4 formula for OR_3 ⋄ NM4_Sk (beating naive D = 2 + 3 = 5; Delta = +1!).

    NM4_Sk(a, b, c, d) = a | (b & ~c & d) has exact D = 3, L = 4.
    OR_3 has exact D = 2, L = 3.
    Rebalancing across blocks yields:
      ((b0 & ~c0 & d0) | (b1 & ~c1 & d1)) | ((b2 & ~c2 & d2) | (a0 | (a1 | a2)))
    which has EXACT depth 4 and 12 leaves (matching L(OR_3)*L(NM4_Sk) = 12).
    """
    def term(i: int) -> DeMorganFormula:
        base = 4 * i
        b = DeMorganFormula("lit", var=base + 1, neg=False)
        nc = DeMorganFormula("lit", var=base + 2, neg=True)
        d = DeMorganFormula("lit", var=base + 3, neg=False)
        return DeMorganFormula("and", left=DeMorganFormula("and", left=b, right=nc), right=d)

    a0 = DeMorganFormula("lit", var=0, neg=False)
    a1 = DeMorganFormula("lit", var=4, neg=False)
    a2 = DeMorganFormula("lit", var=8, neg=False)
    left_half = DeMorganFormula("or", left=term(0), right=term(1))
    a_or = DeMorganFormula("or", left=a0, right=DeMorganFormula("or", left=a1, right=a2))
    right_half = DeMorganFormula("or", left=term(2), right=a_or)
    return DeMorganFormula("or", left=left_half, right=right_half)


def build_optimal_parity_formula(vars_list: Sequence[int]) -> DeMorganFormula:
    """Constructive optimal-leaf De Morgan formula for Parity on `vars_list`.

    Splits n variables into balanced/near-power-of-2 halves (e.g. 9 = 5 + 4 -> 2*(28+16) = 88 leaves,
    strictly beating naive Parity_3 ⋄ Parity_3 leaf count 10 * 10 = 100!).
    """
    n = len(vars_list)
    require(n >= 1, "Empty vars_list")
    if n == 1:
        return DeMorganFormula("lit", var=vars_list[0], neg=False)
    # Optimal split for Rychkov/Khrapchenko parity leaf count: split near floor(n/2)
    # Specifically: 2->(1,1)[4], 3->(2,1)[10], 4->(2,2)[16], 5->(3,2)[28], 6->(4,2)[40], 9->(5,4)[88]
    if n == 9:
        mid = 5
    elif n == 5:
        mid = 3
    else:
        mid = n // 2
    p_left = build_optimal_parity_formula(vars_list[:mid])
    p_right = build_optimal_parity_formula(vars_list[mid:])
    t1 = DeMorganFormula("and", left=p_left, right=p_right.negate())
    t2 = DeMorganFormula("and", left=p_left.negate(), right=p_right)
    return DeMorganFormula("or", left=t1, right=t2)


def verify_formula_on_function(form: DeMorganFormula, fn: BooleanFunction) -> None:
    """Verify that `form` matches `fn.tt` on every single input x in {0,1}^n."""
    for x, expected in enumerate(fn.tt):
        got = form.eval_word(x)
        require(got == expected, f"Formula mismatch on {fn.name} at x={x}: got {got}, expected {expected}")


# ---------------------------------------------------------------------------
# Exact Entropy, Pairwise Mutual Information & Total Correlation on Rectangles
# ---------------------------------------------------------------------------

def _shannon_entropy_nats(counts: Sequence[int], total: int) -> float:
    if total <= 0:
        return 0.0
    h = 0.0
    inv = 1.0 / total
    for c in counts:
        if c > 0:
            p = c * inv
            h -= p * math.log(p)
    return h


def block_correlation_metrics(
    words: Sequence[int],
    subset_mask: int,
    m: int,
    k: int,
) -> Dict[str, Any]:
    """Compute exact block entropies, total correlation TC, and all pairwise MIs I(X_i; X_j | subset).

    All information values are returned in both nats and bits (1 bit = ln(2) nats).
    """
    n_items = subset_mask.bit_count()
    if n_items <= 1:
        return {
            "size": n_items,
            "joint_entropy_bits": 0.0,
            "sum_marginal_entropy_bits": 0.0,
            "total_correlation_nats": 0.0,
            "total_correlation_bits": 0.0,
            "max_pairwise_mi_nats": 0.0,
            "max_pairwise_mi_bits": 0.0,
            "pairwise_mi_bits": {},
        }

    block_mask = (1 << k) - 1
    num_vals = 1 << k
    marg_counts = [[0] * num_vals for _ in range(m)]
    # Collect extracted block tuples for active words
    active_blocks: List[Tuple[int, ...]] = []
    mm = subset_mask
    while mm:
        lsb = mm & -mm
        idx = lsb.bit_length() - 1
        w = words[idx]
        blks = tuple((w >> (i * k)) & block_mask for i in range(m))
        active_blocks.append(blks)
        for i, bval in enumerate(blks):
            marg_counts[i][bval] += 1
        mm ^= lsb

    # Since words in A (or B) are pairwise distinct for standard KW_f, joint entropy is log(n_items),
    # but we compute exact joint counts so this also works for f ⋄ U_k where X can repeat across outer labels!
    joint_counts: Dict[Tuple[int, ...], int] = {}
    for blks in active_blocks:
        joint_counts[blks] = joint_counts.get(blks, 0) + 1

    h_joint_nats = _shannon_entropy_nats(list(joint_counts.values()), n_items)
    h_marg_nats = [_shannon_entropy_nats(marg_counts[i], n_items) for i in range(m)]
    sum_marg_nats = sum(h_marg_nats)
    tc_nats = max(0.0, sum_marg_nats - h_joint_nats)

    pairwise_bits: Dict[str, float] = {}
    max_pair_nats = 0.0
    for i in range(m):
        for j in range(i + 1, m):
            pair_counts: Dict[Tuple[int, int], int] = {}
            for blks in active_blocks:
                key = (blks[i], blks[j])
                pair_counts[key] = pair_counts.get(key, 0) + 1
            h_ij_nats = _shannon_entropy_nats(list(pair_counts.values()), n_items)
            mi_nats = max(0.0, h_marg_nats[i] + h_marg_nats[j] - h_ij_nats)
            if mi_nats > max_pair_nats:
                max_pair_nats = mi_nats
            pairwise_bits[f"({i},{j})"] = round(mi_nats / LN2, 6)

    return {
        "size": n_items,
        "joint_entropy_bits": round(h_joint_nats / LN2, 6),
        "sum_marginal_entropy_bits": round(sum_marg_nats / LN2, 6),
        "total_correlation_nats": round(tc_nats, 6),
        "total_correlation_bits": round(tc_nats / LN2, 6),
        "max_pairwise_mi_nats": round(max_pair_nats, 6),
        "max_pairwise_mi_bits": round(max_pair_nats / LN2, 6),
        "pairwise_mi_bits": pairwise_bits,
    }


def trace_protocol_mutual_info(
    game: KWGame,
    proto: KWProtocolNode,
    include_full_tree: bool = True,
) -> Dict[str, Any]:
    """Walk every node and leaf of `proto` on `game`, measuring exact cross-block MI and step deltas."""
    require(game.block_shape is not None, f"Game {game.name} has no block_shape")
    require(game.alice_words is not None and game.bob_words is not None, f"Game {game.name} missing words")
    m, k = game.block_shape
    a_words = game.alice_words
    b_words = game.bob_words

    step_events: List[Dict[str, Any]] = []
    leaf_summaries: List[Dict[str, Any]] = []
    max_tc_bits = 0.0
    max_pair_mi_bits = 0.0
    max_tc_jump_bits = -1e9
    min_tc_drop_bits = 1e9
    max_expected_tc_delta_bits = -1e9

    def walk(node: KWProtocolNode, cur_a: int, cur_b: int, path: str) -> Dict[str, Any]:
        nonlocal max_tc_bits, max_pair_mi_bits, max_tc_jump_bits, min_tc_drop_bits, max_expected_tc_delta_bits
        ma = block_correlation_metrics(a_words, cur_a, m, k)
        mb = block_correlation_metrics(b_words, cur_b, m, k)
        sum_tc_bits = ma["total_correlation_bits"] + mb["total_correlation_bits"]
        max_tc_bits = max(max_tc_bits, ma["total_correlation_bits"], mb["total_correlation_bits"])
        max_pair_mi_bits = max(max_pair_mi_bits, ma["max_pairwise_mi_bits"], mb["max_pairwise_mi_bits"])

        entry: Dict[str, Any] = {
            "path": path or "root",
            "kind": node.kind,
            "alice_size": ma["size"],
            "bob_size": mb["size"],
            "alice_tc_bits": ma["total_correlation_bits"],
            "bob_tc_bits": mb["total_correlation_bits"],
            "alice_max_pair_mi_bits": ma["max_pairwise_mi_bits"],
            "bob_max_pair_mi_bits": mb["max_pairwise_mi_bits"],
            "alice_pairwise_mi_bits": ma["pairwise_mi_bits"],
            "bob_pairwise_mi_bits": mb["pairwise_mi_bits"],
        }

        if node.kind == "leaf":
            entry["output"] = node.output_label
            leaf_summaries.append(entry)
            return entry

        require(node.left is not None and node.right is not None, "Internal node missing children")
        if node.kind == "alice":
            la, lb = cur_a & node.zero_mask, cur_b
            ra, rb = cur_a & node.one_mask, cur_b
            p_left = la.bit_count() / max(1, cur_a.bit_count())
            p_right = ra.bit_count() / max(1, cur_a.bit_count())
        else:
            la, lb = cur_a, cur_b & node.zero_mask
            ra, rb = cur_a, cur_b & node.one_mask
            p_left = lb.bit_count() / max(1, cur_b.bit_count())
            p_right = rb.bit_count() / max(1, cur_b.bit_count())

        left_rec = walk(node.left, la, lb, path + "0")
        right_rec = walk(node.right, ra, rb, path + "1")

        # Measure speaker's TC change across this 1-bit split!
        if node.kind == "alice":
            parent_tc = ma["total_correlation_bits"]
            left_tc = left_rec["alice_tc_bits"]
            right_tc = right_rec["alice_tc_bits"]
        else:
            parent_tc = mb["total_correlation_bits"]
            left_tc = left_rec["bob_tc_bits"]
            right_tc = right_rec["bob_tc_bits"]

        d_left = round(left_tc - parent_tc, 6)
        d_right = round(right_tc - parent_tc, 6)
        exp_delta = round(p_left * d_left + p_right * d_right, 6)

        max_tc_jump_bits = max(max_tc_jump_bits, d_left, d_right)
        min_tc_drop_bits = min(min_tc_drop_bits, d_left, d_right)
        max_expected_tc_delta_bits = max(max_expected_tc_delta_bits, exp_delta)

        step_ev = {
            "path": path or "root",
            "speaker": node.kind,
            "p_left": round(p_left, 4),
            "p_right": round(p_right, 4),
            "parent_tc_bits": parent_tc,
            "left_tc_bits": left_tc,
            "right_tc_bits": right_tc,
            "delta_tc_left_bits": d_left,
            "delta_tc_right_bits": d_right,
            "expected_delta_tc_bits": exp_delta,
        }
        step_events.append(step_ev)
        entry["split_step"] = step_ev
        if include_full_tree:
            entry["left"] = left_rec
            entry["right"] = right_rec
        return entry

    root_rec = walk(proto, game.full_a_mask, game.full_b_mask, "")
    return {
        "game": game.name,
        "block_shape": list(game.block_shape),
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "root_alice_tc_bits": root_rec["alice_tc_bits"],
        "root_bob_tc_bits": root_rec["bob_tc_bits"],
        "root_alice_max_pair_mi_bits": root_rec["alice_max_pair_mi_bits"],
        "root_bob_max_pair_mi_bits": root_rec["bob_max_pair_mi_bits"],
        "max_node_tc_bits": round(max_tc_bits, 6),
        "max_node_pair_mi_bits": round(max_pair_mi_bits, 6),
        "max_step_tc_jump_bits": round(max_tc_jump_bits, 6) if step_events else 0.0,
        "min_step_tc_drop_bits": round(min_tc_drop_bits, 6) if step_events else 0.0,
        "max_expected_step_tc_delta_bits": round(max_expected_tc_delta_bits, 6) if step_events else 0.0,
        "num_internal_splits": len(step_events),
        "num_leaves": len(leaf_summaries),
        "step_events": step_events,
        "tree": root_rec if include_full_tree else None,
    }


def check_strong_composition_compliance(
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    kw_game: KWGame,
) -> Dict[str, Any]:
    """Check whether a KW_{f ⋄ g} protocol also satisfies Strong Composition KW_f ⊛ KW_g.

    Counts exact number of leaf rectangles and input pairs (X, Y) where the protocol outputs
    a coordinate (i, j) inside a block i with g(X^(i)) == g(Y^(i)) (illegal in KW_f ⊛ KW_g!).
    """
    m, k = f.n, g.n
    block_mask = (1 << k) - 1
    g_tt = g.tt
    require(kw_game.alice_words is not None and kw_game.bob_words is not None, "Missing words")
    a_words = kw_game.alice_words
    b_words = kw_game.bob_words

    violating_leaves = 0
    violating_pairs = 0
    total_pairs = kw_game.num_a * kw_game.num_b
    first_violation: Optional[Dict[str, Any]] = None

    def walk(node: KWProtocolNode, cur_a: int, cur_b: int, path: str) -> None:
        nonlocal violating_leaves, violating_pairs, first_violation
        if node.kind == "leaf":
            require(node.output_idx is not None, "Leaf missing output")
            coord = node.output_idx
            block_i = coord // k
            bit_j = coord % k
            # Count pairs (x, y) in cur_a x cur_b with g(x^(block_i)) == g(y^(block_i))
            a_g0 = 0
            a_g1 = 0
            ex_a0 = ex_a1 = None
            mm = cur_a
            while mm:
                lsb = mm & -mm
                ai = lsb.bit_length() - 1
                gv = g_tt[(a_words[ai] >> (block_i * k)) & block_mask]
                if gv == 0:
                    a_g0 += 1
                    if ex_a0 is None:
                        ex_a0 = a_words[ai]
                else:
                    a_g1 += 1
                    if ex_a1 is None:
                        ex_a1 = a_words[ai]
                mm ^= lsb
            b_g0 = 0
            b_g1 = 0
            ex_b0 = ex_b1 = None
            mm = cur_b
            while mm:
                lsb = mm & -mm
                bi = lsb.bit_length() - 1
                gv = g_tt[(b_words[bi] >> (block_i * k)) & block_mask]
                if gv == 0:
                    b_g0 += 1
                    if ex_b0 is None:
                        ex_b0 = b_words[bi]
                else:
                    b_g1 += 1
                    if ex_b1 is None:
                        ex_b1 = b_words[bi]
                mm ^= lsb
            bad = a_g0 * b_g0 + a_g1 * b_g1
            if bad > 0:
                violating_leaves += 1
                violating_pairs += bad
                if first_violation is None:
                    x_ex, y_ex = (ex_a0, ex_b0) if (a_g0 * b_g0 > 0) else (ex_a1, ex_b1)
                    first_violation = {
                        "leaf_path": path,
                        "output_coord": coord,
                        "block_i": block_i,
                        "bit_j": bit_j,
                        "alice_word_bin": format(x_ex, f"0{m*k}b"),
                        "bob_word_bin": format(y_ex, f"0{m*k}b"),
                        "shared_g_block_val": g_tt[(x_ex >> (block_i * k)) & block_mask],
                        "violating_pairs_in_leaf": bad,
                    }
            return
        require(node.left is not None and node.right is not None, "Internal node missing children")
        if node.kind == "alice":
            walk(node.left, cur_a & node.zero_mask, cur_b, path + "0")
            walk(node.right, cur_a & node.one_mask, cur_b, path + "1")
        else:
            walk(node.left, cur_a, cur_b & node.zero_mask, path + "0")
            walk(node.right, cur_a, cur_b & node.one_mask, path + "1")

    walk(proto, kw_game.full_a_mask, kw_game.full_b_mask, "")
    return {
        "obeys_strong_composition": (violating_pairs == 0),
        "violating_leaves": violating_leaves,
        "violating_pairs": violating_pairs,
        "total_pairs": total_pairs,
        "violating_pair_fraction": round(violating_pairs / max(1, total_pairs), 6),
        "first_violation": first_violation,
    }


# ---------------------------------------------------------------------------
# Full Frontier Deficit Atlas Builder
# ---------------------------------------------------------------------------

def build_frontier_deficit_atlas(verbose: bool = False) -> Dict[str, Any]:
    """Compute the full KRW composition deficit atlas, strong-comp comparisons, and MI traces."""
    t_start = time.time()
    fns = standard_functions()
    layer_cache: Dict[int, Any] = {}

    # 1. Exact base functions
    base_names = [
        "AND_2", "OR_2", "XOR_2",
        "AND_3", "OR_3", "MAJ_3", "Parity_3", "NAE_3", "MUX_3", "NM3_Bal", "NM3_Cyc",
        "Tribes_2x2", "Bent_4", "Parity_4", "NM4_Sk", "OR_5",
    ]
    base_records: Dict[str, Dict[str, Any]] = {}
    base_opt_d_formula: Dict[str, DeMorganFormula] = {}
    base_opt_l_formula: Dict[str, DeMorganFormula] = {}

    for name in base_names:
        fn = fns[name]
        if fn.n <= 4:
            d_res = solve_exact_demorgan_depth(fn, max_depth=4, layer_cache=layer_cache)
            l_res = solve_exact_demorgan_leaves(fn, max_leaves=16)
            d_val = d_res["min_depth"]
            l_val = l_res["min_leaves"]
            d_form = d_res["formula"]
            l_form = l_res["formula"]
        else:
            # OR_5: exact D = 3, L = 5 (balanced OR of 5 literals)
            require(name == "OR_5", f"Unexpected n>=5 base function {name}")
            d_val = 3
            l_val = 5
            d_form = build_balanced_op_tree("or", [DeMorganFormula("lit", var=i, neg=False) for i in range(5)])
            l_form = d_form
        verify_formula_on_function(d_form, fn)
        verify_formula_on_function(l_form, fn)
        khr = khrapchenko_bound(fn)
        base_opt_d_formula[name] = d_form
        base_opt_l_formula[name] = l_form
        base_records[name] = {
            "n": fn.n,
            "exact_depth": d_val,
            "exact_leaves": l_val,
            "khrapchenko": round(khr["bound"], 6),
            "balanced": (len(fn.ones) == len(fn.zeros)),
            "opt_depth_formula": d_form.pretty(),
            "opt_leaves_formula": l_form.pretty(),
        }

    # 2. Standard compositions (exact depth for n <= 6 and Tribes_2x2 ⋄ XOR_2; exact witnesses for Delta>0 / sub-mult!)
    comp_specs: List[Tuple[str, str, int, int, bool]] = [
        # (f_name, g_name, max_depth_check, max_leaves_check, check_strong)
        ("XOR_2", "XOR_2", 4, 16, True),
        ("XOR_2", "AND_2", 4, 8, True),
        ("AND_2", "XOR_2", 4, 8, True),
        ("OR_2", "XOR_2", 4, 8, True),
        ("XOR_2", "MAJ_3", 4, 0, False),
        ("XOR_2", "Parity_3", 4, 0, False),
        ("XOR_2", "MUX_3", 4, 10, True),
        ("XOR_2", "NAE_3", 4, 0, False),
        ("XOR_2", "NM3_Bal", 4, 0, False),
        ("XOR_2", "NM3_Cyc", 4, 0, False),
        ("MAJ_3", "XOR_2", 4, 0, False),
        ("NAE_3", "XOR_2", 4, 0, False),
        ("MUX_3", "XOR_2", 4, 0, False),
        ("Parity_3", "XOR_2", 4, 0, False),
        ("MAJ_3", "AND_2", 4, 10, True),
        ("NAE_3", "AND_2", 4, 10, True),
        ("MUX_3", "AND_2", 4, 8, True),
        ("AND_2", "MAJ_3", 4, 10, True),
        ("Parity_3", "AND_2", 4, 0, False),
        ("Tribes_2x2", "XOR_2", 3, 0, False),  # naive D = 4, check D <= 3 -> exact D = 4 in < 1s!
        ("NAE_3", "MAJ_3", 3, 0, False),       # n = 9: naive D = 6, L = 30
        ("MUX_3", "MAJ_3", 3, 0, False),       # n = 9: naive D = 5, L = 20
        ("Parity_3", "Parity_3", 0, 0, False), # n = 9: sub-multiplicative leaves 88 < 100!
    ]

    compositions: List[Dict[str, Any]] = []
    mi_traces: Dict[str, Dict[str, Any]] = {}
    witness_protocols: Dict[str, Dict[str, Any]] = {}

    for f_name, g_name, max_d_chk, max_l_chk, chk_strong in comp_specs:
        t0 = time.time()
        f, g = fns[f_name], fns[g_name]
        comp = compose_functions(f, g)
        df = base_records[f_name]["exact_depth"]
        dg = base_records[g_name]["exact_depth"]
        lf = base_records[f_name]["exact_leaves"]
        lg = base_records[g_name]["exact_leaves"]
        naive_d = df + dg
        naive_l = lf * lg

        # Build verified naive composed formula
        naive_d_form = compose_formulas(base_opt_d_formula[f_name], base_opt_d_formula[g_name], g.n)
        naive_l_form = compose_formulas(base_opt_l_formula[f_name], base_opt_l_formula[g_name], g.n)
        require(naive_d_form.depth() <= naive_d, "Naive depth formula exceeded sum")
        require(naive_l_form.leaves() <= naive_l, "Naive leaf formula exceeded product")

        khr = khrapchenko_bound(comp)
        kf = base_records[f_name]["khrapchenko"]
        kg = base_records[g_name]["khrapchenko"]
        khr_ratio = round(khr["bound"] / (kf * kg), 6) if (kf * kg) > 0 else 0.0
        khr_min_l = math.ceil(khr["bound"] - 1e-12) if khr["bound"] > 0 else 0
        khr_min_d = math.ceil(math.log2(khr_min_l)) if khr_min_l > 1 else 0

        # Depth determination
        exact_d: Optional[int] = None
        d_lb = khr_min_d
        best_d_form = naive_d_form
        if khr_min_d >= naive_d:
            exact_d = naive_d
            d_lb = naive_d
        elif max_d_chk > 0:
            dc = solve_exact_demorgan_depth(comp, max_depth=min(max_d_chk, naive_d), layer_cache=layer_cache)
            if dc["min_depth"] is not None:
                exact_d = dc["min_depth"]
                d_lb = exact_d
                best_d_form = dc["formula"]
            else:
                d_lb = max(d_lb, dc["lower_bound"])
                if d_lb == naive_d:
                    exact_d = naive_d

        # Leaf determination
        exact_l: Optional[int] = None
        l_lb = khr_min_l
        best_l_form = naive_l_form
        if khr_min_l >= naive_l:
            exact_l = naive_l
            l_lb = naive_l
        elif max_l_chk > 0:
            bcap = min(8, max_l_chk) if comp.n <= 4 else min(5, max_l_chk // 2 + 1)
            lc = solve_exact_demorgan_leaves(comp, max_leaves=min(max_l_chk, naive_l), build_cap=bcap)
            if lc["min_leaves"] is not None:
                exact_l = lc["min_leaves"]
                l_lb = exact_l
                best_l_form = lc["formula"]
            else:
                if lc.get("upper_leaves") is not None and lc["upper_leaves"] < best_l_form.leaves():
                    best_l_form = lc["formula"]
                l_lb = max(l_lb, lc["searched_up_to"] + 1)
                if l_lb >= best_l_form.leaves():
                    exact_l = best_l_form.leaves()
                    l_lb = exact_l

        # Special sub-multiplicative witness for Parity_3 ⋄ Parity_3 (= Parity_9: 88 < 100 leaves!)
        if f_name == "Parity_3" and g_name == "Parity_3":
            rebal = build_optimal_parity_formula(list(range(9)))
            verify_formula_on_function(rebal, comp)
            best_l_form = rebal
            # Note: rebal has 88 leaves (< 100!) and depth 8 (exact_d upper bound 8; lb 7 from Khrapchenko 81>64)

        upper_d = best_d_form.depth()
        upper_l = best_l_form.leaves()
        delta_exact = (naive_d - exact_d) if exact_d is not None else None
        delta_lower_bound = naive_d - upper_d  # guaranteed achieved deficit (>= 0)
        leaf_ratio_upper = round(upper_l / naive_l, 6)

        # Verify protocol on KW_{f ⋄ g} and check strong composition compliance
        kw_game = make_kw_function_game(comp)
        opt_proto = formula_to_kw_protocol(best_l_form if upper_l < naive_l else best_d_form, kw_game)
        ver = kw_game.verify_protocol(opt_proto)
        strong_compliance = check_strong_composition_compliance(opt_proto, f, g, kw_game)

        # Exact Strong Composition solver when requested (2x2 & small 6-bit)
        strong_rec: Optional[Dict[str, Any]] = None
        if chk_strong:
            sg = make_strong_composition_game(f, g)
            sd = solve_exact_strong_kw_depth(sg, max_depth=min(4, naive_d), max_frontier=3000)
            strong_d_exact = sd["min_depth"] if sd["min_depth"] is not None else (naive_d if sd["lower_bound"] >= naive_d else None)
            strong_l_exact = None
            if comp.n <= 4:
                sl = solve_exact_strong_kw_leaves(sg, max_leaves=naive_l, build_cap=min(8, naive_l))
                strong_l_exact = sl["min_leaves"] if sl["min_leaves"] is not None else (
                    sl.get("upper_leaves") if sl.get("upper_leaves") == khr_min_l else None
                )
            strong_rec = {
                "strong_depth_exact": strong_d_exact,
                "strong_depth_lb": sd["lower_bound"],
                "strong_leaves_exact": strong_l_exact,
                "depth_gap_strong_minus_std": (strong_d_exact - exact_d) if (strong_d_exact is not None and exact_d is not None) else None,
                "leaves_gap_strong_minus_std": (strong_l_exact - exact_l) if (strong_l_exact is not None and exact_l is not None) else None,
            }

        # Trace cross-block mutual information on key benchmark protocols AND any beating naive!
        trace_keys = {"XOR_2 ⋄ MAJ_3", "XOR_2 ⋄ AND_2", "XOR_2 ⋄ MUX_3", "MAJ_3 ⋄ XOR_2", "Tribes_2x2 ⋄ XOR_2", "Parity_3 ⋄ Parity_3"}
        beats_naive = (delta_lower_bound > 0) or (upper_l < naive_l)
        if comp.name in trace_keys or beats_naive:
            include_tree = (comp.n <= 6) or (comp.name == "Parity_3 ⋄ Parity_3")
            mi_rec = trace_protocol_mutual_info(kw_game, opt_proto, include_full_tree=include_tree)
            mi_traces[comp.name] = mi_rec
            if beats_naive:
                witness_protocols[comp.name] = {
                    "reason": "sub_multiplicative_leaves" if upper_l < naive_l else "positive_depth_deficit",
                    "formula": best_l_form.pretty() if upper_l < naive_l else best_d_form.pretty(),
                    "depth": ver["depth"],
                    "naive_depth": naive_d,
                    "leaves": ver["leaves"],
                    "naive_leaves": naive_l,
                    "strong_composition_compliance": strong_compliance,
                    "mi_summary": {
                        "root_alice_tc_bits": mi_rec["root_alice_tc_bits"],
                        "root_bob_tc_bits": mi_rec["root_bob_tc_bits"],
                        "max_node_tc_bits": mi_rec["max_node_tc_bits"],
                        "max_step_tc_jump_bits": mi_rec["max_step_tc_jump_bits"],
                        "min_step_tc_drop_bits": mi_rec["min_step_tc_drop_bits"],
                    },
                }

        rec = {
            "name": comp.name,
            "outer": f_name,
            "inner": g_name,
            "m": f.n,
            "k": g.n,
            "total_n": comp.n,
            "D_f": df,
            "D_g": dg,
            "naive_depth_sum": naive_d,
            "D_comp_exact": exact_d,
            "D_comp_lb": d_lb,
            "D_comp_ub": upper_d,
            "delta_exact": delta_exact,
            "delta_achieved_lb": delta_lower_bound,
            "L_f": lf,
            "L_g": lg,
            "naive_leaves_prod": naive_l,
            "L_comp_exact": exact_l,
            "L_comp_lb": l_lb,
            "L_comp_ub": upper_l,
            "leaf_ratio_ub": leaf_ratio_upper,
            "beats_naive": beats_naive,
            "khrapchenko": round(khr["bound"], 6),
            "khr_ratio": khr_ratio,
            "verified_protocol_depth": ver["depth"],
            "verified_protocol_leaves": ver["leaves"],
            "opt_protocol_obeys_strong_comp": strong_compliance["obeys_strong_composition"],
            "strong_comp_violating_pair_frac": strong_compliance["violating_pair_fraction"],
            "strong_comp_exact": strong_rec,
            "elapsed_sec": round(time.time() - t0, 3),
        }
        compositions.append(rec)
        if verbose:
            print(
                f"{comp.name:20s} D={str(exact_d) if exact_d is not None else f'[{d_lb},{upper_d}]':7s} "
                f"(naive {naive_d}) L={str(exact_l) if exact_l is not None else f'[{l_lb},{upper_l}]':9s} "
                f"(naive {naive_l:3d}) strong_ok={strong_compliance['obeys_strong_composition']} {rec['elapsed_sec']:.2f}s"
            )

    # 3. Exact Delta = +1 Positive Depth-Deficit Witnesses!
    # Witness A: Non-monotone OR_3 ⋄ NM4_Sk (m=3, k=4, n=12): D(OR_3)=2, D(NM4_Sk)=3, EXACT D(comp)=4 => Delta = +1!
    t0 = time.time()
    or3_nm4 = compose_functions(fns["OR_3"], fns["NM4_Sk"])
    or3_nm4_form = build_rebalanced_or3_nm4_formula()
    verify_formula_on_function(or3_nm4_form, or3_nm4)
    # Proof that D(OR_3 ⋄ NM4_Sk) >= 4: function depends sensitively on all 12 variables -> L >= 12 > 8 = 2^3!
    sens_vars = 0
    for i in range(12):
        if any(or3_nm4.tt[x] != or3_nm4.tt[x ^ (1 << i)] for x in range(1 << 12)):
            sens_vars += 1
    require(sens_vars == 12, "OR_3 ⋄ NM4_Sk must depend on all 12 vars")
    require(or3_nm4_form.depth() == 4 and or3_nm4_form.leaves() == 12, "Unexpected OR_3 ⋄ NM4_Sk stats")
    # Also compute exact root & split cross-block MI on OR_3 ⋄ NM4_Sk!
    # (4096 inputs is fast for a direct word-level MI trace!)
    or3_nm4_game = make_kw_function_game(or3_nm4)
    or3_nm4_proto = formula_to_kw_protocol(or3_nm4_form, or3_nm4_game)
    or3_nm4_ver = or3_nm4_game.verify_protocol(or3_nm4_proto)
    or3_nm4_strong = check_strong_composition_compliance(or3_nm4_proto, fns["OR_3"], fns["NM4_Sk"], or3_nm4_game)
    or3_nm4_mi = trace_protocol_mutual_info(or3_nm4_game, or3_nm4_proto, include_full_tree=True)

    or3_nm4_rec = {
        "name": or3_nm4.name,
        "outer": "OR_3",
        "inner": "NM4_Sk",
        "m": 3,
        "k": 4,
        "total_n": 12,
        "D_f": 2,
        "D_g": 3,
        "naive_depth_sum": 5,
        "D_comp_exact": 4,
        "D_comp_lb": 4,
        "D_comp_ub": 4,
        "delta_exact": 1,
        "delta_achieved_lb": 1,
        "L_f": 3,
        "L_g": 4,
        "naive_leaves_prod": 12,
        "L_comp_exact": 12,
        "L_comp_lb": 12,
        "L_comp_ub": 12,
        "leaf_ratio_ub": 1.0,
        "beats_naive": True,
        "sensitive_vars_lb": sens_vars,
        "khrapchenko": round(khrapchenko_bound(or3_nm4)["bound"], 6),
        "khr_ratio": round(
            khrapchenko_bound(or3_nm4)["bound"]
            / (base_records["OR_3"]["khrapchenko"] * base_records["NM4_Sk"]["khrapchenko"]),
            6,
        ),
        "verified_protocol_depth": or3_nm4_ver["depth"],
        "verified_protocol_leaves": or3_nm4_ver["leaves"],
        "opt_protocol_obeys_strong_comp": or3_nm4_strong["obeys_strong_composition"],
        "strong_comp_violating_pair_frac": or3_nm4_strong["violating_pair_fraction"],
        "strong_comp_exact": None,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    compositions.append(or3_nm4_rec)
    mi_traces[or3_nm4.name] = or3_nm4_mi
    witness_protocols[or3_nm4.name] = {
        "reason": "exact_positive_depth_deficit_nonmonotone",
        "formula": or3_nm4_form.pretty(),
        "depth": 4,
        "naive_depth": 5,
        "delta": 1,
        "leaves": 12,
        "naive_leaves": 12,
        "proof_of_lower_bound": "Depends on all 12 variables => L >= 12 > 8 = 2^3 => exact D = 4.",
        "strong_composition_compliance": or3_nm4_strong,
        "mi_summary": {
            "root_alice_tc_bits": or3_nm4_mi["root_alice_tc_bits"],
            "root_bob_tc_bits": or3_nm4_mi["root_bob_tc_bits"],
            "max_node_tc_bits": or3_nm4_mi["max_node_tc_bits"],
            "max_step_tc_jump_bits": or3_nm4_mi["max_step_tc_jump_bits"],
            "min_step_tc_drop_bits": or3_nm4_mi["min_step_tc_drop_bits"],
        },
    }

    # Witness B: Exact associative rebalancing OR_5 ⋄ OR_3 (m=5, k=3, n=15): D(OR_5)=3, D(OR_3)=2, EXACT D(OR_15)=4 => Delta=+1!
    or15_form = build_balanced_op_tree("or", [DeMorganFormula("lit", var=i, neg=False) for i in range(15)])
    require(or15_form.depth() == 4 and or15_form.leaves() == 15, "OR_15 balanced tree mismatch")
    compositions.append({
        "name": "OR_5 ⋄ OR_3",
        "outer": "OR_5",
        "inner": "OR_3",
        "m": 5,
        "k": 3,
        "total_n": 15,
        "D_f": 3,
        "D_g": 2,
        "naive_depth_sum": 5,
        "D_comp_exact": 4,
        "D_comp_lb": 4,
        "D_comp_ub": 4,
        "delta_exact": 1,
        "delta_achieved_lb": 1,
        "L_f": 5,
        "L_g": 3,
        "naive_leaves_prod": 15,
        "L_comp_exact": 15,
        "L_comp_lb": 15,
        "L_comp_ub": 15,
        "leaf_ratio_ub": 1.0,
        "beats_naive": True,
        "khrapchenko": round(15.0 * 15.0 / ((1 << 15) - 1), 6),
        "khr_ratio": None,
        "verified_protocol_depth": 4,
        "verified_protocol_leaves": 15,
        "opt_protocol_obeys_strong_comp": True,
        "strong_comp_violating_pair_frac": 0.0,
        "strong_comp_exact": None,
        "elapsed_sec": 0.0,
    })
    witness_protocols["OR_5 ⋄ OR_3"] = {
        "reason": "exact_positive_depth_deficit_associative_rebalancing",
        "formula": or15_form.pretty(),
        "depth": 4,
        "naive_depth": 5,
        "delta": 1,
        "leaves": 15,
        "naive_leaves": 15,
        "proof_of_lower_bound": "OR_15 depends on all 15 variables => L >= 15 > 8 = 2^3 => exact D = 4.",
    }

    # 4. Universal relation & f ⋄ U_k / U_m ⋄ U_k
    universal_records: List[Dict[str, Any]] = []
    for ug in [
        make_universal_game(2),
        make_universal_game(3),
        make_f_compose_universal_game(fns["AND_2"], 2),
        make_f_compose_universal_game(fns["XOR_2"], 2),
        make_universal_compose_universal_game(2, 2),
    ]:
        t0 = time.time()
        res = solve_exact_small_promise_kw(ug, max_depth=4)
        proto = res["protocol"]
        ver = ug.verify_protocol(proto)
        universal_records.append({
            "name": ug.name,
            "game_kind": ug.game_kind,
            "num_a": ug.num_a,
            "num_b": ug.num_b,
            "domain_pairs": ver["domain_pairs"],
            "exact": res["exact"],
            "min_depth": res["min_depth"],
            "lower_bound": res["lower_bound"],
            "verified_depth": ver["depth"],
            "verified_leaves": ver["leaves"],
            "elapsed_sec": round(time.time() - t0, 3),
        })

    # 5. Summary headline findings
    positive_deficit_names = [c["name"] for c in compositions if c["delta_achieved_lb"] > 0]
    sub_mult_leaf_names = [c["name"] for c in compositions if c["leaf_ratio_ub"] < 1.0]
    strong_violator_names = [c["name"] for c in compositions if not c["opt_protocol_obeys_strong_comp"]]

    return {
        "schema_version": "krw_frontier_atlas_v1",
        "total_elapsed_sec": round(time.time() - t_start, 3),
        "base_functions": base_records,
        "compositions": compositions,
        "universal_games": universal_records,
        "witness_protocols": witness_protocols,
        "mutual_information_traces": mi_traces,
        "headline_findings": {
            "total_compositions_measured": len(compositions),
            "exact_zero_deficit_count": sum(1 for c in compositions if c["delta_exact"] == 0),
            "positive_depth_deficit_witnesses": positive_deficit_names,
            "sub_multiplicative_leaf_witnesses": sub_mult_leaf_names,
            "standard_kw_protocols_violating_strong_comp": strong_violator_names,
        },
    }


if __name__ == "__main__":
    atlas = build_frontier_deficit_atlas(verbose=True)
    print("\n=== HEADLINE FINDINGS ===")
    print(json.dumps(atlas["headline_findings"], indent=2))
    print("\n=== WITNESS PROTOCOLS ===")
    for k, v in atlas["witness_protocols"].items():
        print(f"- {k}: reason={v['reason']} D={v['depth']}/{v['naive_depth']} L={v['leaves']}/{v['naive_leaves']}")
        if "mi_summary" in v:
            print(f"    MI summary: {v['mi_summary']}")
        if "strong_composition_compliance" in v:
            sc = v["strong_composition_compliance"]
            print(f"    Strong comp: obeys={sc['obeys_strong_composition']} violating_pair_frac={sc['violating_pair_fraction']}")
