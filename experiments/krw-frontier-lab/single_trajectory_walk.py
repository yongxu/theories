#!/usr/bin/env python3
"""Phase-3 Executable Single-Trajectory Adversarial Walk vs. Obstacle 1.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).

Implements top-down single-trajectory adversarial walks (Dinur-Meir / Meir FOCS 2023)
tracking per-block min-entropy deficiency D_inf, outer-bit unpredictability, cross-block
total correlation TC, shallow-leaf dodging (Theorem O5(1)), and false-block leaf detection
(g(X^(i*)) == g(Y^(i*))) on five concrete verified protocols:
  1. XOR_2 ⋄ MAJ_3 (optimal depth-5 outer-first protocol)
  2. XOR_2 ⋄ MAJ_3 with embedded O5(1) 4-bit shallow leaf R_sh (exposes rho_mono(MAJ_3)=3/4!)
  3. XOR_2 ⋄ MAJ_3 rooted at @dv-theory P3's cross-block equitable split M_eq(X) = u_0 ^ 1[X_0 == ~X_1]
  4. XOR_2 ⋄ NAE_3 with embedded O5(1) 4-bit shallow leaf R_sh (rho_mono(NAE_3)=1/2 => walk dodges R_sh!)
  5. Parity_3 ⋄ Parity_3 (88-leaf cross-block rebalanced protocol Parity_5 ⊕ Parity_4)
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from deficit_atlas import (
    block_correlation_metrics,
    build_optimal_parity_formula,
    verify_formula_on_function,
)
from kw_solver import (
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    make_kw_function_game,
    require,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    standard_functions,
)


# ---------------------------------------------------------------------------
# Per-node telemetry: per-block D_inf, outer unpredictability, TC, false-block check
# ---------------------------------------------------------------------------

def node_trajectory_metrics(
    game: KWGame,
    a_mask: int,
    b_mask: int,
    f: BooleanFunction,
    g: BooleanFunction,
) -> Dict[str, Any]:
    """Exact per-block min-entropy deficiency D_inf, outer bias, and cross-block TC at (a_mask, b_mask)."""
    m, k = f.n, g.n
    bmask = (1 << k) - 1
    g_tt = g.tt
    g_sizes = (len(g.zeros), len(g.ones))
    require(game.alice_words is not None and game.bob_words is not None, "Game missing words")
    aw = game.alice_words
    bw = game.bob_words

    a_words: List[int] = []
    mm = a_mask
    while mm:
        lsb = mm & -mm
        a_words.append(aw[lsb.bit_length() - 1])
        mm ^= lsb

    b_words: List[int] = []
    mm = b_mask
    while mm:
        lsb = mm & -mm
        b_words.append(bw[lsb.bit_length() - 1])
        mm ^= lsb

    nA, nB = len(a_words), len(b_words)
    root_a, root_b = game.num_a, game.num_b
    global_def_a = math.log2(root_a / max(1, nA)) if nA > 0 else 0.0
    global_def_b = math.log2(root_b / max(1, nB)) if nB > 0 else 0.0

    # Per-block fiber-conditioned min-entropy deficiency D_inf(X_i | A', g(X_i)=c)
    # and outer-bit min-entropy H_inf(g(X_i) | A')
    blk_def_a: List[float] = []
    blk_def_b: List[float] = []
    outer_hinf_a: List[float] = []
    outer_hinf_b: List[float] = []
    locked_blocks: List[int] = []

    for i in range(m):
        a_blks = [(x >> (i * k)) & bmask for x in a_words]
        b_blks = [(y >> (i * k)) & bmask for y in b_words]
        a_g = [g_tt[b] for b in a_blks]
        b_g = [g_tt[b] for b in b_blks]

        # Outer H_inf
        if nA > 0:
            c1 = sum(a_g)
            pmax = max(c1, nA - c1) / nA
            outer_hinf_a.append(round(-math.log2(pmax), 6))
        else:
            outer_hinf_a.append(0.0)
        if nB > 0:
            c1 = sum(b_g)
            pmax = max(c1, nB - c1) / nB
            outer_hinf_b.append(round(-math.log2(pmax), 6))
        else:
            outer_hinf_b.append(0.0)

        if nA > 0 and nB > 0 and len(set(a_g)) == 1 and len(set(b_g)) == 1 and a_g[0] != b_g[0]:
            locked_blocks.append(i)

        # Max over c in {0,1} of D_inf(X_i | A', g(X_i)=c)
        da = 0.0
        for c in (0, 1):
            sub = [b for b, gv in zip(a_blks, a_g) if gv == c]
            if sub:
                cnt: Dict[int, int] = {}
                for b in sub:
                    cnt[b] = cnt.get(b, 0) + 1
                pmax = max(cnt.values()) / len(sub)
                d = math.log2(g_sizes[c]) + math.log2(pmax)
                if d > da:
                    da = d
        db = 0.0
        for c in (0, 1):
            sub = [b for b, gv in zip(b_blks, b_g) if gv == c]
            if sub:
                cnt = {}
                for b in sub:
                    cnt[b] = cnt.get(b, 0) + 1
                pmax = max(cnt.values()) / len(sub)
                d = math.log2(g_sizes[c]) + math.log2(pmax)
                if d > db:
                    db = d
        blk_def_a.append(round(da, 6))
        blk_def_b.append(round(db, 6))

    blk_def_max_per_block = [max(a, b) for a, b in zip(blk_def_a, blk_def_b)]
    sorted_defs = sorted(blk_def_max_per_block, reverse=True)
    max_blk_def = sorted_defs[0] if sorted_defs else 0.0
    second_max_blk_def = sorted_defs[1] if len(sorted_defs) >= 2 else 0.0

    # Cross-block total correlation
    ma = block_correlation_metrics(aw, a_mask, m, k)
    mb = block_correlation_metrics(bw, b_mask, m, k)

    return {
        "a_size": nA,
        "b_size": nB,
        "global_def_inf_a": round(global_def_a, 6),
        "global_def_inf_b": round(global_def_b, 6),
        "per_block_def_inf_a": blk_def_a,
        "per_block_def_inf_b": blk_def_b,
        "per_block_def_inf_max": blk_def_max_per_block,
        "max_block_def_inf": round(max_blk_def, 6),
        "second_max_block_def_inf": round(second_max_blk_def, 6),
        "sum_block_def_inf": round(sum(blk_def_max_per_block), 6),
        "outer_hinf_a": outer_hinf_a,
        "outer_hinf_b": outer_hinf_b,
        "locked_blocks": locked_blocks,
        "alice_tc_bits": ma["total_correlation_bits"],
        "bob_tc_bits": mb["total_correlation_bits"],
    }


def leaf_false_block_check(
    game: KWGame,
    a_mask: int,
    b_mask: int,
    coord: int,
    f: BooleanFunction,
    g: BooleanFunction,
) -> Dict[str, Any]:
    """Check whether a leaf rectangle outputting `coord = (i*, j*)` violates Strong Composition."""
    m, k = f.n, g.n
    block_i = coord // k
    bit_j = coord % k
    bmask = (1 << k) - 1
    g_tt = g.tt
    require(game.alice_words is not None and game.bob_words is not None, "Game missing words")
    aw, bw = game.alice_words, game.bob_words

    a_g = [0, 0]
    mm = a_mask
    while mm:
        lsb = mm & -mm
        gv = g_tt[(aw[lsb.bit_length() - 1] >> (block_i * k)) & bmask]
        a_g[gv] += 1
        mm ^= lsb

    b_g = [0, 0]
    mm = b_mask
    while mm:
        lsb = mm & -mm
        gv = g_tt[(bw[lsb.bit_length() - 1] >> (block_i * k)) & bmask]
        b_g[gv] += 1
        mm ^= lsb

    bad_pairs = a_g[0] * b_g[0] + a_g[1] * b_g[1]
    total_pairs = (a_g[0] + a_g[1]) * (b_g[0] + b_g[1])
    return {
        "output_coord": coord,
        "output_block": block_i,
        "output_bit": bit_j,
        "is_false_block_leaf": (bad_pairs > 0),
        "false_block_pairs": bad_pairs,
        "total_leaf_pairs": total_pairs,
        "false_block_pair_frac": round(bad_pairs / max(1, total_pairs), 6),
    }


# ---------------------------------------------------------------------------
# Executable Single-Trajectory Adversarial Walk Engine
# ---------------------------------------------------------------------------

def walk_protocol_trajectory(
    game: KWGame,
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    policy: str = "heavy_branch",
    shallow_depth_cutoff: int = 4,
) -> Dict[str, Any]:
    """Execute a single-trajectory adversarial walk down `proto` on `game`.

    Policies:
      - `heavy_branch`: always step into branch with speaker mass p_b >= 1/2
        (tie-break: non-leaf first -> lower max_block_def_inf -> lower sum_block_def_inf).
        Guarantees global D_inf increases by <= 1 bit per step!
      - `min_deficiency`: always step into branch with strictly lower `max_block_def_inf`
        (tie-break: non-leaf first -> heavier mass p_b -> lower sum_block_def_inf).
      - `dodge_shallow`: explicitly avoids stepping into any immediate leaf at depth <= shallow_depth_cutoff
        whenever the sibling is an internal node; otherwise follows `heavy_branch`.
    """
    require(policy in ("heavy_branch", "min_deficiency", "dodge_shallow"), f"Unknown policy {policy}")
    cur_node = proto
    cur_a = game.full_a_mask
    cur_b = game.full_b_mask
    steps: List[Dict[str, Any]] = []
    path = ""

    root_metrics = node_trajectory_metrics(game, cur_a, cur_b, f, g)
    prev_metrics = root_metrics
    first_simultaneous_def_step: Optional[int] = None
    first_tc_jump_step: Optional[int] = None
    dodged_shallow_leaves: List[Dict[str, Any]] = []

    depth = 0
    while cur_node.kind != "leaf":
        require(cur_node.left is not None and cur_node.right is not None, "Malformed protocol node")
        speaker = cur_node.kind
        if speaker == "alice":
            la, lb = cur_a & cur_node.zero_mask, cur_b
            ra, rb = cur_a & cur_node.one_mask, cur_b
            tot = max(1, cur_a.bit_count())
            p0 = la.bit_count() / tot
            p1 = ra.bit_count() / tot
        else:
            la, lb = cur_a, cur_b & cur_node.zero_mask
            ra, rb = cur_a, cur_b & cur_node.one_mask
            tot = max(1, cur_b.bit_count())
            p0 = lb.bit_count() / tot
            p1 = rb.bit_count() / tot

        m0 = node_trajectory_metrics(game, la, lb, f, g)
        m1 = node_trajectory_metrics(game, ra, rb, f, g)
        leaf0 = cur_node.left.kind == "leaf"
        leaf1 = cur_node.right.kind == "leaf"

        # Choose branch 0 or 1 according to policy
        if la == 0 or lb == 0:
            chosen = 1
        elif ra == 0 or rb == 0:
            chosen = 0
        elif policy == "heavy_branch":
            # Higher p_b wins; on exact tie (within 1e-12), prefer non-leaf, then lower max_block_def_inf
            if abs(p0 - p1) > 1e-12:
                chosen = 0 if p0 > p1 else 1
            else:
                k0 = (1 if leaf0 else 0, m0["max_block_def_inf"], m0["sum_block_def_inf"])
                k1 = (1 if leaf1 else 0, m1["max_block_def_inf"], m1["sum_block_def_inf"])
                chosen = 0 if k0 <= k1 else 1
        elif policy == "min_deficiency":
            # Lower max_block_def_inf wins; tie-break non-leaf -> heavier p_b -> lower sum_block_def_inf
            if abs(m0["max_block_def_inf"] - m1["max_block_def_inf"]) > 1e-9:
                chosen = 0 if m0["max_block_def_inf"] < m1["max_block_def_inf"] else 1
            else:
                k0 = (1 if leaf0 else 0, -p0, m0["sum_block_def_inf"])
                k1 = (1 if leaf1 else 0, -p1, m1["sum_block_def_inf"])
                chosen = 0 if k0 <= k1 else 1
        else:  # dodge_shallow
            next_depth = depth + 1
            shallow0 = leaf0 and (next_depth <= shallow_depth_cutoff)
            shallow1 = leaf1 and (next_depth <= shallow_depth_cutoff)
            if shallow0 != shallow1:
                chosen = 1 if shallow0 else 0
            elif abs(p0 - p1) > 1e-12:
                chosen = 0 if p0 > p1 else 1
            else:
                k0 = (m0["max_block_def_inf"], m0["sum_block_def_inf"])
                k1 = (m1["max_block_def_inf"], m1["sum_block_def_inf"])
                chosen = 0 if k0 <= k1 else 1

        # Record if we dodged a shallow leaf!
        if chosen == 1 and leaf0 and (depth + 1) <= shallow_depth_cutoff:
            dodged_shallow_leaves.append({
                "step": depth,
                "dodged_leaf_depth": depth + 1,
                "dodged_branch_mass": round(p0, 4),
                "chosen_branch_mass": round(p1, 4),
                "dodged_output": cur_node.left.output_label,
            })
        elif chosen == 0 and leaf1 and (depth + 1) <= shallow_depth_cutoff:
            dodged_shallow_leaves.append({
                "step": depth,
                "dodged_leaf_depth": depth + 1,
                "dodged_branch_mass": round(p1, 4),
                "chosen_branch_mass": round(p0, 4),
                "dodged_output": cur_node.right.output_label,
            })

        nxt_m = m0 if chosen == 0 else m1
        nxt_p = p0 if chosen == 0 else p1
        nxt_node = cur_node.left if chosen == 0 else cur_node.right
        nxt_a, nxt_b = (la, lb) if chosen == 0 else (ra, rb)

        delta_max_def = round(nxt_m["max_block_def_inf"] - prev_metrics["max_block_def_inf"], 6)
        delta_tc_speaker = round(
            (nxt_m["alice_tc_bits"] - prev_metrics["alice_tc_bits"])
            if speaker == "alice"
            else (nxt_m["bob_tc_bits"] - prev_metrics["bob_tc_bits"]),
            6,
        )
        # Count how many blocks increased D_inf at this step
        blocks_spiked = [
            i
            for i in range(f.n)
            if nxt_m["per_block_def_inf_max"][i] > prev_metrics["per_block_def_inf_max"][i] + 1e-6
        ]
        if first_simultaneous_def_step is None and len(blocks_spiked) >= 2:
            first_simultaneous_def_step = depth
        if first_tc_jump_step is None and delta_tc_speaker > 1e-6:
            first_tc_jump_step = depth

        steps.append({
            "step": depth,
            "path_before": path or "root",
            "speaker": speaker,
            "chosen_branch": chosen,
            "branch_masses": [round(p0, 4), round(p1, 4)],
            "branch_max_block_def_inf": [m0["max_block_def_inf"], m1["max_block_def_inf"]],
            "branch_is_leaf": [leaf0, leaf1],
            "chosen_mass": round(nxt_p, 4),
            "chosen_global_def_inf_cost": round(-math.log2(max(1e-15, nxt_p)), 6),
            "delta_max_block_def_inf": delta_max_def,
            "blocks_spiked_this_step": blocks_spiked,
            "delta_tc_speaker_bits": delta_tc_speaker,
            "after": nxt_m,
        })

        path += str(chosen)
        cur_node = nxt_node
        cur_a, cur_b = nxt_a, nxt_b
        prev_metrics = nxt_m
        depth += 1

    require(cur_node.output_idx is not None, "Leaf missing output_idx")
    fb_check = leaf_false_block_check(game, cur_a, cur_b, cur_node.output_idx, f, g)

    return {
        "game": game.name,
        "policy": policy,
        "protocol_total_depth": proto.depth(),
        "protocol_total_leaves": proto.leaves(),
        "walk_leaf_depth": depth,
        "walk_path": path,
        "root_metrics": root_metrics,
        "leaf_metrics": prev_metrics,
        "leaf_false_block_check": fb_check,
        "first_simultaneous_multi_block_def_step": first_simultaneous_def_step,
        "first_tc_jump_step": first_tc_jump_step,
        "dodged_shallow_leaves": dodged_shallow_leaves,
        "max_single_step_def_jump": round(
            max((s["delta_max_block_def_inf"] for s in steps), default=0.0), 6
        ),
        "steps": steps,
    }


# ---------------------------------------------------------------------------
# Concrete Adversarial Protocol Constructors (O5(1) R_sh & P3 M_eq)
# ---------------------------------------------------------------------------

def build_o5_shallow_leaf_protocol(f: BooleanFunction, g: BooleanFunction) -> Tuple[KWGame, KWProtocolNode]:
    """Build a verified Strong-Composition protocol for XOR_2 ⋄ g embedding O5(1)'s 4-bit shallow leaf R_sh!

    Protocol structure on XOR_2(g(X_0), g(X_1)):
      Step 0 (Alice): sends u_0 = g(X_0) in {0, 1}
      Step 1 (Bob):   sends v_0 = g(Y_0) in {0, 1}
      - On branch (u_0 = 1, v_0 = 0): block 0 differs!
        Step 2 (Alice): sends bit X_{0,0} in {0, 1}
        Step 3 (Bob):   sends bit Y_{0,0} in {0, 1}
        - On sub-branch (X_{0,0} = 1, Y_{0,0} = 0): **EXACT O5(1) 4-BIT SHALLOW LEAF R_sh** (outputs (0, 0) at depth 4!)
        - On remaining sub-branches: solve residual KW_g on block 0 cleanly!
      - On other outer branches: solve exact optimal KW_g on the differing block.
    """
    require(f.name == "XOR_2", "build_o5_shallow_leaf_protocol expects f = XOR_2")
    comp = compose_functions(f, g)
    kw = make_kw_function_game(comp)
    k = g.n
    bmask = (1 << k) - 1
    g_tt = g.tt
    g_form = solve_exact_demorgan_leaves(g, max_leaves=12)["formula"]
    g_neg_form = g_form.negate()
    require(kw.alice_words is not None and kw.bob_words is not None, "Missing words")
    aw, bw = kw.alice_words, kw.bob_words

    def shift_form(form: DeMorganFormula, offset: int) -> DeMorganFormula:
        if form.kind == "lit":
            return DeMorganFormula("lit", var=form.var + offset, neg=form.neg)
        return DeMorganFormula(form.kind, left=shift_form(form.left, offset), right=shift_form(form.right, offset))

    def split_a(mask: int, pred) -> Tuple[int, int]:
        z = o = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            if pred(aw[lsb.bit_length() - 1]):
                o |= lsb
            else:
                z |= lsb
            mm ^= lsb
        return z, o

    def split_b(mask: int, pred) -> Tuple[int, int]:
        z = o = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            if pred(bw[lsb.bit_length() - 1]):
                o |= lsb
            else:
                z |= lsb
            mm ^= lsb
        return z, o

    # Step 0: Alice splits u_0 = g(X_0)
    a_u0, a_u1 = split_a(kw.full_a_mask, lambda x: g_tt[x & bmask] == 1)
    # Step 1: Bob splits v_0 = g(Y_0)
    b_v0, b_v1 = split_b(kw.full_b_mask, lambda y: g_tt[y & bmask] == 1)

    # Embed O5(1) 4-bit shallow leaf R_sh symmetrically on ALL 4 outer branches so EVERY walk
    # policy confronts R_sh head-on regardless of 50/50 outer tie-breaking!
    def make_shallow_inner(sub_a: int, sub_b: int, blk_i: int, a_has_g1: bool) -> KWProtocolNode:
        bit_pos = blk_i * k
        az, ao = split_a(sub_a, lambda x: ((x >> bit_pos) & 1) == 1)
        bz, bo = split_b(sub_b, lambda y: ((y >> bit_pos) & 1) == 1)
        r_leaf = KWProtocolNode(kind="leaf", output_idx=bit_pos, output_label=kw.outputs[bit_pos])
        inner_f = shift_form(g_form if a_has_g1 else g_neg_form, bit_pos)
        # On bit_pos: (x_bit=1, y_bit=0) -> r_leaf; (x_bit=0, y_bit=1) -> r_leaf!
        # Same-bit sub-branches solve residual KW_g!
        sub_11 = formula_to_kw_protocol(inner_f, kw, ao, bo) if (ao and bo) else r_leaf
        sub_00 = formula_to_kw_protocol(inner_f, kw, az, bz) if (az and bz) else r_leaf
        node_x1 = KWProtocolNode(kind="bob", zero_mask=bz, one_mask=bo, left=r_leaf, right=sub_11)
        node_x0 = KWProtocolNode(kind="bob", zero_mask=bz, one_mask=bo, left=sub_00, right=r_leaf)
        return KWProtocolNode(kind="alice", zero_mask=az, one_mask=ao, left=node_x0, right=node_x1)

    branch_u1_v0 = make_shallow_inner(a_u1, b_v0, blk_i=0, a_has_g1=True)
    branch_u0_v1 = make_shallow_inner(a_u0, b_v1, blk_i=0, a_has_g1=False)
    branch_u0_v0 = make_shallow_inner(a_u0, b_v0, blk_i=1, a_has_g1=True)
    branch_u1_v1 = make_shallow_inner(a_u1, b_v1, blk_i=1, a_has_g1=False)

    right_u1 = KWProtocolNode(kind="bob", zero_mask=b_v0, one_mask=b_v1, left=branch_u1_v0, right=branch_u1_v1)
    left_u0 = KWProtocolNode(kind="bob", zero_mask=b_v0, one_mask=b_v1, left=branch_u0_v0, right=branch_u0_v1)
    proto = KWProtocolNode(kind="alice", zero_mask=a_u0, one_mask=a_u1, left=left_u0, right=right_u1)

    ver = kw.verify_protocol(proto)
    require(ver["valid"], "O5 shallow-leaf protocol failed verification")
    return kw, proto


def build_p3_meq_root_protocol() -> Tuple[KWGame, KWProtocolNode]:
    """Build a verified KW(XOR_2 ⋄ MAJ_3) protocol whose root Alice split is @dv-theory P3's M_eq!

    M_eq(X) = u_0 ^ 1[X_0 == (~X_1 & 7)] splits A (32 words) into |A_0| = 16 and |A_1| = 16
    with ZERO spectral slack (C4(A_0, B) = 8.0, C4(A_1, B) = 8.0)!
    Inside each branch, Alice resolves u_0 (step 1) and Bob resolves v_0 (step 2), then runs exact MAJ_3.
    """
    fns = standard_functions()
    f, g = fns["XOR_2"], fns["MAJ_3"]
    comp = compose_functions(f, g)
    kw = make_kw_function_game(comp)
    g_tt = g.tt
    g_form = solve_exact_demorgan_leaves(g, max_leaves=12)["formula"]
    f_form = solve_exact_demorgan_leaves(f, max_leaves=8)["formula"]
    comp_form = compose_formulas(f_form, g_form, 3)
    require(kw.alice_words is not None, "Missing alice_words")
    aw = kw.alice_words

    a0_mask = 0
    a1_mask = 0
    for ai, x in enumerate(aw):
        x0 = x & 7
        x1 = (x >> 3) & 7
        u0 = g_tt[x0]
        m_eq = u0 ^ (1 if x0 == (x1 ^ 7) else 0)
        if m_eq == 0:
            a0_mask |= 1 << ai
        else:
            a1_mask |= 1 << ai
    require(a0_mask.bit_count() == 16 and a1_mask.bit_count() == 16, "M_eq must split 32 -> (16, 16)")

    # Solve each half using the compiled optimal formula (which splits u_0, v_0, then MAJ_3 — pruning empty leaves)
    left_sub = formula_to_kw_protocol(comp_form, kw, a0_mask, kw.full_b_mask)
    right_sub = formula_to_kw_protocol(comp_form, kw, a1_mask, kw.full_b_mask)
    proto = KWProtocolNode(kind="alice", zero_mask=a0_mask, one_mask=a1_mask, left=left_sub, right=right_sub)
    ver = kw.verify_protocol(proto)
    require(ver["valid"], "P3 M_eq protocol failed verification")
    return kw, proto


# ---------------------------------------------------------------------------
# Master Phase-3 Experiment Suite
# ---------------------------------------------------------------------------

def run_phase3_walk_suite(verbose: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    fns = standard_functions()
    policies = ("heavy_branch", "min_deficiency", "dodge_shallow")

    experiments: Dict[str, Dict[str, Any]] = {}

    # 1. XOR_2 ⋄ MAJ_3 optimal depth-5 outer-first protocol
    f_x2, g_m3 = fns["XOR_2"], fns["MAJ_3"]
    comp_xm = compose_functions(f_x2, g_m3)
    kw_xm = make_kw_function_game(comp_xm)
    f_x2_form = solve_exact_demorgan_leaves(f_x2, max_leaves=8)["formula"]
    g_m3_form = solve_exact_demorgan_leaves(g_m3, max_leaves=8)["formula"]
    proto_xm_opt = formula_to_kw_protocol(compose_formulas(f_x2_form, g_m3_form, 3), kw_xm)
    kw_xm.verify_protocol(proto_xm_opt)
    experiments["1_XOR2_MAJ3_optimal_outer_first"] = {
        pol: walk_protocol_trajectory(kw_xm, proto_xm_opt, f_x2, g_m3, policy=pol, shallow_depth_cutoff=4)
        for pol in policies
    }

    # 2. XOR_2 ⋄ MAJ_3 with embedded O5(1) 4-bit shallow leaf R_sh
    kw_xm_sh, proto_xm_sh = build_o5_shallow_leaf_protocol(f_x2, g_m3)
    experiments["2_XOR2_MAJ3_O5_shallow_Rsh"] = {
        pol: walk_protocol_trajectory(kw_xm_sh, proto_xm_sh, f_x2, g_m3, policy=pol, shallow_depth_cutoff=4)
        for pol in policies
    }

    # 3. XOR_2 ⋄ MAJ_3 rooted at @dv-theory P3's cross-block equitable split M_eq
    kw_meq, proto_meq = build_p3_meq_root_protocol()
    experiments["3_XOR2_MAJ3_P3_Meq_root"] = {
        pol: walk_protocol_trajectory(kw_meq, proto_meq, f_x2, g_m3, policy=pol, shallow_depth_cutoff=4)
        for pol in policies
    }

    # 4. XOR_2 ⋄ NAE_3 with embedded O5(1) 4-bit shallow leaf R_sh (rho_mono = 1/2!)
    g_nae = fns["NAE_3"]
    kw_xn_sh, proto_xn_sh = build_o5_shallow_leaf_protocol(f_x2, g_nae)
    experiments["4_XOR2_NAE3_O5_shallow_Rsh"] = {
        pol: walk_protocol_trajectory(kw_xn_sh, proto_xn_sh, f_x2, g_nae, policy=pol, shallow_depth_cutoff=4)
        for pol in policies
    }

    # 5. Parity_3 ⋄ Parity_3 (88-leaf cross-block protocol Parity_5 ⊕ Parity_4)
    p3 = fns["Parity_3"]
    comp_p9 = compose_functions(p3, p3)
    kw_p9 = make_kw_function_game(comp_p9)
    p9_form = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9_form, comp_p9)
    proto_p9_88 = formula_to_kw_protocol(p9_form, kw_p9)
    kw_p9.verify_protocol(proto_p9_88)
    experiments["5_Parity3_Parity3_88leaf_cross_block"] = {
        pol: walk_protocol_trajectory(kw_p9, proto_p9_88, p3, p3, policy=pol, shallow_depth_cutoff=6)
        for pol in policies
    }
    # Also trace an explicit 50/50-tie trajectory on Parity_5 ⊕ Parity_4 that steps into the
    # Parity_4 right-branch at Bob's step-1 50/50 split (hits a false-block leaf at depth 6/8!)
    # We construct the mirror-ordered Parity_4 ⊕ Parity_5 protocol (identical 88 leaves!) so heavy_branch
    # walks straight into the 50/50-tied false-block trajectory cleanly.
    p9_flip_form = DeMorganFormula("or", left=p9_form.right, right=p9_form.left)
    verify_formula_on_function(p9_flip_form, comp_p9)
    # Swap Bob's step-1 children so Parity_4 sits on branch 0 (50/50 tie with Parity_5!)
    t1_flip = DeMorganFormula("and", left=p9_form.left.right, right=p9_form.left.left)
    t2_flip = DeMorganFormula("and", left=p9_form.right.right, right=p9_form.right.left)
    p9_p4first = DeMorganFormula("or", left=t1_flip, right=t2_flip)
    verify_formula_on_function(p9_p4first, comp_p9)
    proto_p9_p4first = formula_to_kw_protocol(p9_p4first, kw_p9)
    kw_p9.verify_protocol(proto_p9_p4first)
    experiments["6_Parity3_Parity3_88leaf_P4_branch"] = {
        pol: walk_protocol_trajectory(kw_p9, proto_p9_p4first, p3, p3, policy=pol, shallow_depth_cutoff=6)
        for pol in policies
    }

    # Build compact executive summary table
    summary_rows: List[Dict[str, Any]] = []
    for exp_name, pol_map in experiments.items():
        for pol, rec in pol_map.items():
            row = {
                "experiment": exp_name,
                "policy": pol,
                "proto_depth": rec["protocol_total_depth"],
                "walk_leaf_depth": rec["walk_leaf_depth"],
                "dodged_shallow_count": len(rec["dodged_shallow_leaves"]),
                "is_false_block_leaf": rec["leaf_false_block_check"]["is_false_block_leaf"],
                "false_block_pair_frac": rec["leaf_false_block_check"]["false_block_pair_frac"],
                "first_multi_block_def_step": rec["first_simultaneous_multi_block_def_step"],
                "first_tc_jump_step": rec["first_tc_jump_step"],
                "max_single_step_def_jump": rec["max_single_step_def_jump"],
                "final_max_block_def_inf": rec["leaf_metrics"]["max_block_def_inf"],
            }
            summary_rows.append(row)
            if verbose:
                print(
                    f"{exp_name:38s} [{pol:14s}] depth={row['walk_leaf_depth']}/{row['proto_depth']} "
                    f"dodged={row['dodged_shallow_count']} false_blk={str(row['is_false_block_leaf']):5s} "
                    f"1st_2blk_def={str(row['first_multi_block_def_step']):4s} "
                    f"1st_tc_jmp={str(row['first_tc_jump_step']):4s} max_dstep={row['max_single_step_def_jump']:.4f}"
                )

    return {
        "schema_version": "krw_phase3_single_trajectory_v1",
        "elapsed_sec": round(time.time() - t0, 3),
        "summary_table": summary_rows,
        "experiments": experiments,
    }


def main() -> None:
    report = run_phase3_walk_suite(verbose=True)
    out_p = Path(__file__).resolve().parent / "results" / "phase3_single_trajectory.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("\n=== Detailed Step Highlight: P3 M_eq Root Split on XOR_2 ⋄ MAJ_3 (heavy_branch) ===")
    for s in report["experiments"]["3_XOR2_MAJ3_P3_Meq_root"]["heavy_branch"]["steps"]:
        print(
            f"  step={s['step']} speaker={s['speaker']:5s} masses={s['branch_masses']} "
            f"blk_def_after={s['after']['per_block_def_inf_max']} "
            f"outer_hinf_a={s['after']['outer_hinf_a']} tc_a={s['after']['alice_tc_bits']} "
            f"spiked={s['blocks_spiked_this_step']}"
        )
    print("\n=== Detailed Step Highlight: Parity_3 ⋄ Parity_3 88-leaf Cross-Block (heavy_branch) ===")
    p9_hb = report["experiments"]["5_Parity3_Parity3_88leaf_cross_block"]["heavy_branch"]
    for s in p9_hb["steps"]:
        print(
            f"  step={s['step']} speaker={s['speaker']:5s} masses={s['branch_masses']} "
            f"blk_def_after={s['after']['per_block_def_inf_max']} "
            f"tc_a={s['after']['alice_tc_bits']} tc_b={s['after']['bob_tc_bits']} "
            f"spiked={s['blocks_spiked_this_step']}"
        )
    print("  leaf false-block check:", p9_hb["leaf_false_block_check"])


if __name__ == "__main__":
    main()
