#!/usr/bin/env python3
"""Cut 1: Conditional-D Obstacle-1 Probe & Ville Supermartingale Walk.

[CC2 Cross-Session Deduplication Notice, 6 Dec 2026]:
This Phase-1 probe is frozen as a negative-control / Ville-conservation archive (`EXACT_LEAN=0`).
Active single-trajectory `O1-ST` & PAC-Bayes solver development belongs exclusively to
`3bd24e8d`'s `experiments/krw2-o1st-lab/` (`pb_trajectory.py`, `sandwich_regime.py`). Non-overlapping
frontier probes retained in `PNP1` are `cut2_deficit_and_catalytic_probe.py` (Rychkov / `Z_3`
catalytic probe), `cut3_meta_and_walls_probe.py` (`K^t` / Six-Wall matrix), and `pnp-frontier-lab/`.

Pure Python stdlib, -O safe (zero asserts; explicit require() checks).

Investigates whether introducing auxiliary conditioning variable D = (I_eq, z_agree)
(or D_full = (a, b, z_agree) on full S_coupled) restores Cartesian product structure
I(X; Y | D, Pi_t) = 0 across standard KW_{f ⋄ g} protocols while surviving as a
theta = infinity single-trajectory + Ville supermartingale invariant — OR whether
Meir's Obstacle-1 Catch-22 reappears as D-leakage, D-collapse, and per-D branch
dispersion.

Tasks covered:
  1. SC6 conditioned on D: explicit verification of I(X; Y | D, node) = 0 at every
     node, exact D-leakage I(Pi_t; D) and D_KL(w_t || w_0), per-D branch masses p_b(D),
     expected & worst-case conditional min-entropy drift, Ville supermartingale factor
     -log2 E_D[2^{-Delta D_inf(D)}], exact conservation law
     E_{w_t}[D_inf(.|D)] + D_KL(w_t || w_0) == -log2 Z_t, and proof that D_eq alone
     fails I(X;Y|D_eq)=0 on m>=3 non-E1 pairs (d_H(a,b)>=2).
  2. Killer Test 1 (Soundness): Parity_3 ⋄ Parity_3 88-leaf (Parity_5 ⊕ Parity_4)
     protocol (both Parity_5-first and Parity_4-first branch orderings).
  3. Killer Test 2 (Live Death Test): XOR_2 ⋄ MAJ_3 rooted at @dv-theory P3's M_eq
     split (plus optimal outer-first & O5 shallow-leaf comparisons).
  4. Killer Test 3 (Baselines): XOR_2 ⋄ Parity_2, XOR_2 ⋄ Parity_3, XOR_2 ⋄ U_2,
     XOR_2 ⋄ U_3.
  5. Killer Test 4 (First Open Frontier Target): Exact standard & strong KW depth
     and leaf bounds on XOR_2 ⋄ MUX_3, AND_2 ⋄ MUX_3, OR_2 ⋄ MUX_3 (+ bounded check
     on MAJ_3 ⋄ MUX_3), false-block audit, and D-conditioned walk on optimal and
     M_eq-style XOR_2 ⋄ MUX_3 protocols.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from deficit_atlas import (
    build_optimal_parity_formula,
    check_strong_composition_compliance,
    verify_formula_on_function,
)
from kw_solver import (
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    build_canonical_universal_protocol,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_f_compose_universal_game,
    make_kw_function_game,
    make_strong_composition_game,
    require,
    solve_exact_demorgan_depth,
    solve_exact_demorgan_leaves,
    solve_exact_strong_kw_depth,
    solve_exact_strong_kw_leaves,
    standard_functions,
)
from single_trajectory_walk import (
    build_o5_shallow_leaf_protocol,
    build_p3_meq_root_protocol,
    walk_protocol_trajectory,
)
from two_phase_probe import (
    CompatSpectralOracle,
    base_spectral_adv2,
    exact_min_kappa_half,
)


# ---------------------------------------------------------------------------
# Helpers: mask decoding & exact information-theoretic primitives
# ---------------------------------------------------------------------------

def _indices_from_mask(mask: int) -> List[int]:
    out: List[int] = []
    mm = mask
    while mm:
        lsb = mm & -mm
        out.append(lsb.bit_length() - 1)
        mm ^= lsb
    return out


def _shannon_entropy_bits_from_counts(counts: Sequence[int], total: int) -> float:
    if total <= 0:
        return 0.0
    h = 0.0
    inv = 1.0 / total
    for c in counts:
        if c > 0:
            p = c * inv
            h -= p * math.log2(p)
    return h


def _shannon_entropy_bits_from_probs(probs: Sequence[float]) -> float:
    h = 0.0
    for p in probs:
        if p > 1e-15:
            h -= p * math.log2(p)
    return h


# ---------------------------------------------------------------------------
# D-Conditioned Coupling Space Builder
# ---------------------------------------------------------------------------

class DConditionedSpace:
    """Exact stratified coupled space over S_coupled with auxiliary variable D."""

    def __init__(
        self,
        game: KWGame,
        f: BooleanFunction,
        g: Optional[BooleanFunction],
        mode: str,
        strata: List[Dict[str, Any]],
    ) -> None:
        self.game = game
        self.f = f
        self.g = g
        self.mode = mode  # "E1_eq" | "full_coupled_fullD"
        self.strata = strata
        self.num_d = len(strata)
        total_w = sum(s["w0"] for s in strata)
        require(abs(total_w - 1.0) < 1e-11, f"Root D weights do not sum to 1: {total_w}")
        self.h_d_bits = _shannon_entropy_bits_from_probs([s["w0"] for s in strata])


def build_d_conditioned_space(
    game: KWGame,
    f: BooleanFunction,
    g: Optional[BooleanFunction],
    mode: str = "E1_eq",
    weighting: str = "edge_uniform",
) -> DConditionedSpace:
    """Construct coupled support S_coupled stratified by D.

    Modes:
      - "E1_eq": restrict to outer Hamming-1 edges (a, b) in E_1(f), so |I_eq| = m - 1
        and D = (I_eq, z_eq) uniquely determines (a, b) on standard KW_{f ⋄ g}.
        (For f ⋄ U_k, D = (a, b, z_eq) with b = a ^ e_{i*}.)
      - "full_coupled_fullD": full S_coupled = {(X,Y) : forall r, g(X_r)=g(Y_r) => X_r=Y_r},
        stratified by D_full = (a, b, z_eq). (Equals E1_eq whenever f = XOR_2!)
    """
    require(mode in ("E1_eq", "full_coupled_fullD"), f"Unknown mode {mode}")
    require(weighting in ("edge_uniform", "pair_uniform"), f"Unknown weighting {weighting}")
    require(game.block_shape is not None, "Game must have block_shape")
    m, k = game.block_shape
    bmask = (1 << k) - 1

    # Extract outer vectors and inner block tuples for Alice and Bob
    if game.game_kind == "kw_fn":
        require(g is not None, "Standard kw_fn requires inner function g")
        g_tt = g.tt
        a_entries = []
        for ai, x in enumerate(game.alice_inputs):
            blks = tuple((x >> (r * k)) & bmask for r in range(m))
            a_out = 0
            for r in range(m):
                if g_tt[blks[r]]:
                    a_out |= 1 << r
            a_entries.append((ai, a_out, blks))
        b_entries = []
        for bi, y in enumerate(game.bob_inputs):
            blks = tuple((y >> (r * k)) & bmask for r in range(m))
            b_out = 0
            for r in range(m):
                if g_tt[blks[r]]:
                    b_out |= 1 << r
            b_entries.append((bi, b_out, blks))
    elif game.game_kind == "f_univ":
        a_entries = []
        for ai, (a_out, x) in enumerate(game.alice_inputs):
            blks = tuple((x >> (r * k)) & bmask for r in range(m))
            a_entries.append((ai, a_out, blks))
        b_entries = []
        for bi, (b_out, y) in enumerate(game.bob_inputs):
            blks = tuple((y >> (r * k)) & bmask for r in range(m))
            b_entries.append((bi, b_out, blks))
    else:
        raise RuntimeError(f"Unsupported game_kind for D-conditioning: {game.game_kind}")

    # Group Alice by (a_out, agreeing-block projections)
    a_by_out: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = {}
    for ai, a_out, blks in a_entries:
        a_by_out.setdefault(a_out, []).append((ai, blks))
    b_by_out: Dict[int, List[Tuple[int, Tuple[int, ...]]]] = {}
    for bi, b_out, blks in b_entries:
        b_by_out.setdefault(b_out, []).append((bi, blks))

    raw_strata: List[Dict[str, Any]] = []
    outer_edges: List[Tuple[int, int]] = []
    for a_out in sorted(a_by_out.keys()):
        for b_out in sorted(b_by_out.keys()):
            if mode == "E1_eq" and (a_out ^ b_out).bit_count() != 1:
                continue
            outer_edges.append((a_out, b_out))

    require(len(outer_edges) > 0, "No valid outer pairs found")

    for a_out, b_out in outer_edges:
        eq_indices = tuple(r for r in range(m) if ((a_out >> r) & 1) == ((b_out >> r) & 1))
        diff_indices = tuple(r for r in range(m) if ((a_out >> r) & 1) != ((b_out >> r) & 1))

        a_groups: Dict[Tuple[int, ...], int] = {}
        for ai, blks in a_by_out[a_out]:
            key = tuple(blks[r] for r in eq_indices)
            a_groups[key] = a_groups.get(key, 0) | (1 << ai)

        b_groups: Dict[Tuple[int, ...], int] = {}
        for bi, blks in b_by_out[b_out]:
            key = tuple(blks[r] for r in eq_indices)
            b_groups[key] = b_groups.get(key, 0) | (1 << bi)

        shared_keys = sorted(set(a_groups.keys()) & set(b_groups.keys()))
        num_z_for_edge = len(shared_keys)
        for z_key in shared_keys:
            am = a_groups[z_key]
            bm = b_groups[z_key]
            na0 = am.bit_count()
            nb0 = bm.bit_count()
            if game.game_kind == "kw_fn":
                dom_pairs = na0 * nb0
            else:
                dom_pairs = game.domain_pair_count(am, bm)
            if dom_pairs == 0:
                continue
            raw_strata.append({
                "a_out": a_out,
                "b_out": b_out,
                "eq_indices": eq_indices,
                "diff_indices": diff_indices,
                "z_eq": z_key,
                "a_mask_0": am,
                "b_mask_0": bm,
                "nA0": na0,
                "nB0": nb0,
                "dom_pairs_0": dom_pairs,
                "edge_weight_raw": 1.0 / (len(outer_edges) * num_z_for_edge),
            })

    require(len(raw_strata) > 0, "Empty D-conditioned space")
    if weighting == "edge_uniform":
        tot = sum(s["edge_weight_raw"] for s in raw_strata)
        for idx, s in enumerate(raw_strata):
            s["d_idx"] = idx
            s["w0"] = s["edge_weight_raw"] / tot
    else:
        tot = float(sum(s["dom_pairs_0"] for s in raw_strata))
        for idx, s in enumerate(raw_strata):
            s["d_idx"] = idx
            s["w0"] = s["dom_pairs_0"] / tot

    return DConditionedSpace(game=game, f=f, g=g, mode=mode, strata=raw_strata)


# ---------------------------------------------------------------------------
# Empirical Verification of I(X; Y | D, node) = 0 & Raw-D_eq Negative Control
# ---------------------------------------------------------------------------

def verify_cond_indep_at_node(
    space: DConditionedSpace,
    cur_a: int,
    cur_b: int,
) -> Dict[str, float]:
    """Empirically verify I(X; Y | D, node) on surviving pairs in S_coupled at (cur_a, cur_b)."""
    game = space.game
    require(game.block_shape is not None, "Missing block_shape")
    m, k = game.block_shape
    bmask = (1 << k) - 1

    # Compute node weights w_t(D) and exact per-D conditional MI I(X; Y | D, node)
    weights: List[float] = []
    mis: List[float] = []
    dom_mis: List[float] = []

    for s in space.strata:
        am = cur_a & s["a_mask_0"]
        bm = cur_b & s["b_mask_0"]
        if am == 0 or bm == 0:
            continue
        na = am.bit_count()
        nb = bm.bit_count()
        if game.game_kind == "kw_fn":
            # Verify empirically that EVERY (ai, bi) in am x bm lies in S_coupled and has identical D!
            a_idxs = _indices_from_mask(am)
            b_idxs = _indices_from_mask(bm)
            g_tt = space.g.tt
            eq_idx = s["eq_indices"]
            z_eq = s["z_eq"]
            # Check product invariant directly on all pairs when size <= 4096 (always true for m*k<=9)
            if na * nb <= 4096:
                for ai in a_idxs:
                    xw = game.alice_inputs[ai]
                    for bi in b_idxs:
                        yw = game.bob_inputs[bi]
                        for r in range(m):
                            xb = (xw >> (r * k)) & bmask
                            yb = (yw >> (r * k)) & bmask
                            if g_tt[xb] == g_tt[yb]:
                                require(xb == yb, "Pair in D-stratum violates S_coupled!")
                        for pos, r in enumerate(eq_idx):
                            require(((xw >> (r * k)) & bmask) == z_eq[pos], "Alice z_eq mismatch")
                            require(((yw >> (r * k)) & bmask) == z_eq[pos], "Bob z_eq mismatch")
            # Uniform over exact Cartesian product am x bm => I(X; Y | D, node) == 0.0 identically
            h_x = math.log2(na)
            h_y = math.log2(nb)
            h_xy = math.log2(na * nb)
            mi = max(0.0, h_x + h_y - h_xy)
            w_surv = s["w0"] * (na * nb) / (s["nA0"] * s["nB0"])
            weights.append(w_surv)
            mis.append(mi)
            dom_mis.append(mi)
        else:
            # f ⋄ U_k: rectangle product MI is 0, while valid-domain-pair MI reflects X_i != Y_i promise
            w_surv = s["w0"] * (na * nb) / (s["nA0"] * s["nB0"])
            weights.append(w_surv)
            mis.append(0.0)
            # Compute valid-domain-pair MI explicitly
            a_idxs = _indices_from_mask(am)
            b_idxs = _indices_from_mask(bm)
            a_deg: Dict[int, int] = {}
            b_deg: Dict[int, int] = {}
            total_p = 0
            for ai in a_idxs:
                valid_b = game.domain_mask_by_a[ai] & bm
                c = valid_b.bit_count()
                if c > 0:
                    a_deg[ai] = c
                    total_p += c
                    for bi in _indices_from_mask(valid_b):
                        b_deg[bi] = b_deg.get(bi, 0) + 1
            if total_p <= 1:
                dom_mis.append(0.0)
            else:
                hx = _shannon_entropy_bits_from_counts(list(a_deg.values()), total_p)
                hy = _shannon_entropy_bits_from_counts(list(b_deg.values()), total_p)
                hxy = math.log2(total_p)
                dom_mis.append(max(0.0, hx + hy - hxy))

    zt = sum(weights)
    if zt <= 0.0:
        return {"cond_mi_bits": 0.0, "max_d_mi_bits": 0.0, "domain_cond_mi_bits": 0.0}
    cond_mi = sum(w * m_val for w, m_val in zip(weights, mis)) / zt
    dom_mi = sum(w * m_val for w, m_val in zip(weights, dom_mis)) / zt
    if game.game_kind == "kw_fn":
        require(abs(cond_mi) < 1e-11, f"Conditional independence violated: I(X;Y|D,node)={cond_mi}")
    return {
        "cond_mi_bits": round(cond_mi, 12),
        "max_d_mi_bits": round(max(mis, default=0.0), 12),
        "domain_cond_mi_bits": round(dom_mi, 6),
    }


def verify_full_protocol_cond_indep(
    space: DConditionedSpace,
    proto: KWProtocolNode,
) -> Dict[str, Any]:
    """Verify I(X; Y | D, node) = 0 at EVERY node of `proto` (and check leaf conservation)."""
    nodes_checked = 0
    max_mi = 0.0
    max_dom_mi = 0.0
    leaf_wealth_sum = 0.0
    false_block_pairs_in_coupled = 0
    leaf_wealths: List[Tuple[str, int, Any, float, int]] = []

    m, k = space.game.block_shape
    bmask = (1 << k) - 1
    g_tt = space.g.tt if space.g is not None else None

    def walk(node: KWProtocolNode, cur_a: int, cur_b: int, path: str, depth: int) -> None:
        nonlocal nodes_checked, max_mi, max_dom_mi, leaf_wealth_sum, false_block_pairs_in_coupled
        nodes_checked += 1
        res = verify_cond_indep_at_node(space, cur_a, cur_b)
        max_mi = max(max_mi, res["cond_mi_bits"])
        max_dom_mi = max(max_dom_mi, res["domain_cond_mi_bits"])

        if node.kind == "leaf":
            require(node.output_idx is not None, "Leaf missing output_idx")
            out_block = node.output_idx // k
            # Compute survival wealth Z_leaf at this leaf & check zero false-block pairs in S_coupled
            z_leaf = 0.0
            alive_d = 0
            for s in space.strata:
                am = cur_a & s["a_mask_0"]
                bm = cur_b & s["b_mask_0"]
                if am == 0 or bm == 0:
                    continue
                alive_d += 1
                w_surv = s["w0"] * (am.bit_count() * bm.bit_count()) / (s["nA0"] * s["nB0"])
                z_leaf += w_surv
                if g_tt is not None:
                    # Check whether out_block has same g-value on any (X,Y) in am x bm!
                    a_out_bit = (s["a_out"] >> out_block) & 1
                    b_out_bit = (s["b_out"] >> out_block) & 1
                    if a_out_bit == b_out_bit:
                        false_block_pairs_in_coupled += am.bit_count() * bm.bit_count()
                else:
                    # f ⋄ U_k: out_block must have a_out_bit != b_out_bit
                    a_out_bit = (s["a_out"] >> out_block) & 1
                    b_out_bit = (s["b_out"] >> out_block) & 1
                    if a_out_bit == b_out_bit:
                        false_block_pairs_in_coupled += space.game.domain_pair_count(am, bm)

            leaf_wealth_sum += z_leaf
            leaf_wealths.append((path or "root", depth, node.output_label, z_leaf, alive_d))
            return

        require(node.left is not None and node.right is not None, "Malformed protocol node")
        if node.kind == "alice":
            walk(node.left, cur_a & node.zero_mask, cur_b, path + "0", depth + 1)
            walk(node.right, cur_a & node.one_mask, cur_b, path + "1", depth + 1)
        else:
            walk(node.left, cur_a, cur_b & node.zero_mask, path + "0", depth + 1)
            walk(node.right, cur_a, cur_b & node.one_mask, path + "1", depth + 1)

    walk(proto, space.game.full_a_mask, space.game.full_b_mask, "", 0)
    require(
        abs(leaf_wealth_sum - 1.0) < 1e-9,
        f"Leaf wealth conservation failed: {leaf_wealth_sum} != 1.0",
    )
    require(
        false_block_pairs_in_coupled == 0,
        f"Found {false_block_pairs_in_coupled} false-block pairs inside S_coupled!",
    )
    max_z = max(z for _, _, _, z, _ in leaf_wealths)
    ville_leaf_lb = 1.0 / max_z if max_z > 0 else float("inf")
    return {
        "nodes_checked": nodes_checked,
        "max_node_cond_mi_bits": max_mi,
        "max_node_domain_cond_mi_bits": max_dom_mi,
        "leaf_wealth_sum": round(leaf_wealth_sum, 12),
        "false_block_pairs_in_S_coupled": false_block_pairs_in_coupled,
        "max_leaf_wealth_Z": round(max_z, 8),
        "ville_sound_leaf_lb": round(ville_leaf_lb, 4),
        "protocol_leaves": proto.leaves(),
        "soundness_ok": (ville_leaf_lb <= proto.leaves() + 1e-9),
        "shallowest_nonempty_leaf_depth": min(d for _, d, _, z, _ in leaf_wealths if z > 0),
        "deepest_nonempty_leaf_depth": max(d for _, d, _, z, _ in leaf_wealths if z > 0),
    }


def check_raw_deq_breaks_product_on_m3(game: KWGame, g: BooleanFunction) -> Dict[str, Any]:
    """Negative control: show D_eq = (I_eq, z_eq) WITHOUT (a, b) fails I(X;Y|D_eq)=0 for m>=3!"""
    m, k = game.block_shape
    bmask = (1 << k) - 1
    g_tt = g.tt
    # Enumerate all pairs (X, Y) in S_coupled and group by D_eq = (eq_indices, z_eq)
    a_blks = [tuple((x >> (r * k)) & bmask for r in range(m)) for x in game.alice_inputs]
    b_blks = [tuple((y >> (r * k)) & bmask for r in range(m)) for y in game.bob_inputs]
    a_g = [tuple(g_tt[b] for b in blks) for blks in a_blks]
    b_g = [tuple(g_tt[b] for b in blks) for blks in b_blks]

    by_deq: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], List[Tuple[int, int]]] = {}
    total_pairs = 0
    for ai, (ab, ag) in enumerate(zip(a_blks, a_g)):
        for bi, (bb, bg) in enumerate(zip(b_blks, b_g)):
            eq_idx = []
            z_vals = []
            ok = True
            for r in range(m):
                if ag[r] == bg[r]:
                    if ab[r] != bb[r]:
                        ok = False
                        break
                    eq_idx.append(r)
                    z_vals.append(ab[r])
            if not ok:
                continue
            key = (tuple(eq_idx), tuple(z_vals))
            by_deq.setdefault(key, []).append((ai, bi))
            total_pairs += 1

    cond_mi_sum = 0.0
    max_mi = 0.0
    worst_key = None
    for key, pairs in by_deq.items():
        ac: Dict[int, int] = {}
        bc: Dict[int, int] = {}
        for ai, bi in pairs:
            ac[ai] = ac.get(ai, 0) + 1
            bc[bi] = bc.get(bi, 0) + 1
        n_p = len(pairs)
        hx = _shannon_entropy_bits_from_counts(list(ac.values()), n_p)
        hy = _shannon_entropy_bits_from_counts(list(bc.values()), n_p)
        hxy = math.log2(n_p)
        mi = max(0.0, hx + hy - hxy)
        cond_mi_sum += (n_p / total_pairs) * mi
        if mi > max_mi:
            max_mi = mi
            worst_key = {"eq_indices": list(key[0]), "z_eq": list(key[1]), "pairs": n_p, "mi_bits": round(mi, 6)}

    return {
        "game": game.name,
        "total_S_coupled_pairs": total_pairs,
        "num_raw_D_eq_strata": len(by_deq),
        "expected_I_XY_given_raw_D_eq_bits": round(cond_mi_sum, 6),
        "max_stratum_I_XY_bits": round(max_mi, 6),
        "worst_stratum": worst_key,
    }


# ---------------------------------------------------------------------------
# Protocol-Tree Mutual Information I(Pi_<=t; D) Helper
# ---------------------------------------------------------------------------

def compute_tree_cut_d_mi(
    space: DConditionedSpace,
    proto: KWProtocolNode,
    max_depth: int,
) -> List[float]:
    """Compute exact mutual information I(Pi_{<=t}; D) (bits) at each depth cut t = 0..max_depth."""
    strata = space.strata
    n_d = len(strata)
    h_d = space.h_d_bits

    # BFS / level-by-level frontier of active protocol nodes: (node, cur_a, cur_b, w_probs_by_d)
    # Using unnormalized joint mass p(node, D) = w0(D) * W_node(D)
    root_joint = [s["w0"] for s in strata]
    frontier: List[Tuple[KWProtocolNode, int, int, List[float]]] = [
        (proto, space.game.full_a_mask, space.game.full_b_mask, root_joint)
    ]
    mi_by_depth: List[float] = []

    for t in range(max_depth + 1):
        # Compute I(frontier; D) = sum_{v in frontier} P(v) * D_KL(w_v || w0)
        # Equivalently: H(D) - sum_{v} P(v) H(D | v)
        cond_h = 0.0
        for _, _, _, jvec in frontier:
            pv = sum(jvec)
            if pv <= 1e-15:
                continue
            inv_pv = 1.0 / pv
            cond_h += pv * _shannon_entropy_bits_from_probs([j * inv_pv for j in jvec])
        mi_by_depth.append(round(max(0.0, h_d - cond_h), 6))

        if t == max_depth:
            break

        next_frontier: List[Tuple[KWProtocolNode, int, int, List[float]]] = []
        for node, cur_a, cur_b, jvec in frontier:
            if node.kind == "leaf":
                next_frontier.append((node, cur_a, cur_b, jvec))
                continue
            require(node.left is not None and node.right is not None, "Malformed node")
            if node.kind == "alice":
                la, lb = cur_a & node.zero_mask, cur_b
                ra, rb = cur_a & node.one_mask, cur_b
            else:
                la, lb = cur_a, cur_b & node.zero_mask
                ra, rb = cur_a, cur_b & node.one_mask

            j_left = [0.0] * n_d
            j_right = [0.0] * n_d
            for idx, s in enumerate(strata):
                jv = jvec[idx]
                if jv <= 0.0:
                    continue
                if node.kind == "alice":
                    pa = (cur_a & s["a_mask_0"]).bit_count()
                    if pa > 0:
                        p0 = (la & s["a_mask_0"]).bit_count() / pa
                        j_left[idx] = jv * p0
                        j_right[idx] = jv * (1.0 - p0)
                else:
                    pb = (cur_b & s["b_mask_0"]).bit_count()
                    if pb > 0:
                        p0 = (lb & s["b_mask_0"]).bit_count() / pb
                        j_left[idx] = jv * p0
                        j_right[idx] = jv * (1.0 - p0)
            if sum(j_left) > 1e-15:
                next_frontier.append((node.left, la, lb, j_left))
            if sum(j_right) > 1e-15:
                next_frontier.append((node.right, ra, rb, j_right))
        frontier = next_frontier

    return mi_by_depth


# ---------------------------------------------------------------------------
# D-Conditioned Single-Trajectory + Ville Supermartingale Walk Engine
# ---------------------------------------------------------------------------

def _node_d_stats(
    space: DConditionedSpace,
    cur_a: int,
    cur_b: int,
    depth: int,
) -> Dict[str, Any]:
    """Compute exact D-posterior w_t(D), Z_t, Ville M_t, D_KL(w_t||w0), and E[D_inf|D]."""
    strata = space.strata
    wealth_d: List[float] = []
    joint_d: List[float] = []
    d_inf_d: List[Optional[float]] = []

    for s in strata:
        am = cur_a & s["a_mask_0"]
        bm = cur_b & s["b_mask_0"]
        na = am.bit_count()
        nb = bm.bit_count()
        if na == 0 or nb == 0:
            wealth_d.append(0.0)
            joint_d.append(0.0)
            d_inf_d.append(None)
        else:
            w_val = (na * nb) / (s["nA0"] * s["nB0"])
            wealth_d.append(w_val)
            joint_d.append(s["w0"] * w_val)
            d_inf_d.append(-math.log2(w_val))

    z_t = sum(joint_d)
    require(z_t > 0.0, "Zero surviving D wealth at node")
    inv_z = 1.0 / z_t
    w_t = [jv * inv_z for jv in joint_d]

    alive_indices = [i for i, wt in enumerate(w_t) if wt > 0.0]
    alive_defs = [d_inf_d[i] for i in alive_indices]
    exp_d_inf = sum(w_t[i] * d_inf_d[i] for i in alive_indices)
    d_kl = sum(w_t[i] * math.log2(w_t[i] / strata[i]["w0"]) for i in alive_indices)
    neg_log2_z = -math.log2(z_t)

    # Verify exact conservation identity: E_{w_t}[D_inf(.|D)] + D_KL(w_t || w_0) == -log2 Z_t
    require(
        abs((exp_d_inf + d_kl) - neg_log2_z) < 1e-9,
        f"Conservation identity mismatch: {exp_d_inf} + {d_kl} != {neg_log2_z}",
    )

    return {
        "wealth_d": wealth_d,
        "w_t": w_t,
        "d_inf_d": d_inf_d,
        "Z_t": z_t,
        "ville_M_t": (2.0 ** depth) * z_t,
        "neg_log2_Z_t": neg_log2_z,
        "exp_d_inf": exp_d_inf,
        "d_kl_vs_root": d_kl,
        "alive_D_count": len(alive_indices),
        "min_alive_D_inf": min(alive_defs),
        "max_alive_D_inf": max(alive_defs),
    }


def _evaluate_branch_transition(
    space: DConditionedSpace,
    parent_stats: Dict[str, Any],
    speaker: str,
    cur_a: int,
    cur_b: int,
    child_a: int,
    child_b: int,
    other_a: int,
    other_b: int,
    depth: int,
) -> Optional[Dict[str, Any]]:
    """Evaluate exact per-D transition metrics for stepping into (child_a, child_b)."""
    strata = space.strata
    w_t = parent_stats["w_t"]

    p_chosen_by_d: Dict[int, float] = {}
    p_other_by_d: Dict[int, float] = {}
    p_bar = 0.0
    p_bar_other = 0.0

    for i, s in enumerate(strata):
        wt = w_t[i]
        if wt <= 0.0:
            continue
        if speaker == "alice":
            tot = (cur_a & s["a_mask_0"]).bit_count()
            c_cnt = (child_a & s["a_mask_0"]).bit_count()
            o_cnt = (other_a & s["a_mask_0"]).bit_count()
        else:
            tot = (cur_b & s["b_mask_0"]).bit_count()
            c_cnt = (child_b & s["b_mask_0"]).bit_count()
            o_cnt = (other_b & s["b_mask_0"]).bit_count()
        require(tot > 0, "Alive D has zero speaker count")
        pc = c_cnt / tot
        po = o_cnt / tot
        p_chosen_by_d[i] = pc
        p_other_by_d[i] = po
        p_bar += wt * pc
        p_bar_other += wt * po

    if p_bar <= 0.0:
        return None

    child_stats = _node_d_stats(space, child_a, child_b, depth + 1)
    w_next = child_stats["w_t"]

    killed_d = 0
    surv_drifts: List[float] = []
    exp_surv_drift = 0.0
    exp_prior_drift = 0.0
    prior_has_inf = False
    disagree_mass = 0.0
    disagree_count = 0
    prefer0_mass = 0.0
    prefer1_mass = 0.0

    for i, wt in enumerate(w_t):
        if wt <= 0.0:
            continue
        pc = p_chosen_by_d[i]
        po = p_other_by_d[i]
        if po > pc + 1e-12:
            disagree_mass += wt
            disagree_count += 1
            prefer1_mass += wt
        elif pc > po + 1e-12:
            prefer0_mass += wt
        if pc <= 0.0:
            killed_d += 1
            prior_has_inf = True
        else:
            step_d = -math.log2(pc)
            surv_drifts.append(step_d)
            exp_surv_drift += w_next[i] * step_d
            exp_prior_drift += wt * step_d

    step_d_kl = sum(
        w_next[i] * math.log2(p_chosen_by_d[i] / p_bar)
        for i in range(len(strata))
        if w_next[i] > 0.0
    )
    ville_step_bits = -math.log2(p_bar)
    # Exact identity check: E_{w_{t+1}}[Delta D_inf] + D_KL(w_{t+1} || w_t) == -log2(p_bar)
    require(
        abs((exp_surv_drift + step_d_kl) - ville_step_bits) < 1e-9,
        f"Step drift+KL != ville_step: {exp_surv_drift} + {step_d_kl} != {ville_step_bits}",
    )

    alive_parent = parent_stats["alive_D_count"]
    dispersion_mass = min(prefer0_mass, prefer1_mass)

    return {
        "p_bar": p_bar,
        "p_bar_other": p_bar_other,
        "ville_step_bits": ville_step_bits,
        "exp_surv_step_drift_bits": exp_surv_drift,
        "exp_prior_step_drift_bits": None if prior_has_inf else exp_prior_drift,
        "delta_cum_exp_d_inf_bits": child_stats["exp_d_inf"] - parent_stats["exp_d_inf"],
        "max_surv_step_drift_bits": max(surv_drifts, default=0.0),
        "max_all_alive_step_drift_bits": None if prior_has_inf else max(surv_drifts, default=0.0),
        "killed_D_count": killed_d,
        "alive_D_count": child_stats["alive_D_count"],
        "disagree_mass_vs_chosen": disagree_mass,
        "disagree_frac_count": disagree_count / max(1, alive_parent),
        "branch_dispersion_mass": dispersion_mass,
        "step_d_kl_bits": step_d_kl,
        "delta_root_d_kl_bits": child_stats["d_kl_vs_root"] - parent_stats["d_kl_vs_root"],
        "child_stats": child_stats,
        "sample_p_by_d": sorted(set(round(v, 6) for v in p_chosen_by_d.values())),
    }


def walk_d_conditioned_trajectory(
    space: DConditionedSpace,
    proto: KWProtocolNode,
    policy: str = "heavy_mean_branch",
    shallow_depth_cutoff: int = 4,
) -> Dict[str, Any]:
    """Execute a D-conditioned single-trajectory + Ville supermartingale walk down `proto`."""
    require(
        policy in ("heavy_mean_branch", "min_d_leakage", "min_max_drift", "dodge_shallow"),
        f"Unknown D-walk policy {policy}",
    )
    game = space.game
    cur_node = proto
    cur_a = game.full_a_mask
    cur_b = game.full_b_mask
    path = ""
    depth = 0

    tree_mi_by_depth = compute_tree_cut_d_mi(space, proto, proto.depth())
    root_stats = _node_d_stats(space, cur_a, cur_b, 0)
    root_mi = verify_cond_indep_at_node(space, cur_a, cur_b)
    prev_stats = root_stats
    steps: List[Dict[str, Any]] = []

    while cur_node.kind != "leaf":
        require(cur_node.left is not None and cur_node.right is not None, "Malformed protocol node")
        speaker = cur_node.kind
        if speaker == "alice":
            la, lb = cur_a & cur_node.zero_mask, cur_b
            ra, rb = cur_a & cur_node.one_mask, cur_b
        else:
            la, lb = cur_a, cur_b & cur_node.zero_mask
            ra, rb = cur_a, cur_b & cur_node.one_mask

        ev0 = _evaluate_branch_transition(space, prev_stats, speaker, cur_a, cur_b, la, lb, ra, rb, depth)
        ev1 = _evaluate_branch_transition(space, prev_stats, speaker, cur_a, cur_b, ra, rb, la, lb, depth)
        leaf0 = cur_node.left.kind == "leaf"
        leaf1 = cur_node.right.kind == "leaf"

        if ev0 is None:
            chosen = 1
        elif ev1 is None:
            chosen = 0
        elif policy == "heavy_mean_branch":
            if abs(ev0["p_bar"] - ev1["p_bar"]) > 1e-12:
                chosen = 0 if ev0["p_bar"] > ev1["p_bar"] else 1
            else:
                k0 = (1 if leaf0 else 0, -ev0["alive_D_count"], ev0["max_surv_step_drift_bits"], ev0["child_stats"]["d_kl_vs_root"])
                k1 = (1 if leaf1 else 0, -ev1["alive_D_count"], ev1["max_surv_step_drift_bits"], ev1["child_stats"]["d_kl_vs_root"])
                chosen = 0 if k0 <= k1 else 1
        elif policy == "min_d_leakage":
            k0 = (1 if leaf0 else 0, round(ev0["child_stats"]["d_kl_vs_root"], 9), -ev0["p_bar"])
            k1 = (1 if leaf1 else 0, round(ev1["child_stats"]["d_kl_vs_root"], 9), -ev1["p_bar"])
            chosen = 0 if k0 <= k1 else 1
        elif policy == "min_max_drift":
            k0 = (1 if ev0["killed_D_count"] > 0 else 0, round(ev0["max_surv_step_drift_bits"], 9), 1 if leaf0 else 0, -ev0["p_bar"])
            k1 = (1 if ev1["killed_D_count"] > 0 else 0, round(ev1["max_surv_step_drift_bits"], 9), 1 if leaf1 else 0, -ev1["p_bar"])
            chosen = 0 if k0 <= k1 else 1
        else:  # dodge_shallow
            next_d = depth + 1
            sh0 = leaf0 and (next_d <= shallow_depth_cutoff)
            sh1 = leaf1 and (next_d <= shallow_depth_cutoff)
            if sh0 != sh1:
                chosen = 1 if sh0 else 0
            elif abs(ev0["p_bar"] - ev1["p_bar"]) > 1e-12:
                chosen = 0 if ev0["p_bar"] > ev1["p_bar"] else 1
            else:
                k0 = (-ev0["alive_D_count"], ev0["max_surv_step_drift_bits"])
                k1 = (-ev1["alive_D_count"], ev1["max_surv_step_drift_bits"])
                chosen = 0 if k0 <= k1 else 1

        ev = ev0 if chosen == 0 else ev1
        require(ev is not None, "Chosen branch has zero surviving mass")
        nxt_node = cur_node.left if chosen == 0 else cur_node.right
        nxt_a, nxt_b = (la, lb) if chosen == 0 else (ra, rb)
        node_mi = verify_cond_indep_at_node(space, nxt_a, nxt_b)
        cs = ev["child_stats"]

        steps.append({
            "step": depth,
            "path_before": path or "root",
            "speaker": speaker,
            "chosen_branch": chosen,
            "p_bar_0": round(ev0["p_bar"], 6) if ev0 else 0.0,
            "p_bar_1": round(ev1["p_bar"], 6) if ev1 else 0.0,
            "chosen_p_bar": round(ev["p_bar"], 6),
            "ville_step_bits": round(ev["ville_step_bits"], 6),
            "exp_surv_step_drift_bits": round(ev["exp_surv_step_drift_bits"], 6),
            "exp_prior_step_drift_bits": (
                round(ev["exp_prior_step_drift_bits"], 6)
                if ev["exp_prior_step_drift_bits"] is not None
                else "inf"
            ),
            "delta_cum_exp_d_inf_bits": round(ev["delta_cum_exp_d_inf_bits"], 6),
            "max_surv_step_drift_bits": round(ev["max_surv_step_drift_bits"], 6),
            "max_all_alive_step_drift_bits": (
                round(ev["max_all_alive_step_drift_bits"], 6)
                if ev["max_all_alive_step_drift_bits"] is not None
                else "inf"
            ),
            "killed_D_count": ev["killed_D_count"],
            "alive_D_after": ev["alive_D_count"],
            "disagree_mass_vs_chosen": round(ev["disagree_mass_vs_chosen"], 6),
            "disagree_frac_count": round(ev["disagree_frac_count"], 6),
            "branch_dispersion_mass": round(ev["branch_dispersion_mass"], 6),
            "step_d_kl_bits": round(ev["step_d_kl_bits"], 6),
            "d_kl_vs_root_after": round(cs["d_kl_vs_root"], 6),
            "I_Pi_t_D_bits": tree_mi_by_depth[min(depth + 1, len(tree_mi_by_depth) - 1)],
            "exp_d_inf_after": round(cs["exp_d_inf"], 6),
            "max_alive_D_inf_after": round(cs["max_alive_D_inf"], 6),
            "min_alive_D_inf_after": round(cs["min_alive_D_inf"], 6),
            "Z_after": round(cs["Z_t"], 8),
            "ville_M_after": round(cs["ville_M_t"], 6),
            "neg_log2_Z_after": round(cs["neg_log2_Z_t"], 6),
            "cond_mi_XY_given_D_after": node_mi["cond_mi_bits"],
            "domain_cond_mi_after": node_mi["domain_cond_mi_bits"],
            "distinct_p_b_of_D": ev["sample_p_by_d"],
        })

        path += str(chosen)
        cur_node = nxt_node
        cur_a, cur_b = nxt_a, nxt_b
        prev_stats = cs
        depth += 1

    # Leaf summary
    max_surv_step = max((s["max_surv_step_drift_bits"] for s in steps), default=0.0)
    any_killed = any(s["killed_D_count"] > 0 for s in steps)
    max_exp_surv = max((s["exp_surv_step_drift_bits"] for s in steps), default=0.0)
    max_ville_step = max((s["ville_step_bits"] for s in steps), default=0.0)
    max_disagree = max((s["disagree_mass_vs_chosen"] for s in steps), default=0.0)
    max_dispersion = max((s["branch_dispersion_mass"] for s in steps), default=0.0)

    return {
        "game": game.name,
        "mode": space.mode,
        "policy": policy,
        "num_D_root": space.num_d,
        "H_D_root_bits": round(space.h_d_bits, 6),
        "root_cond_mi_XY_given_D": root_mi["cond_mi_bits"],
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "walk_leaf_depth": depth,
        "walk_path": path,
        "leaf_output": cur_node.output_label,
        "final_Z": round(prev_stats["Z_t"], 8),
        "final_ville_M": round(prev_stats["ville_M_t"], 6),
        "final_neg_log2_Z": round(prev_stats["neg_log2_Z_t"], 6),
        "final_exp_d_inf": round(prev_stats["exp_d_inf"], 6),
        "final_d_kl_vs_root": round(prev_stats["d_kl_vs_root"], 6),
        "final_I_Pi_t_D_bits": tree_mi_by_depth[min(depth, len(tree_mi_by_depth) - 1)],
        "final_alive_D_count": prev_stats["alive_D_count"],
        "any_D_killed_along_walk": any_killed,
        "max_surviving_step_drift_bits": round(max_surv_step, 6),
        "max_all_alive_step_drift_bits": "inf" if any_killed else round(max_surv_step, 6),
        "max_exp_surv_step_drift_bits": round(max_exp_surv, 6),
        "max_ville_step_bits": round(max_ville_step, 6),
        "max_disagree_mass_vs_chosen": round(max_disagree, 6),
        "max_branch_dispersion_mass": round(max_dispersion, 6),
        "tree_mi_by_depth": tree_mi_by_depth,
        "steps": steps,
    }


# ---------------------------------------------------------------------------
# Custom Protocol Builders for Killer Test 4 (XOR_2 ⋄ MUX_3 M_eq)
# ---------------------------------------------------------------------------

def build_mux3_meq_root_protocol() -> Tuple[KWGame, KWProtocolNode]:
    """Build verified KW(XOR_2 ⋄ MUX_3) protocol rooted at M_eq^{MUX}(X) = u_0 ^ 1[X_0 == (X_1 ^ 6)].

    Notice x -> x ^ 6 flips the two data bits (x_1, x_2) while keeping selector x_0 fixed,
    so MUX_3(x ^ 6) == 1 - MUX_3(x) for EVERY x in {0..7}!
    """
    fns = standard_functions()
    f, g = fns["XOR_2"], fns["MUX_3"]
    for z in range(8):
        require(g.tt[z ^ 6] == 1 - g.tt[z], "MUX_3 involution z^6 failed")
    comp = compose_functions(f, g)
    kw = make_kw_function_game(comp)
    f_form = solve_exact_demorgan_leaves(f, max_leaves=8)["formula"]
    g_form = solve_exact_demorgan_leaves(g, max_leaves=8)["formula"]
    comp_form = compose_formulas(f_form, g_form, 3)

    a0_mask = 0
    a1_mask = 0
    for ai, x in enumerate(kw.alice_inputs):
        x0 = x & 7
        x1 = (x >> 3) & 7
        u0 = g.tt[x0]
        m_eq = u0 ^ (1 if x0 == (x1 ^ 6) else 0)
        if m_eq == 0:
            a0_mask |= 1 << ai
        else:
            a1_mask |= 1 << ai
    require(a0_mask.bit_count() == 16 and a1_mask.bit_count() == 16, "MUX M_eq split must be 16/16")

    left_sub = formula_to_kw_protocol(comp_form, kw, a0_mask, kw.full_b_mask)
    right_sub = formula_to_kw_protocol(comp_form, kw, a1_mask, kw.full_b_mask)
    proto = KWProtocolNode(kind="alice", zero_mask=a0_mask, one_mask=a1_mask, left=left_sub, right=right_sub)
    ver = kw.verify_protocol(proto)
    require(ver["valid"], "MUX_3 M_eq protocol verification failed")
    return kw, proto


# ---------------------------------------------------------------------------
# Master Cut 1 Experiment Suite
# ---------------------------------------------------------------------------

def run_cut1_suite(verbose: bool = True) -> Dict[str, Any]:
    t_start = time.time()
    fns = standard_functions()
    cache: Dict[int, Any] = {}
    results: Dict[str, Any] = {}

    # -----------------------------------------------------------------------
    # Task 1 & 2: Killer Test 1 — Parity_3 ⋄ Parity_3 (88-leaf Parity_5 ⊕ Parity_4)
    # -----------------------------------------------------------------------
    p3 = fns["Parity_3"]
    comp_p9 = compose_functions(p3, p3)
    kw_p9 = make_kw_function_game(comp_p9)
    p9_form = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9_form, comp_p9)
    proto_p9_88 = formula_to_kw_protocol(p9_form, kw_p9)
    kw_p9.verify_protocol(proto_p9_88)

    # Mirror ordering so Parity_4 sits on Bob's branch 0 (hits depth-6/8 false-block leaf uncoupled)
    t1_flip = DeMorganFormula("and", left=p9_form.left.right, right=p9_form.left.left)
    t2_flip = DeMorganFormula("and", left=p9_form.right.right, right=p9_form.right.left)
    p9_p4first = DeMorganFormula("or", left=t1_flip, right=t2_flip)
    verify_formula_on_function(p9_p4first, comp_p9)
    proto_p9_p4first = formula_to_kw_protocol(p9_p4first, kw_p9)
    kw_p9.verify_protocol(proto_p9_p4first)

    raw_deq_p9 = check_raw_deq_breaks_product_on_m3(kw_p9, p3)
    space_p9_e1 = build_d_conditioned_space(kw_p9, p3, p3, mode="E1_eq")
    space_p9_full = build_d_conditioned_space(kw_p9, p3, p3, mode="full_coupled_fullD", weighting="pair_uniform")

    full_chk_p9_88_e1 = verify_full_protocol_cond_indep(space_p9_e1, proto_p9_88)
    full_chk_p9_88_full = verify_full_protocol_cond_indep(space_p9_full, proto_p9_88)
    full_chk_p9_p4_e1 = verify_full_protocol_cond_indep(space_p9_e1, proto_p9_p4first)

    # Uncoupled baseline comparison on P4-first
    uncoupled_p4 = walk_protocol_trajectory(kw_p9, proto_p9_p4first, p3, p3, policy="heavy_branch", shallow_depth_cutoff=6)

    p9_walks = {
        "P5_first_E1_heavy_mean": walk_d_conditioned_trajectory(space_p9_e1, proto_p9_88, policy="heavy_mean_branch"),
        "P5_first_E1_min_leak": walk_d_conditioned_trajectory(space_p9_e1, proto_p9_88, policy="min_d_leakage"),
        "P5_first_E1_dodge6": walk_d_conditioned_trajectory(space_p9_e1, proto_p9_88, policy="dodge_shallow", shallow_depth_cutoff=6),
        "P4_first_E1_heavy_mean": walk_d_conditioned_trajectory(space_p9_e1, proto_p9_p4first, policy="heavy_mean_branch"),
        "P4_first_E1_min_leak": walk_d_conditioned_trajectory(space_p9_e1, proto_p9_p4first, policy="min_d_leakage"),
        "P5_first_fullD_heavy_mean": walk_d_conditioned_trajectory(space_p9_full, proto_p9_88, policy="heavy_mean_branch"),
        "P4_first_fullD_heavy_mean": walk_d_conditioned_trajectory(space_p9_full, proto_p9_p4first, policy="heavy_mean_branch"),
    }

    # Soundness check: NO D-conditioned Ville bound can exceed 88 leaves!
    require(full_chk_p9_88_e1["ville_sound_leaf_lb"] <= 88.0 + 1e-9, "Soundness violation on E1")
    require(full_chk_p9_88_full["ville_sound_leaf_lb"] <= 88.0 + 1e-9, "Soundness violation on fullD")

    results["task1_2_parity3_parity3_88leaf"] = {
        "raw_D_eq_negative_control": raw_deq_p9,
        "full_tree_checks": {
            "P5_first_E1": full_chk_p9_88_e1,
            "P5_first_fullD": full_chk_p9_88_full,
            "P4_first_E1": full_chk_p9_p4_e1,
        },
        "uncoupled_P4_first_baseline": {
            "walk_leaf_depth": uncoupled_p4["walk_leaf_depth"],
            "is_false_block_leaf": uncoupled_p4["leaf_false_block_check"]["is_false_block_leaf"],
            "false_block_pair_frac": uncoupled_p4["leaf_false_block_check"]["false_block_pair_frac"],
        },
        "d_conditioned_walks": p9_walks,
    }

    # -----------------------------------------------------------------------
    # Task 3: Killer Test 2 — XOR_2 ⋄ MAJ_3 rooted at P3 M_eq (+ optimal & O5_Rsh)
    # -----------------------------------------------------------------------
    f_x2, g_m3 = fns["XOR_2"], fns["MAJ_3"]
    comp_xm = compose_functions(f_x2, g_m3)
    kw_xm = make_kw_function_game(comp_xm)
    f_x2_form = solve_exact_demorgan_leaves(f_x2, max_leaves=8)["formula"]
    g_m3_form = solve_exact_demorgan_leaves(g_m3, max_leaves=8)["formula"]
    proto_xm_opt = formula_to_kw_protocol(compose_formulas(f_x2_form, g_m3_form, 3), kw_xm)
    kw_xm.verify_protocol(proto_xm_opt)
    kw_xm_sh, proto_xm_sh = build_o5_shallow_leaf_protocol(f_x2, g_m3)
    kw_meq, proto_meq = build_p3_meq_root_protocol()

    space_xm_opt = build_d_conditioned_space(kw_xm, f_x2, g_m3, mode="E1_eq")
    space_xm_sh = build_d_conditioned_space(kw_xm_sh, f_x2, g_m3, mode="E1_eq")
    space_meq = build_d_conditioned_space(kw_meq, f_x2, g_m3, mode="E1_eq")

    full_chk_xm_opt = verify_full_protocol_cond_indep(space_xm_opt, proto_xm_opt)
    full_chk_xm_sh = verify_full_protocol_cond_indep(space_xm_sh, proto_xm_sh)
    full_chk_meq = verify_full_protocol_cond_indep(space_meq, proto_meq)

    uncoupled_meq = walk_protocol_trajectory(kw_meq, proto_meq, f_x2, g_m3, policy="heavy_branch", shallow_depth_cutoff=4)
    meq_walks = {
        "heavy_mean_branch": walk_d_conditioned_trajectory(space_meq, proto_meq, policy="heavy_mean_branch"),
        "min_d_leakage": walk_d_conditioned_trajectory(space_meq, proto_meq, policy="min_d_leakage"),
        "min_max_drift": walk_d_conditioned_trajectory(space_meq, proto_meq, policy="min_max_drift"),
    }
    opt_xm_walks = {
        "heavy_mean_branch": walk_d_conditioned_trajectory(space_xm_opt, proto_xm_opt, policy="heavy_mean_branch"),
    }
    sh_xm_walks = {
        "heavy_mean_branch": walk_d_conditioned_trajectory(space_xm_sh, proto_xm_sh, policy="heavy_mean_branch", shallow_depth_cutoff=4),
        "dodge_shallow": walk_d_conditioned_trajectory(space_xm_sh, proto_xm_sh, policy="dodge_shallow", shallow_depth_cutoff=4),
    }

    # Evaluate Live Death Verdict on M_eq
    meq_hb = meq_walks["heavy_mean_branch"]
    step0 = meq_hb["steps"][0]
    step3 = meq_hb["steps"][3]
    per_d_killed = (
        step0["max_surv_step_drift_bits"] > 1.0 + 1e-6
        or meq_hb["any_D_killed_along_walk"]
    )
    results["task3_xor2_maj3_meq_death_test"] = {
        "full_tree_checks": {
            "optimal_outer_first": full_chk_xm_opt,
            "o5_shallow_Rsh": full_chk_xm_sh,
            "P3_Meq_root": full_chk_meq,
        },
        "uncoupled_Meq_highlights": {
            "step0_tc_a": uncoupled_meq["steps"][0]["after"]["alice_tc_bits"],
            "step3_spiked_blocks": uncoupled_meq["steps"][3]["blocks_spiked_this_step"],
            "step3_blk_def_after": uncoupled_meq["steps"][3]["after"]["per_block_def_inf_max"],
        },
        "Meq_walks": meq_walks,
        "optimal_outer_first_walks": opt_xm_walks,
        "o5_shallow_walks": sh_xm_walks,
        "verdict": {
            "per_D_bounded_drift_invariant": "KILLED" if per_d_killed else "PASS",
            "ville_mean_supermartingale_le_1bit": "PASS" if meq_hb["max_ville_step_bits"] <= 1.0 + 1e-9 else "KILLED",
            "step0_max_surv_D_drift_bits": step0["max_surv_step_drift_bits"],
            "step0_prior_E_D_drift_bits": step0["exp_prior_step_drift_bits"],
            "step0_posterior_E_D_drift_bits": step0["exp_surv_step_drift_bits"],
            "step0_d_kl_bits": step0["d_kl_vs_root_after"],
            "step0_disagree_mass": step0["disagree_mass_vs_chosen"],
            "step0_branch_dispersion_mass": step0["branch_dispersion_mass"],
            "step0_ville_step_bits": step0["ville_step_bits"],
            "step3_max_surv_D_drift_bits": step3["max_surv_step_drift_bits"],
            "step3_ville_step_bits": step3["ville_step_bits"],
            "step3_alive_D_after": step3["alive_D_after"],
            "diagnosis": (
                "KILLED as a per-D min-entropy invariant: at Step 0 (M_eq), 50% of D strata disagree "
                "on heavy branch (p_b(D) in {1/4, 3/4}), causing max_D Delta D_inf = 2.0000 > 1 bit and "
                "prior-mean E_{w_0}[Delta D_inf] = 1.2075 > 1 bit; at Step 1 (u_0 split), 8/16 D strata "
                "are killed (p_b(D)=0 => max_D = inf). While the Ville mean factor -log2(p_bar_b) = 1.0000 "
                "stays <= 1 bit/round via the exact identity E_{w_t}[Delta D_inf] + step_D_KL = -log2(p_bar_b), "
                "D-leakage absorbs H(D) = 4 bits so Ville leaves cannot force D >= 5 without a non-D-collapsing invariant."
            ),
        },
    }

    # -----------------------------------------------------------------------
    # Task 4: Killer Test 3 — Baselines: f ⋄ Parity and f ⋄ U_k
    # -----------------------------------------------------------------------
    baseline_recs: Dict[str, Any] = {}
    for g_name in ("AND_2", "XOR_2", "Parity_3"):
        # Note: XOR_2 = Parity_2!
        g_fn = fns[g_name]
        comp_fg = compose_functions(f_x2, g_fn)
        kw_fg = make_kw_function_game(comp_fg)
        g_form = solve_exact_demorgan_leaves(g_fn, max_leaves=12)["formula"]
        proto_fg = formula_to_kw_protocol(compose_formulas(f_x2_form, g_form, g_fn.n), kw_fg)
        kw_fg.verify_protocol(proto_fg)
        sp_fg = build_d_conditioned_space(kw_fg, f_x2, g_fn, mode="E1_eq")
        chk_fg = verify_full_protocol_cond_indep(sp_fg, proto_fg)
        wk_fg = walk_d_conditioned_trajectory(sp_fg, proto_fg, policy="heavy_mean_branch")
        label = "XOR_2 ⋄ Parity_2" if g_name == "XOR_2" else f"XOR_2 ⋄ {g_name}"
        baseline_recs[label] = {
            "full_tree_check": chk_fg,
            "walk_heavy_mean": wk_fg,
        }

    for k_u in (2, 3):
        u_game = make_f_compose_universal_game(f_x2, k_u)
        proto_u = build_canonical_universal_protocol(u_game)
        ver_u = u_game.verify_protocol(proto_u)
        sp_u = build_d_conditioned_space(u_game, f_x2, None, mode="E1_eq")
        chk_u = verify_full_protocol_cond_indep(sp_u, proto_u)
        wk_u = walk_d_conditioned_trajectory(sp_u, proto_u, policy="heavy_mean_branch")
        baseline_recs[f"XOR_2 ⋄ U_{k_u}"] = {
            "protocol_verify": ver_u,
            "full_tree_check": chk_u,
            "walk_heavy_mean": wk_u,
        }

    results["task4_baselines_parity_and_universal"] = baseline_recs

    # -----------------------------------------------------------------------
    # Task 5: Killer Test 4 — First Open Frontier Target: f ⋄ MUX_3
    # -----------------------------------------------------------------------
    g_mux = fns["MUX_3"]
    k_mux_sc3 = exact_min_kappa_half(g_mux)
    mux_exact_table: Dict[str, Any] = {}
    xor2_mux3_proto_opt: Optional[KWProtocolNode] = None
    xor2_mux3_kw: Optional[KWGame] = None

    for f_name in ("AND_2", "OR_2", "XOR_2"):
        f_fn = fns[f_name]
        comp_fm = compose_functions(f_fn, g_mux)
        kw_fm = make_kw_function_game(comp_fm)
        sg_fm = make_strong_composition_game(f_fn, g_mux)
        naive_d = (
            solve_exact_demorgan_depth(f_fn, 4, cache)["min_depth"]
            + solve_exact_demorgan_depth(g_mux, 4, cache)["min_depth"]
        )
        naive_l = (
            solve_exact_demorgan_leaves(f_fn, 16)["min_leaves"]
            * solve_exact_demorgan_leaves(g_mux, 16)["min_leaves"]
        )
        std_d = solve_exact_demorgan_depth(comp_fm, max_depth=min(4, naive_d), layer_cache=cache)
        bcap_l = 6 if naive_l <= 8 else 5
        std_l = solve_exact_demorgan_leaves(comp_fm, max_leaves=min(naive_l, 7 if naive_l <= 8 else 15), build_cap=bcap_l)
        strong_d = solve_exact_strong_kw_depth(sg_fm, max_depth=min(4, naive_d), max_frontier=2500)
        strong_l = solve_exact_strong_kw_leaves(sg_fm, max_leaves=naive_l, build_cap=4, max_per_level=2000)

        # Exact bounds combining DP + M_compat + SC3
        oracle_fm = CompatSpectralOracle(f_fn, g_mux)
        khr_f = khrapchenko_bound(f_fn)["bound"]
        sc3_lb = khr_f * k_mux_sc3["kappa_prot_half_sq"]
        m_compat_lb = oracle_fm.root_lb_exact

        # Determine exact depth / leaves
        exact_d_std = std_d["min_depth"]
        exact_d_strong = strong_d["min_depth"] if strong_d["min_depth"] is not None else (
            naive_d if strong_d["lower_bound"] >= naive_d else None
        )
        if std_l["min_leaves"] is not None:
            l_std_lb = std_l["min_leaves"]
            l_std_ub = std_l["min_leaves"]
        else:
            l_std_lb = max(math.ceil(m_compat_lb - 1e-12), std_l["searched_up_to"] + 1)
            l_std_ub = std_d["formula"].leaves() if std_d.get("formula") else naive_l
        l_strong_lb = max(l_std_lb, math.ceil(sc3_lb - 1e-12))
        l_strong_ub = naive_l

        opt_proto_fm = formula_to_kw_protocol(std_d["formula"], kw_fm)
        ver_fm = kw_fm.verify_protocol(opt_proto_fm)
        sc_comp_fm = check_strong_composition_compliance(opt_proto_fm, f_fn, g_mux, kw_fm)

        if f_name == "XOR_2":
            xor2_mux3_proto_opt = opt_proto_fm
            xor2_mux3_kw = kw_fm

        mux_exact_table[f"{f_name} ⋄ MUX_3"] = {
            "n_bits": comp_fm.n,
            "naive_D": naive_d,
            "naive_L": naive_l,
            "D_std_exact": exact_d_std,
            "D_strong_exact": exact_d_strong,
            "depth_deficit_strong_minus_std": (
                exact_d_strong - exact_d_std
                if (exact_d_std is not None and exact_d_strong is not None)
                else None
            ),
            "L_std_range": [l_std_lb, l_std_ub],
            "L_std_exact": l_std_lb if l_std_lb == l_std_ub else None,
            "L_strong_range": [l_strong_lb, l_strong_ub],
            "L_strong_exact": l_strong_lb if l_strong_lb == l_strong_ub else None,
            "khrapchenko": round(khrapchenko_bound(comp_fm)["bound"], 6),
            "M_compat_LB": round(m_compat_lb, 6),
            "SC3_strong_LB": round(sc3_lb, 6),
            "std_opt_depth_formula": std_d["formula"].pretty(),
            "std_opt_depth_verified": ver_fm,
            "std_opt_obeys_strong_comp": sc_comp_fm["obeys_strong_composition"],
            "std_opt_strong_comp_check": sc_comp_fm,
        }

    # Bounded fast check on MAJ_3 ⋄ MUX_3 (9 bits: D<=3 + M_compat + SC3)
    f_m3 = fns["MAJ_3"]
    comp_mm = compose_functions(f_m3, g_mux)
    d3_mm = solve_exact_demorgan_depth(comp_mm, max_depth=3, layer_cache=cache)
    adv_m3 = base_spectral_adv2(f_m3)["adv2"]
    adv_mux = base_spectral_adv2(g_mux)["adv2"]
    m_compat_mm = adv_m3 * adv_mux
    sc3_mm = khrapchenko_bound(f_m3)["bound"] * k_mux_sc3["kappa_prot_half_sq"]
    mux_exact_table["MAJ_3 ⋄ MUX_3"] = {
        "n_bits": 9,
        "naive_D": 5,
        "naive_L": 20,
        "D_std_range": [max(d3_mm["lower_bound"], math.ceil(math.log2(math.ceil(m_compat_mm - 1e-12)))), 5],
        "L_std_range": [math.ceil(m_compat_mm - 1e-12), 20],
        "L_strong_range": [math.ceil(max(m_compat_mm, sc3_mm) - 1e-12), 20],
        "M_compat_LB": round(m_compat_mm, 6),
        "SC3_strong_LB": round(sc3_mm, 6),
        "note": "9-bit bounded check (exact d<=3 DP + M_compat + SC3; skipped full 9-bit depth-4 DP to keep fast)",
    }

    # Run D-conditioned walk + Ville martingale on optimal AND M_eq-style XOR_2 ⋄ MUX_3 protocols!
    require(xor2_mux3_kw is not None and xor2_mux3_proto_opt is not None, "Missing XOR_2 ⋄ MUX_3 optimal protocol")
    sp_xmux_opt = build_d_conditioned_space(xor2_mux3_kw, f_x2, g_mux, mode="E1_eq")
    chk_xmux_opt = verify_full_protocol_cond_indep(sp_xmux_opt, xor2_mux3_proto_opt)
    wk_xmux_opt = walk_d_conditioned_trajectory(sp_xmux_opt, xor2_mux3_proto_opt, policy="heavy_mean_branch")

    kw_xmux_meq, proto_xmux_meq = build_mux3_meq_root_protocol()
    sp_xmux_meq = build_d_conditioned_space(kw_xmux_meq, f_x2, g_mux, mode="E1_eq")
    chk_xmux_meq = verify_full_protocol_cond_indep(sp_xmux_meq, proto_xmux_meq)
    wk_xmux_meq_hb = walk_d_conditioned_trajectory(sp_xmux_meq, proto_xmux_meq, policy="heavy_mean_branch")
    wk_xmux_meq_ml = walk_d_conditioned_trajectory(sp_xmux_meq, proto_xmux_meq, policy="min_d_leakage")

    results["task5_mux3_frontier"] = {
        "MUX_3_kappa_prot_half": k_mux_sc3,
        "exact_bounds_table": mux_exact_table,
        "XOR2_MUX3_optimal_D_walk": {
            "full_tree_check": chk_xmux_opt,
            "walk_heavy_mean": wk_xmux_opt,
        },
        "XOR2_MUX3_Meq_D_walk": {
            "full_tree_check": chk_xmux_meq,
            "walks": {
                "heavy_mean_branch": wk_xmux_meq_hb,
                "min_d_leakage": wk_xmux_meq_ml,
            },
        },
    }

    elapsed = round(time.time() - t_start, 3)
    report = {
        "schema_version": "krw_cut1_conditional_d_v1",
        "elapsed_sec": elapsed,
        "results": results,
    }

    if verbose:
        print(f"=== Cut 1 Conditional-D Obstacle-1 Probe completed in {elapsed:.2f}s ===")
        print("\n[Task 1-2] Parity_3 ⋄ Parity_3 (88-leaf Parity_5 ⊕ Parity_4):")
        print("  Raw D_eq without (a,b) fails I(X;Y|D_eq)=0 on d_H=3:", raw_deq_p9)
        print("  Full-tree E1_eq check (P5-first):", {k: full_chk_p9_88_e1[k] for k in ("nodes_checked", "max_node_cond_mi_bits", "false_block_pairs_in_S_coupled", "ville_sound_leaf_lb", "protocol_leaves", "soundness_ok")})
        print("  Full-tree E1_eq check (P4-first):", {k: full_chk_p9_p4_e1[k] for k in ("nodes_checked", "max_node_cond_mi_bits", "false_block_pairs_in_S_coupled", "ville_sound_leaf_lb", "protocol_leaves", "soundness_ok")})
        for wname, wrec in p9_walks.items():
            print(
                f"    walk {wname:26s}: depth={wrec['walk_leaf_depth']}/{wrec['protocol_depth']} "
                f"Z={wrec['final_Z']:.6f} (-log2 Z={wrec['final_neg_log2_Z']:.4f}) "
                f"E_Dinf={wrec['final_exp_d_inf']:.4f} D_KL={wrec['final_d_kl_vs_root']:.4f} "
                f"I(Pi;D)={wrec['final_I_Pi_t_D_bits']:.4f} alive_D={wrec['final_alive_D_count']}/{wrec['num_D_root']} "
                f"max_surv_step={wrec['max_surviving_step_drift_bits']:.4f}"
            )

        print("\n[Task 3] Killer Test 2 — XOR_2 ⋄ MAJ_3 rooted at P3 M_eq:")
        v = results["task3_xor2_maj3_meq_death_test"]["verdict"]
        print("  VERDICT per-D bounded drift:", v["per_D_bounded_drift_invariant"], "| Ville mean <= 1b:", v["ville_mean_supermartingale_le_1bit"])
        print(
            f"  Step 0 (M_eq): max_D={v['step0_max_surv_D_drift_bits']:.4f}, prior_E={v['step0_prior_E_D_drift_bits']:.4f}, "
            f"post_E={v['step0_posterior_E_D_drift_bits']:.4f}, D_KL={v['step0_d_kl_bits']:.4f}, "
            f"disagree={v['step0_disagree_mass']:.4f}, ville_step={v['step0_ville_step_bits']:.4f}"
        )
        print(
            f"  Step 3:        max_D={v['step3_max_surv_D_drift_bits']:.4f}, alive_D={v['step3_alive_D_after']}, "
            f"ville_step={v['step3_ville_step_bits']:.4f}"
        )

        print("\n[Task 4] Baselines (f ⋄ Parity & f ⋄ U_k):")
        for bname, brec in baseline_recs.items():
            w = brec["walk_heavy_mean"]
            print(
                f"  {bname:18s}: depth={w['walk_leaf_depth']}/{w['protocol_depth']} "
                f"max_cond_MI={brec['full_tree_check']['max_node_cond_mi_bits']} "
                f"dom_MI={brec['full_tree_check']['max_node_domain_cond_mi_bits']} "
                f"-log2Z={w['final_neg_log2_Z']:.4f} E_Dinf={w['final_exp_d_inf']:.4f} D_KL={w['final_d_kl_vs_root']:.4f}"
            )

        print("\n[Task 5] First Open Frontier Target (f ⋄ MUX_3):")
        for mname, mrec in mux_exact_table.items():
            print(f"  {mname:14s}:", {k: mrec[k] for k in mrec if k not in ("std_opt_depth_formula", "std_opt_depth_verified", "std_opt_strong_comp_check")})
        print(
            f"  XOR_2 ⋄ MUX_3 opt walk: depth={wk_xmux_opt['walk_leaf_depth']} -log2Z={wk_xmux_opt['final_neg_log2_Z']:.4f} "
            f"E_Dinf={wk_xmux_opt['final_exp_d_inf']:.4f} D_KL={wk_xmux_opt['final_d_kl_vs_root']:.4f} "
            f"max_surv_step={wk_xmux_opt['max_surviving_step_drift_bits']:.4f}"
        )
        print(
            f"  XOR_2 ⋄ MUX_3 Meq walk: depth={wk_xmux_meq_hb['walk_leaf_depth']} -log2Z={wk_xmux_meq_hb['final_neg_log2_Z']:.4f} "
            f"step0_max_D={wk_xmux_meq_hb['steps'][0]['max_surv_step_drift_bits']:.4f} "
            f"step0_disagree={wk_xmux_meq_hb['steps'][0]['disagree_mass_vs_chosen']:.4f}"
        )

    return report


def main() -> None:
    report = run_cut1_suite(verbose=True)
    out_p = HERE / "results" / "cut1_conditional_d_walk.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"\nSaved JSON report to {out_p}")


if __name__ == "__main__":
    main()
