#!/usr/bin/env python3
"""KRW3 Wall 5B Lab: Obstruction to Cover-Subadditive, Pairwise Fiber-Local, and Geometric
KW Leaf Potentials — and the Arity-3 / OGP1 Gluing Barrier.

Pure Python stdlib, `python3 -B -O -W error` safe (zero bare `assert`s; explicit `require()`).
Deterministic byte-for-byte JSON output (no timestamps or machine-home path literals).
Reads landed `experiments/krw-frontier-lab/`, `experiments/krw2-o1st-lab/`, and
`experiments/narrow-gates-lab/` strictly read-only under `EXACT_LEAN=0`.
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

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    KWGame,
    KWProtocolNode,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_function,
    make_kw_function_game,
    solve_exact_demorgan_leaves,
)
from deficit_atlas import build_optimal_parity_formula, verify_formula_on_function  # noqa: E402
from pb_trajectory import CompCtx, children, enumerate_leaves, iter_indices  # noqa: E402
import instances as krw2_inst  # noqa: E402
import adversary_bracket as adv_br  # noqa: E402
from gate_a_recursive_lambda_spec_lab import (  # noqa: E402
    InnerLeavesOracle,
    build_edge_weight_matrix,
    build_outer_index,
    eval_lambda_alpha,
    spectral_norm,
)
from gate_b1_mean_width_geometry_lab import (  # noqa: E402
    exact_mean_width_3d_polytope,
    mean_width_2d,
)


def require(cond: bool, msg: str) -> None:
    """Runtime check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# High-gamma_2 Outer Functions & Fresh Adversarial Protocol Synthesizers
# ---------------------------------------------------------------------------

def make_hex_fn(name: str, n: int, hex_tt: int) -> BooleanFunction:
    return make_function(name, n, lambda x: (hex_tt >> x) & 1)


def build_outer_zoo() -> Dict[str, Tuple[BooleanFunction, DeMorganFormula]]:
    """Build outer functions (0x1bd8, 0x177e, Mod3_4, MUX_3, Parity_2/3/4, MAJ_3, AND_2, IP_4)
    with exact DP-certified minimal De Morgan leaf formulas."""
    p2 = make_function("Parity_2", 2, lambda x: bin(x).count("1") & 1)
    p3 = make_function("Parity_3", 3, lambda x: bin(x).count("1") & 1)
    p4 = make_function("Parity_4", 4, lambda x: bin(x).count("1") & 1)
    and2 = make_function("AND_2", 2, lambda x: 1 if x == 3 else 0)
    mux3 = make_function("MUX_3", 3, lambda x: ((x >> 2) & 1) if (x & 1) else ((x >> 1) & 1))
    maj3 = make_function("MAJ_3", 3, lambda x: 1 if bin(x).count("1") >= 2 else 0)
    mod3_4 = make_function("Mod3_4", 4, lambda x: 1 if (bin(x).count("1") % 3 == 0) else 0)
    f_1bd8 = make_hex_fn("NPN_0x1bd8", 4, 0x1BD8)
    f_177e = make_hex_fn("NPN_0x177e", 4, 0x177E)
    ip4 = make_function("IP_4", 4, lambda x: ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)))

    f_p2 = build_optimal_parity_formula([0, 1])
    f_p3 = build_optimal_parity_formula([0, 1, 2])
    f_p4 = build_optimal_parity_formula([0, 1, 2, 3])
    f_and2 = krw2_inst.f_and(krw2_inst.lit(0), krw2_inst.lit(1))
    f_mux3 = krw2_inst.f_or(
        krw2_inst.f_and(krw2_inst.lit(0, True), krw2_inst.lit(1)),
        krw2_inst.f_and(krw2_inst.lit(0), krw2_inst.lit(2)),
    )
    f_maj3 = krw2_inst.inner_formula("MAJ_3", maj3)
    f_ip4 = krw2_inst.f_xor(
        krw2_inst.f_and(krw2_inst.lit(0), krw2_inst.lit(1)),
        krw2_inst.f_and(krw2_inst.lit(2), krw2_inst.lit(3)),
    )

    def _exact_form(fn: BooleanFunction, cap: int) -> DeMorganFormula:
        res = solve_exact_demorgan_leaves(fn, max_leaves=cap)
        require(res.get("formula") is not None, f"Exact formula search failed for {fn.name} (cap={cap})")
        fm = res["formula"]
        verify_formula_on_function(fm, fn)
        return fm

    f_1bd8_fm = _exact_form(f_1bd8, 12)
    f_177e_fm = _exact_form(f_177e, 14)
    # Certify exact L(Mod3_4) == 16 via exact bottom-up De Morgan leaf DP (not upper bound only)
    f_mod3_4 = _exact_form(mod3_4, 16)
    require(f_mod3_4.leaves() == 16, f"Expected exact L(Mod3_4) == 16, got {f_mod3_4.leaves()}")

    zoo = {
        "Parity_2": (p2, f_p2),
        "Parity_3": (p3, f_p3),
        "Parity_4": (p4, f_p4),
        "AND_2": (and2, f_and2),
        "MUX_3": (mux3, f_mux3),
        "MAJ_3": (maj3, f_maj3),
        "Mod3_4": (mod3_4, f_mod3_4),
        "NPN_0x1bd8": (f_1bd8, f_1bd8_fm),
        "NPN_0x177e": (f_177e, f_177e_fm),
        "IP_4": (ip4, f_ip4),
    }
    for _, (fn, fm) in zoo.items():
        verify_formula_on_function(fm, fn)
    return zoo


def synthesize_crossblock_anisotropic_protocol(
    game: KWGame,
    base_formula: DeMorganFormula,
    g: BooleanFunction,
    blk_outer: int = 0,
    blk_inner: int = 1,
    inner_bit: int = 0,
) -> KWProtocolNode:
    """Synthesize a 2-step adversarial KW protocol (Alice then Bob) using the cross-block
    routing predicate:
        S(X) = g(X^(blk_outer)) ^ X^(blk_inner)_{inner_bit},
        T(Y) = g(Y^(blk_outer)) ^ Y^(blk_inner)_{inner_bit}.

    Proved S_c-slice routing (Theorem W5B-2c):
      - Direction `blk_outer`: S_c fixes block `blk_inner`, forcing S(X) != T(Y) (mismatched branches).
      - Directions i not in {blk_outer, blk_inner}: S_c fixes both blocks, forcing S(X) == T(Y) (matched).
      - Direction `blk_inner`: S_c fixes block `blk_outer`, so S(X) == T(Y) iff X^(blk_inner)_{inner_bit} == Y^(blk_inner)_{inner_bit}.
    """
    aw, bw = game.alice_words, game.bob_words
    require(aw is not None and bw is not None, "game lacks words")
    k = g.n
    bmask = (1 << k) - 1
    g_tt = g.tt
    pos_in = blk_inner * k + inner_bit

    def pred(word: int) -> int:
        g_val = g_tt[(word >> (blk_outer * k)) & bmask]
        b_val = (word >> pos_in) & 1
        return g_val ^ b_val

    a0 = a1 = 0
    for ai, x in enumerate(aw):
        if pred(x) == 0:
            a0 |= 1 << ai
        else:
            a1 |= 1 << ai
    b0 = b1 = 0
    for bi, y in enumerate(bw):
        if pred(y) == 0:
            b0 |= 1 << bi
        else:
            b1 |= 1 << bi
    require(a0 != 0 and a1 != 0 and b0 != 0 and b1 != 0, "Degenerate 2-step anisotropic split")

    def bob_split(am: int) -> KWProtocolNode:
        return KWProtocolNode(
            kind="bob",
            zero_mask=b0,
            one_mask=b1,
            left=formula_to_kw_protocol(base_formula, game, am, b0),
            right=formula_to_kw_protocol(base_formula, game, am, b1),
        )

    proto = KWProtocolNode(
        kind="alice",
        zero_mask=a0,
        one_mask=a1,
        left=bob_split(a0),
        right=bob_split(a1),
    )
    ver = game.verify_protocol(proto)
    require(ver["valid"], "Synthesized 2-step anisotropic protocol failed verification")
    return proto


def build_krw3_protocol_suite(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction, str]]:
    """Build 2-layer high-gamma_2 compositions + 3-layer compositions (evaluated as (f<>g)<>h)
    plus leaf-optimal cross-block killers and 2-step anisotropic adversarial protocols."""
    instances: List[Tuple[str, KWGame, KWProtocolNode, BooleanFunction, BooleanFunction, str]] = []

    p3_fn, p3_fm = zoo["Parity_3"]
    p2_fn, p2_fm = zoo["Parity_2"]
    and2_fn, and2_fm = zoo["AND_2"]

    # 1. Classic 88-leaf killer & canonical Parity_3 <> Parity_3
    p3p3 = compose_functions(p3_fn, p3_fn)
    g_p3p3 = make_kw_function_game(p3p3)
    can_p3p3 = compose_formulas(p3_fm, p3_fm, 3)
    verify_formula_on_function(can_p3p3, p3p3)
    p9_88 = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9_88, p3p3)
    instances.append(("Parity_3<>Parity_3/canonical_100leaf", g_p3p3, formula_to_kw_protocol(can_p3p3, g_p3p3), p3_fn, p3_fn, "2layer"))
    instances.append(("Parity_3<>Parity_3/88leaf_P5xP4", g_p3p3, formula_to_kw_protocol(p9_88, g_p3p3), p3_fn, p3_fn, "2layer_killer"))

    # 2. High-gamma_2 outer/inner compositions (canonical + 2-step anisotropic adversarial tree)
    two_layer_specs = [
        ("NPN_0x1bd8", "Parity_2", (0, 1, 0)),
        ("NPN_0x177e", "Parity_2", (0, 1, 0)),
        ("Mod3_4", "Parity_2", (0, 1, 0)),
        ("MUX_3", "Parity_3", (0, 1, 0)),
        ("Parity_2", "NPN_0x1bd8", (0, 1, 0)),
        ("Parity_2", "NPN_0x177e", (0, 1, 0)),
    ]
    for fname, gname, (bo, bi, ib) in two_layer_specs:
        f_fn, f_fm = zoo[fname]
        g_fn, g_fm = zoo[gname]
        comp = compose_functions(f_fn, g_fn)
        game = make_kw_function_game(comp)
        can = compose_formulas(f_fm, g_fm, g_fn.n)
        verify_formula_on_function(can, comp)
        proto_can = formula_to_kw_protocol(can, game)
        require(game.verify_protocol(proto_can)["valid"], f"Invalid canonical {fname}<>{gname}")
        instances.append((f"{fname}<>{gname}/canonical", game, proto_can, f_fn, g_fn, "2layer_high_gamma2"))
        proto_adv = synthesize_crossblock_anisotropic_protocol(game, can, g_fn, bo, bi, ib)
        instances.append((f"{fname}<>{gname}/adv_2step_aniso", game, proto_adv, f_fn, g_fn, "2layer_adv_aniso"))

    # 3. 3-layer compositions f <> g <> h evaluated at the outer-2 / inner-1 cut (f <> g) <> h (m=4, k=2, N=8)
    # 3a. Parity_2 <> Parity_2 <> Parity_2 (= Parity_8): canonical 64-leaf AND LEAF-OPTIMAL 64-leaf cross-block!
    p4_outer = compose_functions(p2_fn, p2_fn, name="Parity_2<>Parity_2")
    p8_comp = compose_functions(p4_outer, p2_fn, name="Parity_2<>Parity_2<>Parity_2")
    g_p8 = make_kw_function_game(p8_comp)
    can_p8 = compose_formulas(compose_formulas(p2_fm, p2_fm, 2), p2_fm, 2)
    verify_formula_on_function(can_p8, p8_comp)
    require(can_p8.leaves() == 64, "Expected 64 leaves for canonical Parity_2<>Parity_2<>Parity_2")
    cb_p8 = krw2_inst.f_xor(
        build_optimal_parity_formula([0, 1, 2, 4]),
        build_optimal_parity_formula([3, 5, 6, 7]),
    )
    verify_formula_on_function(cb_p8, p8_comp)
    require(cb_p8.leaves() == 64, f"Expected optimal 64 leaves for cross-block Parity_8, got {cb_p8.leaves()}")
    instances.append((
        "3L_Parity2<>Parity2<>Parity2/canonical_64leaf",
        g_p8, formula_to_kw_protocol(can_p8, g_p8), p4_outer, p2_fn, "3layer",
    ))
    instances.append((
        "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal",
        g_p8, formula_to_kw_protocol(cb_p8, g_p8), p4_outer, p2_fn, "3layer_adv_optimal",
    ))

    # 3b. XOR_2 <> AND_2 <> XOR_2 (= IP_4 <> Parity_2), AND_2 <> XOR_2 <> XOR_2, XOR_2 <> XOR_2 <> AND_2
    three_layer_specs = [
        ("3L_XOR2<>AND2<>XOR2", p2_fn, p2_fm, and2_fn, and2_fm, p2_fn, p2_fm, (0, 1, 0)),
        ("3L_AND2<>XOR2<>XOR2", and2_fn, and2_fm, p2_fn, p2_fm, p2_fn, p2_fm, (0, 1, 0)),
        ("3L_XOR2<>XOR2<>AND2", p2_fn, p2_fm, p2_fn, p2_fm, and2_fn, and2_fm, (0, 1, 0)),
    ]
    for label, f1, fm1, f2, fm2, f3, fm3, (bo, bi, ib) in three_layer_specs:
        outer12 = compose_functions(f1, f2, name=f"{f1.name}<>{f2.name}")
        outer12_fm = compose_formulas(fm1, fm2, f2.n)
        comp3 = compose_functions(outer12, f3, name=label)
        game3 = make_kw_function_game(comp3)
        can3 = compose_formulas(outer12_fm, fm3, f3.n)
        verify_formula_on_function(can3, comp3)
        proto_can3 = formula_to_kw_protocol(can3, game3)
        require(game3.verify_protocol(proto_can3)["valid"], f"Invalid 3L canonical {label}")
        instances.append((f"{label}/canonical", game3, proto_can3, outer12, f3, "3layer"))
        proto_adv3 = synthesize_crossblock_anisotropic_protocol(game3, can3, f3, bo, bi, ib)
        instances.append((f"{label}/adv_2step_aniso", game3, proto_adv3, outer12, f3, "3layer_adv_aniso"))

    return instances


# ---------------------------------------------------------------------------
# Suite 1 & 2: Audit of ||W_R^(alpha)||_2^{1/alpha} (W5B-1 & W5B-2)
# ---------------------------------------------------------------------------

def audit_power_leaf_subadditivity(
    name: str,
    game: KWGame,
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
    oracle_cache: Dict[str, InnerLeavesOracle],
    tag: str,
) -> Dict[str, Any]:
    """Audit 1-step leaf-potential subadditivity Phi^(alpha)(R) <= Phi^(alpha)(R_0) + Phi^(alpha)(R_1)
    where Phi^(alpha)(R) = ||W_R^(alpha)||_2^{1/alpha} (floating-point Jacobi tol 1e-12;
    violation threshold 1e-6)."""
    ctx = CompCtx(game, f, g)
    ones_f, zeros_f = build_outer_index(ctx)
    oracle = oracle_cache.setdefault(g.name, InnerLeavesOracle(g))
    root_am = (1 << len(ctx.aw)) - 1
    root_bm = (1 << len(ctx.bw)) - 1

    alphas = (1.0, 0.5, 1.0 / 3.0)
    leaf_subadd_viol = {a: 0 for a in alphas}
    max_leaf_excess = {a: 0.0 for a in alphas}
    worst_node_witness: Dict[float, Optional[Dict[str, Any]]] = {a: None for a in alphas}
    val_cache: Dict[Tuple[int, int, int], Dict[float, float]] = {}

    def walk(node: KWProtocolNode, am: int, bm: int, depth: int) -> None:
        key = (id(node), am, bm)
        if key in val_cache:
            return
        w_mat = build_edge_weight_matrix(ctx, oracle, ones_f, zeros_f, am, bm)
        vals = {a: eval_lambda_alpha(w_mat, a)[0] for a in alphas}
        val_cache[key] = vals
        if node.kind == "leaf":
            return
        ch = children(node, am, bm)
        (c0, am0, bm0), (c1, am1, bm1) = ch[0], ch[1]
        walk(c0, am0, bm0, depth + 1)
        walk(c1, am1, bm1, depth + 1)
        v0 = val_cache[(id(c0), am0, bm0)]
        v1 = val_cache[(id(c1), am1, bm1)]
        for a in alphas:
            excess = vals[a] - (v0[a] + v1[a])
            if excess > 1e-6:
                leaf_subadd_viol[a] += 1
                if excess > max_leaf_excess[a]:
                    max_leaf_excess[a] = excess
                    worst_node_witness[a] = {
                        "depth": depth,
                        "speaker": node.kind,
                        "parent_val": round(vals[a], 6),
                        "child0_val": round(v0[a], 6),
                        "child1_val": round(v1[a], 6),
                        "excess": round(excess, 6),
                    }

    walk(proto, root_am, root_bm, 0)
    root_vals = val_cache[(id(proto), root_am, root_bm)]

    m_mat = [[1.0 if bin(a ^ b).count("1") == 1 else 0.0 for b in zeros_f] for a in ones_f]
    mf_norm = spectral_norm(m_mat)
    lg_exact = oracle.leaves(oracle.ones_full, oracle.zeros_full)
    m_lin_ceil = ctx.m * lg_exact
    m_sq_ceil = (ctx.m ** 2) * lg_exact

    require(leaf_subadd_viol[1.0] == 0, f"W5B-1 / Gate A Theorem A.1 alpha=1 violated on {name}")
    require(root_vals[1.0] <= m_lin_ceil + 1e-6, f"Degree ceiling m*L(g) violated on {name}")
    require(root_vals[1.0] <= proto.leaves() + 1e-6, f"Lambda_lin exceeded true leaves on {name}")
    require(root_vals[0.5] <= m_sq_ceil + 1e-6, f"Degree ceiling m^2*L(g) violated on {name}")

    return {
        "instance": name,
        "tag": tag,
        "m": ctx.m,
        "k": ctx.k,
        "N": ctx.N,
        "true_leaves": proto.leaves(),
        "L_g": lg_exact,
        "M_f_norm": round(mf_norm, 6),
        "m_times_Lg": m_lin_ceil,
        "m_sq_times_Lg": m_sq_ceil,
        "alpha_1": {
            "root_val": round(root_vals[1.0], 6),
            "leaf_subadd_violations": leaf_subadd_viol[1.0],
            "max_excess": round(max_leaf_excess[1.0], 6),
            "sound_root_le_leaves": root_vals[1.0] <= proto.leaves() + 1e-6,
        },
        "alpha_half": {
            "root_val": round(root_vals[0.5], 6),
            "leaf_subadd_violations": leaf_subadd_viol[0.5],
            "max_excess": round(max_leaf_excess[0.5], 6),
            "sound_root_le_leaves": root_vals[0.5] <= proto.leaves() + 1e-6,
            "worst_violation": worst_node_witness[0.5],
        },
        "alpha_third": {
            "root_val": round(root_vals[1.0 / 3.0], 6),
            "leaf_subadd_violations": leaf_subadd_viol[1.0 / 3.0],
            "max_excess": round(max_leaf_excess[1.0 / 3.0], 6),
            "sound_root_le_leaves": root_vals[1.0 / 3.0] <= proto.leaves() + 1e-6,
            "worst_violation": worst_node_witness[1.0 / 3.0],
        },
    }


def verify_anisotropic_2x2_gram_deficiency() -> Dict[str, Any]:
    """Verify the abstract 2x2 nonnegative matrix witness for Theorem W5B-2c, plus the
    pure-outer alpha=1/3 failure on XOR_2 <> g (Theorem W5B-2b)."""
    s10 = math.sqrt(10.0)
    s5 = math.sqrt(5.0)
    w_r = [[s10, s10], [s10, s10]]
    w_0 = [[s5, s10], [0.0, s5]]
    w_1 = [[s5, 0.0], [s10, s5]]

    for i in range(2):
        for j in range(2):
            lhs = w_0[i][j] ** 2 + w_1[i][j] ** 2
            rhs = w_r[i][j] ** 2
            require(abs(lhs - rhs) < 1e-12, "Abstract 2x2 entrywise square conservation failed")

    nr_sq = spectral_norm(w_r) ** 2
    n0_sq = spectral_norm(w_0) ** 2
    n1_sq = spectral_norm(w_1) ** 2
    exact_sum = 20.0 + 10.0 * math.sqrt(3.0)
    require(abs(nr_sq - 40.0) < 1e-10, f"Expected ||W_R||_2^2 = 40, got {nr_sq}")
    require(abs((n0_sq + n1_sq) - exact_sum) < 1e-10, f"Expected 20+10*sqrt(3), got {n0_sq + n1_sq}")
    require(n0_sq + n1_sq < nr_sq - 2.6, "Expected strict Gram deficiency")

    # Pure-outer exponent impossibility for alpha = 1/3 on XOR_2 <> g (L(g)=10)
    a3 = 1.0 / 3.0
    w_xor_r = [[10.0 ** a3, 10.0 ** a3], [10.0 ** a3, 10.0 ** a3]]
    w_xor_0 = [[10.0 ** a3, 10.0 ** a3], [0.0, 0.0]]
    w_xor_1 = [[0.0, 0.0], [10.0 ** a3, 10.0 ** a3]]
    p_r = spectral_norm(w_xor_r) ** 3.0
    p_0 = spectral_norm(w_xor_0) ** 3.0
    p_1 = spectral_norm(w_xor_1) ** 3.0
    require(abs(p_r - 80.0) < 1e-9, "Expected XOR_2 alpha=1/3 root = 8*L(g) = 80")
    require(abs((p_0 + p_1) - 40.0 * math.sqrt(2.0)) < 1e-9, "Expected child sum = 4*sqrt(2)*L(g)")

    return {
        "abstract_2x2_alpha_half": {
            "parent_norm_sq": round(nr_sq, 8),
            "child0_norm_sq": round(n0_sq, 8),
            "child1_norm_sq": round(n1_sq, 8),
            "children_sum": round(n0_sq + n1_sq, 8),
            "exact_closed_form": "20 + 10*sqrt(3)",
            "deficit": round(nr_sq - (n0_sq + n1_sq), 8),
        },
        "pure_outer_xor2_alpha_third": {
            "parent_val": round(p_r, 8),
            "children_sum": round(p_0 + p_1, 8),
            "exact_ratio": round(p_r / (p_0 + p_1), 8),
            "theoretical_ratio_sqrt2": round(math.sqrt(2.0), 8),
        },
    }


# ---------------------------------------------------------------------------
# Suite 3: Generalized L^{q*} -> L^q Adversary Adv_q(h)^q (Theorem W5B-3)
# ---------------------------------------------------------------------------

def approx_norm_qstar_to_q(
    mat: Sequence[Sequence[float]],
    rows: Sequence[int],
    cols: Sequence[int],
    q: float,
) -> Tuple[float, List[float], List[float]]:
    """Heuristic lower-bound approximation of ||M[rows, cols]||_{q* -> q} for nonnegative M
    via 30-iteration multi-start alternating power method (uniform + every row/col basis corner)."""
    if not rows or not cols:
        return 0.0, [], []
    qs = q / (q - 1.0)
    nr, nc = len(rows), len(cols)
    best_val = 0.0
    best_x: List[float] = [0.0] * nr
    best_y: List[float] = [0.0] * nc

    starts: List[Tuple[str, List[float]]] = [("col", [1.0 / (nc ** (1.0 / qs))] * nc)]
    for j in range(nc):
        v = [0.0] * nc
        v[j] = 1.0
        starts.append(("col", v))
    for i in range(nr):
        v = [0.0] * nr
        v[i] = 1.0
        starts.append(("row", v))

    for kind, init in starts:
        if kind == "col":
            y = init
            x = [0.0] * nr
            val = 0.0
            for _ in range(30):
                u = [sum(mat[rows[i]][cols[j]] * y[j] for j in range(nc)) for i in range(nr)]
                un = sum(v ** q for v in u) ** (1.0 / q)
                if un <= 1e-15:
                    val = 0.0
                    break
                x = [(v / un) ** (q - 1.0) for v in u]
                w = [sum(mat[rows[i]][cols[j]] * x[i] for i in range(nr)) for j in range(nc)]
                wn = sum(v ** q for v in w) ** (1.0 / q)
                if wn <= 1e-15:
                    val = 0.0
                    break
                y = [(v / wn) ** (q - 1.0) for v in w]
                if abs(wn - val) < 1e-10:
                    val = wn
                    break
                val = wn
            if val > best_val:
                best_val, best_x, best_y = val, x, y
        else:
            x = init
            y = [0.0] * nc
            val = 0.0
            for _ in range(30):
                w = [sum(mat[rows[i]][cols[j]] * x[i] for i in range(nr)) for j in range(nc)]
                wn = sum(v ** q for v in w) ** (1.0 / q)
                if wn <= 1e-15:
                    val = 0.0
                    break
                y = [(v / wn) ** (q - 1.0) for v in w]
                u = [sum(mat[rows[i]][cols[j]] * y[j] for j in range(nc)) for i in range(nr)]
                un = sum(v ** q for v in u) ** (1.0 / q)
                if un <= 1e-15:
                    val = 0.0
                    break
                x = [(v / un) ** (q - 1.0) for v in u]
                if abs(un - val) < 1e-10:
                    val = un
                    break
                val = un
            if val > best_val:
                best_val, best_x, best_y = val, x, y
    return best_val, best_x, best_y


def verify_adv_q_suite(zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]]) -> Dict[str, Any]:
    """Numerical sanity suite for Theorem W5B-3:
      - Sanity check of proved 1-step subadditivity (W5B-3(1)) on Hamming-1 M across canonical protocols.
      - Heuristic lower-bound search for Adv_q(h)^q across q in {2.0, 2.5, 3.0, 4.0}.
      - Mixed-norm Riesz-Thorin check (W5B-3(3)) on BOTH Hamming-1 M and a dense random nonnegative M.
    """
    targets = ["Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"]
    rows_out: List[Dict[str, Any]] = []

    for fname in targets:
        fn, fm = zoo[fname]
        game = make_kw_function_game(fn)
        proto = formula_to_kw_protocol(fm, game)
        A, B = fn.ones, fn.zeros
        na, nb = len(A), len(B)
        all_r, all_c = list(range(na)), list(range(nb))
        lits = []
        for i in range(fn.n):
            for c in (0, 1):
                ra = [ai for ai, a in enumerate(A) if ((a >> i) & 1) == c]
                rb = [bi for bi, b in enumerate(B) if ((b >> i) & 1) == (1 - c)]
                if ra and rb:
                    lits.append((ra, rb))

        br = adv_br.adversary_bracket(fn)
        adv2_lo = br["adv2_lower"]
        adv2_hi = br["adv2_upper"]

        m_h1 = [[1.0 if bin(a ^ b).count("1") == 1 else 0.0 for b in B] for a in A]
        rng_dense = random.Random(9001 + na * 31 + nb)
        m_dense = [[0.2 + 0.8 * rng_dense.random() for _ in B] for _ in A]

        q_results: Dict[str, Any] = {}
        for q in (2.0, 2.5, 3.0, 4.0):
            viol = 0

            def walk_subadd(nd: KWProtocolNode, am: int, bm: int) -> float:
                nonlocal viol
                r_list = list(iter_indices(am))
                c_list = list(iter_indices(bm))
                val = (approx_norm_qstar_to_q(m_h1, r_list, c_list, q)[0]) ** q
                if nd.kind == "leaf":
                    return val
                ch = children(nd, am, bm)
                v0 = walk_subadd(ch[0][0], ch[0][1], ch[0][2])
                v1 = walk_subadd(ch[1][0], ch[1][1], ch[1][2])
                if val > v0 + v1 + 1e-6:
                    viol += 1
                return val

            walk_subadd(proto, game.full_a_mask, game.full_b_mask)
            require(viol == 0, f"Theorem W5B-3(1) numerical sanity failed on {fname} q={q}")

            # Heuristic lower-bound search over M >= 0 (reports lower bounds only, never upper bounds!)
            best_q_pow = 0.0
            best_q_lin = 0.0
            rng = random.Random(2026 + int(q * 10))
            for init_k in range(3):
                if init_k == 0:
                    M = [[1.0 if bin(a ^ b).count("1") == 1 else 0.0 for b in B] for a in A]
                elif init_k == 1:
                    M = [[1.0 if bin(a ^ b).count("1") == 1 else 0.15 for b in B] for a in A]
                else:
                    M = [[0.2 + 0.8 * rng.random() for _ in B] for _ in A]
                n_steps = 1 if init_k == 0 else 24
                for step in range(n_steps):
                    nt, x, y = approx_norm_qstar_to_q(M, all_r, all_c, q)
                    wl, wra, wrb, wx, wy = 0.0, [], [], [], []
                    for ra, rb in lits:
                        nl, lx, ly = approx_norm_qstar_to_q(M, ra, rb, q)
                        if nl > wl:
                            wl, wra, wrb, wx, wy = nl, ra, rb, lx, ly
                    if wl > 1e-12:
                        ratio_lin = nt / wl
                        ratio_pow = ratio_lin ** q
                        if ratio_pow > best_q_pow:
                            best_q_pow = ratio_pow
                            best_q_lin = ratio_lin
                    lr = 0.28 / (1.0 + 0.1 * step)
                    for i in range(na):
                        for j in range(nb):
                            M[i][j] *= math.exp(lr * x[i] * y[j] / max(nt, 1e-9))
                    for ii, ri in enumerate(wra):
                        for jj, cj in enumerate(wrb):
                            M[ri][cj] *= math.exp(-lr * wx[ii] * wy[jj] / max(wl, 1e-9))
                    mx = max(max(row) for row in M)
                    if mx > 0.0:
                        M = [[v / mx for v in row] for row in M]

            require(best_q_lin <= math.sqrt(adv2_hi) + 1e-4, f"W5B-3(2) Adv_q > Adv_2 on {fname} q={q}")
            require(best_q_pow <= fm.leaves() + 1e-4, f"W5B-3(1) Adv_q^q > L(f) on {fname} q={q}")
            q_results[f"q_{q:.1f}"] = {
                "subadd_sanity_violations": viol,
                "best_found_adv_q_linear_lb": round(best_q_lin, 6),
                "best_found_adv_q_pow_q_lb": round(best_q_pow, 6),
            }

        # Check mixed-norm Riesz-Thorin (W5B-3(3)) at p=2 on BOTH Hamming-1 M and dense M
        rt_h1_lhs = approx_norm_qstar_to_q(m_h1, all_r, all_c, 4.0)[0] ** 4.0
        rt_h1_rhs = (fn.n ** 2) * (max(approx_norm_qstar_to_q(m_h1, ra, rb, 2.0)[0] for ra, rb in lits) ** 4.0)
        require(rt_h1_lhs <= rt_h1_rhs + 1e-8, f"Riesz-Thorin check failed on {fname} (H1)")

        rt_dense_lhs = approx_norm_qstar_to_q(m_dense, all_r, all_c, 4.0)[0] ** 4.0
        rt_dense_rhs = (fn.n ** 2) * (max(approx_norm_qstar_to_q(m_dense, ra, rb, 2.0)[0] for ra, rb in lits) ** 4.0)
        require(rt_dense_lhs <= rt_dense_rhs + 1e-8, f"Riesz-Thorin check failed on {fname} (dense)")

        rows_out.append({
            "function": fname,
            "n": fn.n,
            "exact_L": fm.leaves(),
            "khrap": round(khrapchenko_bound(fn)["bound"], 6),
            "adv2_sq_bracket": [round(adv2_lo, 6), round(adv2_hi, 6)],
            "riesz_thorin_mixed_p2": {
                "h1_lhs_norm_4_pow4": round(rt_h1_lhs, 6),
                "h1_rhs_n2_l2_pow4": round(rt_h1_rhs, 6),
                "dense_lhs_norm_4_pow4": round(rt_dense_lhs, 6),
                "dense_rhs_n2_l2_pow4": round(rt_dense_rhs, 6),
            },
            "by_q": q_results,
        })

    return {"functions": rows_out}


# ---------------------------------------------------------------------------
# Suite 4: NG1 B1 Geometric Capacity Obstruction (MeanWidth & W_1-Agree)
# ---------------------------------------------------------------------------

def deterministic_sphere_dirs(dim: int, count: int = 128, seed: int = 20261206) -> List[Tuple[float, ...]]:
    """Deterministic coordinate-symmetric unit-sphere quadrature directions in R^dim.

    Includes all `dim` cyclic shifts of each normalized Gaussian draw so the finite quadrature
    set preserves coordinate symmetry (making unanchored W(face)/W(cube) == (m-1)/m hold to 1e-10
    by construction, while measuring the non-trivial anchored face ratio < m/(m-1)).
    """
    rng = random.Random(seed + dim * 97)
    dirs: List[Tuple[float, ...]] = []
    for _ in range(count):
        vec = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        nrm = math.sqrt(sum(v * v for v in vec))
        require(nrm > 1e-12, "Zero Gaussian vector")
        u = tuple(v / nrm for v in vec)
        for shift in range(dim):
            dirs.append(u[shift:] + u[:shift])
    return dirs


def mean_width_quadrature(points: Sequence[Tuple[float, ...]], dirs: Sequence[Tuple[float, ...]]) -> float:
    """Quadrature mean width on fixed unit direction set D (pointwise support-function linearity
    preserves exact intersecting submodularity on D for every finite point set)."""
    if len(points) <= 1:
        return 0.0
    total = 0.0
    for u in dirs:
        lo = float("inf")
        hi = float("-inf")
        for p in points:
            dp = sum(ui * pi for ui, pi in zip(u, p))
            if dp < lo:
                lo = dp
            if dp > hi:
                hi = dp
        total += hi - lo
    return total / float(len(dirs))


def verify_geometric_capacity_obstruction(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5B-4 using exact 2D/3D NG1 B1 polytope evaluators, quadrature tree audits
    on f^{-1}(1), coordinate-symmetric hypercube sweep m=2..6, and leaf W_1 lower bounds."""
    p_000, p_111 = (0.0, 0.0, 0.0), (1.0, 1.0, 1.0)
    w_unanch_union = exact_mean_width_3d_polytope([p_000, p_111])
    w_unanch_sum = exact_mean_width_3d_polytope([p_000]) + exact_mean_width_3d_polytope([p_111])
    require(abs(w_unanch_union - math.sqrt(3.0) / 2.0) < 1e-12, "3D segment exact mean width mismatch")
    require(w_unanch_sum == 0.0 and w_unanch_union > 0.86, "Expected strict unanchored superadditivity")

    # Exact 3D polytope check via NG1 B1 exact_mean_width_3d_polytope (true mean widths, zero quadrature error)
    cube3 = [(float(x & 1), float((x >> 1) & 1), float((x >> 2) & 1)) for x in range(8)]
    face3 = [p for p in cube3 if p[0] == 1.0]
    w3_cube = exact_mean_width_3d_polytope(cube3)
    w3_face = exact_mean_width_3d_polytope(face3)
    w3_face_anchored = exact_mean_width_3d_polytope(face3 + [p_000])
    require(abs(w3_cube - 1.5) < 1e-12, "3D unit cube exact W != 1.5")
    require(abs(w3_face - 1.0) < 1e-12, "3D unit face exact W != 1.0")
    require(w3_face_anchored >= w3_face - 1e-12, "Anchoring cannot decrease mean width")
    require(w3_cube / w3_face_anchored <= 1.5 + 1e-12, "3D anchored half-cube ratio exceeded 3/2")

    # Exact 2D polygon check via NG1 B1 mean_width_2d
    sq2 = [(0.0, 0.0), (1.0, 0.0), (0.0, 1.0), (1.0, 1.0)]
    edge2 = [(1.0, 0.0), (1.0, 1.0)]
    w2_sq = mean_width_2d(sq2)
    w2_edge = mean_width_2d(edge2)
    w2_edge_anch = mean_width_2d(edge2 + [(0.0, 0.0)])
    require(abs(w2_sq / w2_edge - 2.0) < 1e-12, "2D square/edge exact ratio != 2.0")
    require(w2_sq / w2_edge_anch < 2.0, "2D anchored face ratio should be strictly < 2.0")

    # Protocol-tree audit on f^{-1}(1) for Parity_3, MUX_3, NPN_0x1bd8, NPN_0x177e, Mod3_4
    proto_audits: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, fm = zoo[fname]
        game = make_kw_function_game(fn)
        proto = formula_to_kw_protocol(fm, game)
        dirs = deterministic_sphere_dirs(fn.n, count=96)
        pts_a = [tuple(float((a >> j) & 1) for j in range(fn.n)) for a in fn.ones]
        anchor = tuple(0.0 for _ in range(fn.n))

        unanch_viol = 0
        anch_viol = 0
        max_unanch_excess = 0.0

        def walk_mw(nd: KWProtocolNode, am: int, bm: int) -> None:
            nonlocal unanch_viol, anch_viol, max_unanch_excess
            if nd.kind == "leaf":
                return
            ch = children(nd, am, bm)
            if nd.kind == "alice":
                pa = [pts_a[i] for i in iter_indices(am)]
                p0 = [pts_a[i] for i in iter_indices(ch[0][1])]
                p1 = [pts_a[i] for i in iter_indices(ch[1][1])]
                wu = mean_width_quadrature(pa, dirs)
                wu0 = mean_width_quadrature(p0, dirs)
                wu1 = mean_width_quadrature(p1, dirs)
                if wu > wu0 + wu1 + 1e-9:
                    unanch_viol += 1
                    max_unanch_excess = max(max_unanch_excess, wu - (wu0 + wu1))
                wa = mean_width_quadrature(pa + [anchor], dirs)
                wa0 = mean_width_quadrature(p0 + [anchor], dirs)
                wa1 = mean_width_quadrature(p1 + [anchor], dirs)
                if wa > wa0 + wa1 + 1e-9:
                    anch_viol += 1
            walk_mw(ch[0][0], ch[0][1], ch[0][2])
            walk_mw(ch[1][0], ch[1][1], ch[1][2])

        walk_mw(proto, game.full_a_mask, game.full_b_mask)
        require(anch_viol == 0, f"Anchored MeanWidth violated 1-step subadditivity on {fname}")
        require(unanch_viol > 0, f"Expected unanchored MeanWidth superadditivity violations on {fname}")

        root_wa = mean_width_quadrature(pts_a + [anchor], dirs)
        lit_was = []
        for i in range(fn.n):
            for c in (0, 1):
                sub = [pts_a[idx] for idx, a in enumerate(fn.ones) if ((a >> i) & 1) == c]
                if sub:
                    lit_was.append(mean_width_quadrature(sub + [anchor], dirs))
        ratio_to_max_lit = root_wa / max(lit_was)
        require(ratio_to_max_lit <= 2.0 * fn.n, "Anchored MeanWidth exceeded 2m cover bound")
        proto_audits.append({
            "function": fname,
            "m": fn.n,
            "unanchored_subadd_violations": unanch_viol,
            "unanchored_max_excess": round(max_unanch_excess, 6),
            "anchored_subadd_violations": anch_viol,
            "anchored_root_over_max_lit_on_f1": round(ratio_to_max_lit, 6),
        })

    # Quadrature hypercube sweep m = 2..6 (unanchored face ratio == m/(m-1) by symmetry construction;
    # anchored_ratio measures the non-trivial strict slack below m/(m-1) when adjoining 0^m)
    cube_sweep: List[Dict[str, Any]] = []
    for m in range(2, 7):
        dirs = deterministic_sphere_dirs(m, count=128)
        all_v = [tuple(float((x >> j) & 1) for j in range(m)) for x in range(1 << m)]
        face_v = [v for v in all_v if v[0] == 1.0]
        anchor = tuple(0.0 for _ in range(m))
        w_full = mean_width_quadrature(all_v, dirs)
        w_face = mean_width_quadrature(face_v, dirs)
        w_face_anch = mean_width_quadrature(face_v + [anchor], dirs)
        face_ratio = w_full / w_face
        ratio = w_full / w_face_anch
        theory_bound = m / float(m - 1)
        require(abs(face_ratio - theory_bound) < 1e-10, f"m={m}: face ratio {face_ratio} != {theory_bound}")
        require(ratio <= theory_bound + 1e-10, f"m={m}: anchored ratio {ratio} exceeded m/(m-1)={theory_bound}")
        cube_sweep.append({
            "m": m,
            "W_cube_quad": round(w_full, 6),
            "W_unanchored_halfcube_quad": round(w_face, 6),
            "W_anchored_halfcube_quad": round(w_face_anch, 6),
            "unanchored_face_ratio_by_symmetry": round(face_ratio, 8),
            "anchored_ratio_quad": round(ratio, 6),
            "exact_upper_m_over_m_minus_1": round(theory_bound, 8),
        })

    # 4c: Pairwise Hamming W_1 leaf lower bound audit on 88leaf_P5xP4 & NPN_0x1bd8<>Parity_2
    w1_checks: List[Dict[str, Any]] = []
    for label, fn_o, fn_i, form in [
        (
            "Parity_3<>Parity_3/88leaf_P5xP4",
            zoo["Parity_3"][0],
            zoo["Parity_3"][0],
            build_optimal_parity_formula(list(range(9))),
        ),
        (
            "NPN_0x1bd8<>Parity_2/canonical",
            zoo["NPN_0x1bd8"][0],
            zoo["Parity_2"][0],
            compose_formulas(zoo["NPN_0x1bd8"][1], zoo["Parity_2"][1], 2),
        ),
    ]:
        comp = compose_functions(fn_o, fn_i)
        game = make_kw_function_game(comp)
        proto = formula_to_kw_protocol(form, game)
        ctx = CompCtx(game, fn_o, fn_i)
        leaves = enumerate_leaves(game, proto)
        min_leaf_w1 = float("inf")
        checked_leaves = 0
        for am, bm, oi in leaves:
            na_l, nb_l = am.bit_count(), bm.bit_count()
            l1_lb = 0.0
            for t in range(ctx.N):
                ea = sum((ctx.aw[ai] >> t) & 1 for ai in iter_indices(am)) / float(na_l)
                eb = sum((ctx.bw[bi] >> t) & 1 for bi in iter_indices(bm)) / float(nb_l)
                l1_lb += abs(ea - eb)
            min_leaf_w1 = min(min_leaf_w1, l1_lb)
            checked_leaves += 1
        require(min_leaf_w1 >= 1.0 - 1e-12, f"Expected leaf W_1 >= 1.0 on {label}")
        w1_checks.append({
            "instance": label,
            "leaves_checked": checked_leaves,
            "min_leaf_hamming_w1_lower_bound": round(min_leaf_w1, 6),
        })

    return {
        "exact_3d_unanchored_segment_superadd": {
            "W_union": round(w_unanch_union, 8),
            "W_sum": round(w_unanch_sum, 8),
            "exact_value": "sqrt(3)/2",
        },
        "exact_2d_3d_literal_halfcube_collapse": {
            "2d_square_over_edge": round(w2_sq / w2_edge, 8),
            "2d_square_over_anchored_edge": round(w2_sq / w2_edge_anch, 8),
            "3d_cube_over_face": round(w3_cube / w3_face, 8),
            "3d_cube_over_anchored_face": round(w3_cube / w3_face_anchored, 8),
        },
        "protocol_tree_audits_on_f1": proto_audits,
        "hypercube_dimension_sweep_quad": cube_sweep,
        "w1_agree_leaf_nonvanishing": w1_checks,
    }


# ---------------------------------------------------------------------------
# Suite 5: Hypergraph Tuple Arity Straddling Law & Parity-System 3-Cycle
# ---------------------------------------------------------------------------

def verify_arity_and_ogp1_holonomy(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5B-5:
      5a: Exact straddling ordered-tuple counts on (s, t)-body hypergraphs A_h^s x B_h^t
          under the most balanced Alice split in each canonical protocol (choosing the Alice node
          maximizing |A| and then min(|A_0|, |A_1|) to avoid degenerate single-column splits).
      5b: Exact 3-cycle F2 parity-system contradiction (all 6 proper nonempty subsets of the
          3-cycle glue; full 3-cycle has 0/8 global sections and max satisfaction 2/3).
      5c: Distinct unordered-pair 3-body literal-uncoverable census on A_h x A_h x B_h vs 2-body A_h x B_h.
    """
    straddling_rows: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, fm = zoo[fname]
        game = make_kw_function_game(fn)
        proto = formula_to_kw_protocol(fm, game)

        # Find the top-most (largest |A|*|B|) non-trivial Alice split in proto
        best_split: Optional[Tuple[int, int, int]] = None  # (n0, n1, nb)

        def scan_alice(nd: KWProtocolNode, am: int, bm: int) -> None:
            nonlocal best_split
            if nd.kind == "leaf":
                return
            if nd.kind == "alice":
                n0 = (am & nd.zero_mask).bit_count()
                n1 = (am & nd.one_mask).bit_count()
                nb_cur = bm.bit_count()
                if n0 > 0 and n1 > 0:
                    cand = (n0, n1, nb_cur)
                    if best_split is None or (
                        (n0 + n1) * nb_cur, min(n0, n1)
                    ) > (
                        (best_split[0] + best_split[1]) * best_split[2], min(best_split[0], best_split[1])
                    ):
                        best_split = cand
            for ch, cam, cbm in children(nd, am, bm):
                if cam and cbm:
                    scan_alice(ch, cam, cbm)

        scan_alice(proto, game.full_a_mask, game.full_b_mask)
        require(best_split is not None, f"No non-trivial Alice split found in {fname}")
        n0, n1, nb = best_split
        nt = n0 + n1

        arity_stats = {}
        for s, t in ((1, 1), (2, 1), (3, 1), (2, 2)):
            r = s + t
            total_tuples = (nt ** s) * (nb ** t)
            child0_tuples = (n0 ** s) * (nb ** t)
            child1_tuples = (n1 ** s) * (nb ** t)
            straddling = total_tuples - child0_tuples - child1_tuples
            frac = straddling / float(total_tuples)
            if s == 1:
                require(straddling == 0, "Expected 0 straddling for s=1")
            else:
                require(straddling > 0, f"Expected positive straddling for s={s}")
            arity_stats[f"s{s}_t{t}_r{r}"] = {
                "ordered_total_tuples": total_tuples,
                "ordered_straddling_lost": straddling,
                "straddling_fraction": round(frac, 6),
                "cross_sectors_2s_minus_2": (1 << s) - 2,
            }
        straddling_rows.append({
            "function": fname,
            "alice_split_sizes": [n0, n1],
            "bob_active_size": nb,
            "by_arity": arity_stats,
        })

    # 5b: Exact 3-cycle F2 parity-system contradiction (3 constraints over 3 Boolean variables)
    contexts = [
        ("c0", (0, 1), 0),
        ("c1", (1, 2), 0),
        ("c2", (2, 0), 1),
    ]

    def satisfies(ctx_spec: Tuple[str, Tuple[int, int], int], assign: int) -> bool:
        _, (u, v), rhs = ctx_spec
        return (((assign >> u) & 1) ^ ((assign >> v) & 1)) == rhs

    glue_1_subsets = sum(1 for c in contexts if any(satisfies(c, x) for x in range(8)))
    glue_2_subsets = sum(
        1 for c_a, c_b in itertools.combinations(contexts, 2)
        if any(satisfies(c_a, x) and satisfies(c_b, x) for x in range(8))
    )
    met_counts = [sum(1 for c in contexts if satisfies(c, x)) for x in range(8)]
    glue_3 = any(cnt == 3 for cnt in met_counts)
    max_met = max(met_counts)
    require(glue_1_subsets == 3 and glue_2_subsets == 3 and (not glue_3), "3-cycle holonomy separation failed")
    require(max_met == 2, f"Expected max_met == 2 (2/3 ceiling), got {max_met}")

    # 5c: Distinct unordered-pair 3-body literal-uncoverable census ({a1, a2}, b) with a1 != a2
    triple_census: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, _ = zoo[fname]
        A, B = fn.ones, fn.zeros
        uncov_2 = sum(1 for a in A for b in B if (a ^ b) == 0)
        require(uncov_2 == 0, "Every 2-body pair (a, b) must differ on >= 1 literal")
        total_3 = 0
        uncov_3 = 0
        for a1, a2 in itertools.combinations(A, 2):
            for b in B:
                total_3 += 1
                if ((a1 ^ b) & (a2 ^ b)) == 0:
                    uncov_3 += 1
        require(uncov_3 > 0, f"Expected literal-uncoverable 3-body triples on {fname}")
        triple_census.append({
            "function": fname,
            "m": fn.n,
            "two_body_uncoverable": uncov_2,
            "unordered_distinct_pairs_x_B": total_3,
            "three_body_literal_uncoverable": uncov_3,
            "three_body_uncoverable_fraction": round(uncov_3 / float(total_3), 6),
        })

    return {
        "straddling_sector_law_ordered_tuples": straddling_rows,
        "parity_3cycle_holonomy_witness": {
            "singleton_subsets_glued": glue_1_subsets,
            "pair_subsets_glued": glue_2_subsets,
            "full_3cycle_glues": glue_3,
            "max_contexts_met_over_8_assignments": max_met,
            "holonomy_ceiling_ratio": "2/3",
            "minimum_contradiction_size": 3,
        },
        "literal_uncoverable_3body_census_unordered": triple_census,
    }


# ---------------------------------------------------------------------------
# Master Runner (Deterministic, Zero Timestamps)
# ---------------------------------------------------------------------------

def run_krw3_wall5b_lab(write_json: bool = True) -> Dict[str, Any]:
    zoo = build_outer_zoo()
    oracle_cache: Dict[str, InnerLeavesOracle] = {}

    suite = build_krw3_protocol_suite(zoo)
    protocol_rows = [
        audit_power_leaf_subadditivity(name, game, proto, f, g, oracle_cache, tag)
        for name, game, proto, f, g, tag in suite
    ]

    a_half_viol_instances = [r["instance"] for r in protocol_rows if r["alpha_half"]["leaf_subadd_violations"] > 0]
    a_third_viol_instances = [r["instance"] for r in protocol_rows if r["alpha_third"]["leaf_subadd_violations"] > 0]
    p88 = next(r for r in protocol_rows if r["instance"] == "Parity_3<>Parity_3/88leaf_P5xP4")
    p64_cb = next(r for r in protocol_rows if r["instance"] == "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal")

    require(not p88["alpha_half"]["sound_root_le_leaves"], "Expected 88leaf_P5xP4 90 > 88 refutation")
    require(p88["alpha_half"]["leaf_subadd_violations"] > 0, "Expected 1-step violation on 88leaf_P5xP4")
    require(len(a_half_viol_instances) == 11, f"Expected 11 alpha=1/2 violation trees, got {len(a_half_viol_instances)}")
    require(len(a_third_viol_instances) == len(protocol_rows), "Expected alpha=1/3 violation on every protocol")

    aniso_2x2 = verify_anisotropic_2x2_gram_deficiency()
    adv_q = verify_adv_q_suite(zoo)
    geom = verify_geometric_capacity_obstruction(zoo)
    arity_ogp = verify_arity_and_ogp1_holonomy(zoo)

    summary = {
        "exit_gate_outcome": "OUTCOME_B_SHARP_OBSTRUCTION_WALL_5B",
        "total_protocols_audited": len(protocol_rows),
        "alpha_1_total_violations": sum(r["alpha_1"]["leaf_subadd_violations"] for r in protocol_rows),
        "alpha_1_max_ratio_to_m_Lg": round(
            max(r["alpha_1"]["root_val"] / float(r["m_times_Lg"]) for r in protocol_rows), 6
        ),
        "alpha_half_subadd_violation_instances_count": len(a_half_viol_instances),
        "alpha_half_subadd_violation_instances": a_half_viol_instances,
        "alpha_half_88leaf_root_vs_leaves": [p88["alpha_half"]["root_val"], p88["true_leaves"]],
        "alpha_half_3L_optimal_64leaf_crossblock_violations": p64_cb["alpha_half"]["leaf_subadd_violations"],
        "alpha_third_subadd_violation_instances_count": len(a_third_viol_instances),
        "adv_q_total_subadd_sanity_violations": sum(
            q_d["subadd_sanity_violations"]
            for fn_e in adv_q["functions"]
            for q_d in fn_e["by_q"].values()
        ),
        "anchored_mean_width_total_violations": sum(
            a["anchored_subadd_violations"] for a in geom["protocol_tree_audits_on_f1"]
        ),
        "parity_3cycle_min_contradiction_size": arity_ogp["parity_3cycle_holonomy_witness"]["minimum_contradiction_size"],
    }

    report = {
        "workstream": "KRW3",
        "summary": summary,
        "suite1_protocol_zoo": protocol_rows,
        "suite2_anisotropic_2x2_certificate": aniso_2x2,
        "suite3_adv_q_family": adv_q,
        "suite4_geometric_capacity_obstruction": geom,
        "suite5_arity_and_ogp1_holonomy": arity_ogp,
    }
    if write_json:
        out_dir = _HERE / "results"
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "krw3_wall5b_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    rep = run_krw3_wall5b_lab(write_json=True)
    print(json.dumps(rep["summary"], indent=2))
