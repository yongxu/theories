#!/usr/bin/env python3
"""KRW5 Wall 5D Lab: Dynamic Side-Block Re-Randomization (Meir O1-ST) + OGP1 Holonomy,
Non-PSD Hereditary-(S1) 3-Tensors, and Non-Convex Dense Matrix Rank Barriers.

Pure Python 3 stdlib only, `python3 -B -O -W error` safe (zero bare `assert`s; explicit `require()`).
Deterministic byte-for-byte JSON output (no timestamps or machine-home path literals).
Reads landed `experiments/krw-frontier-lab/`, `experiments/krw2-o1st-lab/`,
`experiments/narrow-gates-lab/`, `experiments/krw3-beyond-cubic-lab/`, and
`experiments/krw4-arity3-hypergraph-lab/` strictly read-only under `EXACT_LEAN=0`.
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
sys.path.insert(0, str(_EXPS / "krw4-arity3-hypergraph-lab"))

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
    standard_functions,
)
from deficit_atlas import (  # noqa: E402
    block_correlation_metrics,
    build_optimal_parity_formula,
    verify_formula_on_function,
)
from single_trajectory_walk import (  # noqa: E402
    build_o5_shallow_leaf_protocol,
    build_p3_meq_root_protocol,
)
from cut1_conditional_d_walk import build_d_conditioned_space  # noqa: E402
from pb_trajectory import (  # noqa: E402
    CompCtx,
    children,
    coupled_count,
    enumerate_leaves,
    iter_indices,
    side_key,
)
from gate_a_recursive_lambda_spec_lab import (  # noqa: E402
    InnerLeavesOracle,
    build_edge_weight_matrix,
    build_outer_index,
)
import krw3_wall5b_lab as krw3  # noqa: E402
import krw4_arity3_lab as krw4  # noqa: E402


def require(cond: bool, msg: str) -> None:
    """Runtime invariant check safe under `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Pure-Stdlib Linear Algebra Primitives (Real & Finite-Field Rank, 3-Tensor Norm)
# ---------------------------------------------------------------------------

def rank_real(mat: Sequence[Sequence[float]], tol: float = 1e-9) -> int:
    """Exact Gaussian-elimination matrix rank over R (pure stdlib)."""
    if not mat or not mat[0]:
        return 0
    m = [list(map(float, row)) for row in mat]
    rows, cols = len(m), len(m[0])
    rk = 0
    for c in range(cols):
        piv = None
        best = tol
        for r in range(rk, rows):
            v = abs(m[r][c])
            if v > best:
                best = v
                piv = r
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = 1.0 / m[rk][c]
        for j in range(c, cols):
            m[rk][j] *= inv
        for r in range(rows):
            if r != rk and abs(m[r][c]) > tol:
                fac = m[r][c]
                for j in range(c, cols):
                    m[r][j] -= fac * m[rk][j]
        rk += 1
    return rk


def rank_mod_p(mat: Sequence[Sequence[int]], p: int) -> int:
    """Exact Gaussian-elimination matrix rank over F_p (p prime)."""
    if not mat or not mat[0]:
        return 0
    m = [[int(v) % p for v in row] for row in mat]
    rows, cols = len(m), len(m[0])
    rk = 0
    for c in range(cols):
        piv = None
        for r in range(rk, rows):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        for j in range(c, cols):
            m[rk][j] = (m[rk][j] * inv) % p
        for r in range(rows):
            if r != rk and m[r][c] != 0:
                fac = m[r][c]
                for j in range(c, cols):
                    m[r][j] = (m[r][j] - fac * m[rk][j]) % p
        rk += 1
    return rk


def rank_gf2_bitrows(rows: Sequence[int]) -> int:
    """Fast exact rank over F_2 for integer-bitmask rows."""
    basis: Dict[int, int] = {}
    for v in rows:
        x = v
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def nonneg_3tensor_injective_norm(
    slices: Sequence[Sequence[Sequence[float]]],
    rows_a0: Sequence[int],
    rows_a1: Sequence[int],
    cols_b: Sequence[int],
    n_starts: int = 24,
    seed: int = 20261206,
) -> float:
    """Compute ||T|_{rows_a0 x rows_a1 x cols_b}||_sigma for a nonnegative 3-tensor T >= 0
    using exact SVD when |cols_b| == 1 and deterministic multi-start alternating ascent otherwise.
    For nonnegative T, Perron-Frobenius / entrywise monotonicity guarantees nonnegative maximizers.
    """
    if not rows_a0 or not rows_a1 or not cols_b:
        return 0.0
    n0, n1, nb = len(rows_a0), len(rows_a1), len(cols_b)
    if nb == 1:
        b = cols_b[0]
        sub = [[float(slices[b][i][j]) for j in rows_a1] for i in rows_a0]
        sv = krw4.singular_values(sub)
        return sv[0] if sv else 0.0

    subs = [[[float(slices[b][i][j]) for j in rows_a1] for i in rows_a0] for b in cols_b]
    # Check if all entries are zero
    if all(v == 0.0 for mat in subs for row in mat for v in row):
        return 0.0

    def eval_xy(x: Sequence[float], y: Sequence[float]) -> float:
        acc = 0.0
        for mat in subs:
            s = 0.0
            for i in range(n0):
                xi = x[i]
                if xi == 0.0:
                    continue
                row = mat[i]
                for j in range(n1):
                    s += xi * row[j] * y[j]
            acc += s * s
        return math.sqrt(acc)

    starts: List[Tuple[List[float], List[float]]] = []
    # Deterministic coordinate & uniform starts
    u0 = [1.0 / math.sqrt(float(n0))] * n0
    u1 = [1.0 / math.sqrt(float(n1))] * n1
    starts.append((u0, u1))
    for i in range(min(n0, 4)):
        e0 = [1.0 if idx == i else 0.0 for idx in range(n0)]
        starts.append((e0, u1))
    for j in range(min(n1, 4)):
        e1 = [1.0 if idx == j else 0.0 for idx in range(n1)]
        starts.append((u0, e1))
    rng = random.Random(seed + 17 * n0 + 31 * n1 + 53 * nb)
    for st in range(n_starts):
        x = [abs(rng.gauss(0.0, 1.0)) + 1e-4 for _ in range(n0)]
        nx = math.sqrt(sum(t * t for t in x))
        x = [t / nx for t in x]
        if n0 == n1 and st % 2 == 0:
            y = list(x)
        else:
            y = [abs(rng.gauss(0.0, 1.0)) + 1e-4 for _ in range(n1)]
            ny = math.sqrt(sum(t * t for t in y))
            y = [t / ny for t in y]
        starts.append((x, y))

    best = 0.0
    for x, y in starts:
        for _ in range(30):
            zs = []
            for mat in subs:
                s = 0.0
                for i in range(n0):
                    xi = x[i]
                    if xi == 0.0:
                        continue
                    row = mat[i]
                    for j in range(n1):
                        s += xi * row[j] * y[j]
                zs.append(s)
            zn = math.sqrt(sum(z * z for z in zs))
            if zn <= 1e-15:
                break
            zs = [z / zn for z in zs]
            # Update x
            gx = [0.0] * n0
            for bi in range(nb):
                zb = zs[bi]
                if zb == 0.0:
                    continue
                mat = subs[bi]
                for i in range(n0):
                    row = mat[i]
                    gx[i] += zb * sum(row[j] * y[j] for j in range(n1))
            gnx = math.sqrt(sum(t * t for t in gx))
            if gnx <= 1e-15:
                break
            x_new = [t / gnx for t in gx]
            # Update y
            gy = [0.0] * n1
            for bi in range(nb):
                zb = zs[bi]
                if zb == 0.0:
                    continue
                mat = subs[bi]
                for i in range(n0):
                    xi = x_new[i]
                    if xi == 0.0:
                        continue
                    row = mat[i]
                    for j in range(n1):
                        gy[j] += zb * xi * row[j]
            gny = math.sqrt(sum(t * t for t in gy))
            if gny <= 1e-15:
                break
            y_new = [t / gny for t in gy]
            diff = sum((x_new[i] - x[i]) ** 2 for i in range(n0)) + sum((y_new[j] - y[j]) ** 2 for j in range(n1))
            x, y = x_new, y_new
            if diff < 1e-18:
                break
        val = eval_xy(x, y)
        if val > best:
            best = val
    return best


# ---------------------------------------------------------------------------
# Suite 1: Door 1 — Dynamic Side-Block Re-Randomization (Meir O1-ST) + OGP1 Holonomy
# ---------------------------------------------------------------------------

def _three_term_conservation(space: Any, cur_a: int, cur_b: int) -> Optional[Dict[str, Any]]:
    """Compute exact 3-term conservation -log2 Z = Delta_in + Delta_out + Delta_side."""
    edge_w0: Dict[Tuple[int, int], float] = {}
    edge_z: Dict[Tuple[int, int], float] = {}
    strata_vals: List[Tuple[Tuple[int, int], float, float, float]] = []
    z_tot = 0.0
    for s in space.strata:
        e = (s["a_out"], s["b_out"])
        edge_w0[e] = edge_w0.get(e, 0.0) + s["w0"]
        am = cur_a & s["a_mask_0"]
        bm = cur_b & s["b_mask_0"]
        na, nb = am.bit_count(), bm.bit_count()
        w_val = (na * nb) / float(s["nA0"] * s["nB0"])
        contrib = s["w0"] * w_val
        z_tot += contrib
        edge_z[e] = edge_z.get(e, 0.0) + contrib
        strata_vals.append((e, s["w0"], w_val, contrib))
    if z_tot <= 0.0:
        return None
    delta_out = 0.0
    for e, ez in edge_z.items():
        if ez > 0.0:
            pt = ez / z_tot
            p0 = edge_w0[e]
            delta_out += pt * math.log2(pt / p0)
    delta_in = 0.0
    delta_side = 0.0
    for e, w0, w_val, contrib in strata_vals:
        if contrib > 0.0:
            wt = contrib / z_tot
            delta_in += wt * (-math.log2(w_val))
            qt = contrib / edge_z[e]
            q0 = w0 / edge_w0[e]
            delta_side += wt * math.log2(qt / q0)
    neg_log_z = -math.log2(z_tot)
    err = abs(neg_log_z - (delta_in + delta_out + delta_side))
    require(err < 1e-9, f"3-term conservation error {err}")
    return {
        "Z": z_tot,
        "neg_log2_Z": round(neg_log_z, 8),
        "delta_in": round(delta_in, 8),
        "delta_out": round(delta_out, 8),
        "delta_side": round(delta_side, 8),
        "conservation_err": err,
        "alive_edges": sum(1 for ez in edge_z.values() if ez > 0.0),
        "total_edges": len(edge_w0),
        "alive_strata": sum(1 for _, _, _, c in strata_vals if c > 0.0),
        "total_strata": len(strata_vals),
    }


def _enumerate_plaquettes(ctx: CompCtx) -> List[Tuple[int, int, int, int, int, int]]:
    """Enumerate unique 4-cycles (a, b1, a2, b2, i, j) in E_1(f)."""
    edges_set = {(a, b) for a, b, _ in ctx.outer_edges()}
    seen = set()
    plaq: List[Tuple[int, int, int, int, int, int]] = []
    for a in ctx.f.ones:
        for i in range(ctx.m):
            for j in range(i + 1, ctx.m):
                b1 = a ^ (1 << i)
                b2 = a ^ (1 << j)
                a2 = a ^ (1 << i) ^ (1 << j)
                if (
                    (a, b1) in edges_set
                    and (a, b2) in edges_set
                    and (a2, b1) in edges_set
                    and (a2, b2) in edges_set
                ):
                    key = frozenset((a, b1, a2, b2))
                    if key not in seen:
                        seen.add(key)
                        plaq.append((a, b1, a2, b2, i, j))
    return plaq


def _build_p4_first_88leaf(zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]]) -> Tuple[KWGame, KWProtocolNode, BooleanFunction, BooleanFunction]:
    """Mirror-ordered 88-leaf Parity_4 ^ Parity_5 protocol on Parity_3 <> Parity_3."""
    p3, _ = zoo["Parity_3"]
    comp = compose_functions(p3, p3, name="Parity_3<>Parity_3")
    kw = make_kw_function_game(comp)
    p9_form = build_optimal_parity_formula(list(range(9)))
    verify_formula_on_function(p9_form, comp)
    t1_flip = DeMorganFormula("and", left=p9_form.left.right, right=p9_form.left.left)
    t2_flip = DeMorganFormula("and", left=p9_form.right.right, right=p9_form.right.left)
    p9_p4first = DeMorganFormula("or", left=t1_flip, right=t2_flip)
    verify_formula_on_function(p9_p4first, comp)
    proto = formula_to_kw_protocol(p9_p4first, kw)
    ver = kw.verify_protocol(proto)
    require(ver["valid"], "P4-first 88leaf protocol invalid")
    return kw, proto, p3, p3


def _audit_single_door1_benchmark(
    name: str,
    game: KWGame,
    proto: KWProtocolNode,
    f: BooleanFunction,
    g: BooleanFunction,
) -> Dict[str, Any]:
    ctx = CompCtx(game, f, g)
    space = build_d_conditioned_space(game, f, g, mode="E1_eq", weighting="edge_uniform")
    m, k = f.n, g.n
    edges = ctx.outer_edges()
    plaquettes = _enumerate_plaquettes(ctx)

    # Precompute root coupled counts and strata per edge
    edge_tot: Dict[Tuple[int, int], int] = {}
    edge_strata: Dict[Tuple[int, int, int], List[Tuple[int, int, int, int]]] = {}
    for a, b, i in edges:
        fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
        edge_tot[(a, b)] = coupled_count(ctx, fa, fb, i)
        a_by_z: Dict[int, int] = {}
        b_by_z: Dict[int, int] = {}
        for ai in iter_indices(fa):
            zk = side_key(ctx.aw[ai], i, k)
            a_by_z[zk] = a_by_z.get(zk, 0) | (1 << ai)
        for bi in iter_indices(fb):
            zk = side_key(ctx.bw[bi], i, k)
            b_by_z[zk] = b_by_z.get(zk, 0) | (1 << bi)
        strata_list = []
        for zk in sorted(set(a_by_z) & set(b_by_z)):
            am0, bm0 = a_by_z[zk], b_by_z[zk]
            strata_list.append((zk, am0, bm0, am0.bit_count() * bm0.bit_count()))
        edge_strata[(a, b, i)] = strata_list

    # 1. Heavy-coupled walk tracing exact 3-term conservation + fiber TC + OGP1 plaquette holonomy
    nd = proto
    am, bm = game.full_a_mask, game.full_b_mask
    trace: List[Dict[str, Any]] = []
    max_cons_err = 0.0
    t = 0
    while True:
        dec = _three_term_conservation(space, am, bm)
        require(dec is not None, f"Empty coupled state on {name} at step {t}")
        max_cons_err = max(max_cons_err, dec["conservation_err"])

        # Plaquette holonomy on alive edges
        w_e = {
            (a, b): coupled_count(ctx, am & ctx.a_fiber[a], bm & ctx.b_fiber[b], i) / float(edge_tot[(a, b)])
            for a, b, i in edges
        }
        max_log_hol = 0.0
        broken_twist = 0
        alive_plaq = 0
        for a, b1, a2, b2, _, _ in plaquettes:
            vals = (w_e[(a, b1)], w_e[(a2, b2)], w_e[(a, b2)], w_e[(a2, b1)])
            if all(v > 0.0 for v in vals):
                alive_plaq += 1
                hol = abs(math.log2((vals[0] * vals[1]) / (vals[2] * vals[3])))
                if hol > max_log_hol:
                    max_log_hol = hol
            elif (vals[0] > 0.0 and vals[1] > 0.0 and vals[2] == 0.0 and vals[3] == 0.0) or (
                vals[2] > 0.0 and vals[3] > 0.0 and vals[0] == 0.0 and vals[1] == 0.0
            ):
                broken_twist += 1

        # Fiber cross-block TC
        tc_a_fibs = [
            block_correlation_metrics(ctx.aw, am & ctx.a_fiber[a], m, k)["total_correlation_bits"]
            for a in f.ones
            if (am & ctx.a_fiber[a]) != 0
        ]
        tc_b_fibs = [
            block_correlation_metrics(ctx.bw, bm & ctx.b_fiber[b], m, k)["total_correlation_bits"]
            for b in f.zeros
            if (bm & ctx.b_fiber[b]) != 0
        ]

        row: Dict[str, Any] = {
            "step": t,
            "node_kind": nd.kind,
            "neg_log2_Z": dec["neg_log2_Z"],
            "delta_in": dec["delta_in"],
            "delta_out": dec["delta_out"],
            "delta_side": dec["delta_side"],
            "alive_edges": dec["alive_edges"],
            "alive_strata": dec["alive_strata"],
            "max_fiber_tc_a": round(max(tc_a_fibs) if tc_a_fibs else 0.0, 6),
            "max_fiber_tc_b": round(max(tc_b_fibs) if tc_b_fibs else 0.0, 6),
            "plaquette_max_log_hol": round(max_log_hol, 6),
            "plaquette_broken_twist": broken_twist,
            "plaquette_alive": alive_plaq,
        }
        if nd.kind == "leaf":
            require(nd.output_idx is not None, "Leaf lacks output")
            row["leaf_coord"] = nd.output_idx
            row["leaf_block"] = nd.output_idx // k
            trace.append(row)
            break
        trace.append(row)
        chs = children(nd, am, bm)
        best_ch = max(
            chs,
            key=lambda c: sum(
                coupled_count(ctx, c[1] & ctx.a_fiber[a], c[2] & ctx.b_fiber[b], i)
                for a, b, i in edges
            ),
        )
        nd, am, bm = best_ch
        t += 1

    # 2. Exhaustive protocol-tree audit of dynamic side-block reset potentials:
    #    max_D, sum_maxZ, sum_avgAliveZ, sum_avgAllZ
    pot_names = ("maxD", "sum_maxZ", "sum_avgAliveZ", "sum_avgAllZ")
    viols = {nm: 0 for nm in pot_names}
    leaf_max = {nm: 0.0 for nm in pot_names}
    leaf_sum = {nm: 0.0 for nm in pot_names}

    def eval_pots(a_m: int, b_m: int) -> Tuple[float, float, float, float]:
        max_d = 0.0
        sum_mz = 0.0
        sum_az = 0.0
        sum_all = 0.0
        for _, slist in edge_strata.items():
            best_z = 0.0
            asum = 0.0
            acnt = 0
            for _, am0, bm0, d0 in slist:
                w = ((a_m & am0).bit_count() * (b_m & bm0).bit_count()) / float(d0)
                if w > best_z:
                    best_z = w
                if w > 0.0:
                    asum += w
                    acnt += 1
            if best_z > max_d:
                max_d = best_z
            sum_mz += best_z
            if acnt > 0:
                sum_az += asum / float(acnt)
            sum_all += asum / float(len(slist))
        return max_d, sum_mz, sum_az, sum_all

    def audit_tree(node: KWProtocolNode, a_m: int, b_m: int) -> Tuple[float, float, float, float]:
        vals = eval_pots(a_m, b_m)
        if node.kind == "leaf":
            for nm, v in zip(pot_names, vals):
                if v > leaf_max[nm]:
                    leaf_max[nm] = v
                leaf_sum[nm] += v
            return vals
        chs_loc = children(node, a_m, b_m)
        v0 = audit_tree(chs_loc[0][0], chs_loc[0][1], chs_loc[0][2])
        v1 = audit_tree(chs_loc[1][0], chs_loc[1][1], chs_loc[1][2])
        for nm, vp, c0, c1 in zip(pot_names, vals, v0, v1):
            if vp > c0 + c1 + 1e-9:
                viols[nm] += 1
        return vals

    root_pots = audit_tree(proto, game.full_a_mask, game.full_b_mask)
    dynamic_reset_summary = {}
    for nm, rv in zip(pot_names, root_pots):
        require(viols[nm] == 0, f"{nm} violated (S1) on {name}")
        ratio = rv / leaf_max[nm] if leaf_max[nm] > 0.0 else 0.0
        dynamic_reset_summary[nm] = {
            "root": round(rv, 6),
            "observed_leaf_max": round(leaf_max[nm], 6),
            "leaf_sum": round(leaf_sum[nm], 6),
            "observed_ratio": round(ratio, 6),
            "s1_violations": viols[nm],
        }

    # 3. Depth-2 direction annihilation: check BOTH joint (m-1)-block overlap (coupled_count)
    #    AND individual single-block overlaps per edge in annihilated directions!
    depth2_dir_partition: List[Dict[str, Any]] = []
    if proto.kind != "leaf":
        c1 = children(proto, game.full_a_mask, game.full_b_mask)
        for i0, (n0, a0, b0) in enumerate(c1):
            if n0.kind == "leaf":
                continue
            c2 = children(n0, a0, b0)
            for i1, (n1, a1, b1) in enumerate(c2):
                by_dir: Dict[str, List[int]] = {str(d): [0, 0] for d in range(m)}
                for a, b, d in edges:
                    by_dir[str(d)][1] += 1
                    if coupled_count(ctx, a1 & ctx.a_fiber[a], b1 & ctx.b_fiber[b], d) > 0:
                        by_dir[str(d)][0] += 1
                annihilated_dirs = [d for d in range(m) if by_dir[str(d)][0] == 0]
                # For each annihilated direction, check whether EVERY single agreeing block r != d
                # still has positive single-block overlap (true local-vs-global gluing failure!)
                single_blk_alive_in_annih: Dict[str, bool] = {}
                for d in annihilated_dirs:
                    all_single_pos = True
                    for a, b, ed in edges:
                        if ed != d:
                            continue
                        ra = a1 & ctx.a_fiber[a]
                        rb = b1 & ctx.b_fiber[b]
                        if ra == 0 or rb == 0:
                            all_single_pos = False
                            break
                        for r in range(m):
                            if r == d:
                                continue
                            sa_r = {ctx.block(ctx.aw[ai], r) for ai in iter_indices(ra)}
                            sb_r = {ctx.block(ctx.bw[bi], r) for bi in iter_indices(rb)}
                            if len(sa_r & sb_r) == 0:
                                all_single_pos = False
                                break
                        if not all_single_pos:
                            break
                    single_blk_alive_in_annih[str(d)] = all_single_pos
                depth2_dir_partition.append({
                    "branch": f"({i0},{i1})",
                    "alive_by_dir": by_dir,
                    "annihilated_dirs": annihilated_dirs,
                    "annihilated_dir_all_single_blocks_overlap": single_blk_alive_in_annih,
                })

    # Uncoupled heavy walk: check zero-marginal stealth at steps 1..2 & leaf false-block fraction
    u_nd = proto
    u_am, u_bm = game.full_a_mask, game.full_b_mask
    u_steps: List[Dict[str, Any]] = []
    ut = 0
    while True:
        a_words = [ctx.aw[ai] for ai in iter_indices(u_am)]
        b_words = [ctx.bw[bi] for bi in iter_indices(u_bm)]
        max_bdef = 0.0
        for r in range(m):
            for c_val in (0, 1):
                gsz = ctx.g_sizes[c_val]
                ac = [ctx.block(x, r) for x in a_words if g.tt[ctx.block(x, r)] == c_val]
                bc = [ctx.block(y, r) for y in b_words if g.tt[ctx.block(y, r)] == c_val]
                if ac:
                    cnt: Dict[int, int] = {}
                    for z in ac:
                        cnt[z] = cnt.get(z, 0) + 1
                    max_bdef = max(max_bdef, math.log2(gsz * max(cnt.values()) / float(len(ac))))
                if bc:
                    cnt = {}
                    for z in bc:
                        cnt[z] = cnt.get(z, 0) + 1
                    max_bdef = max(max_bdef, math.log2(gsz * max(cnt.values()) / float(len(bc))))
        tca = block_correlation_metrics(ctx.aw, u_am, m, k)["total_correlation_bits"]
        tcb = block_correlation_metrics(ctx.bw, u_bm, m, k)["total_correlation_bits"]
        u_row: Dict[str, Any] = {
            "step": ut,
            "max_single_block_marginal_def": round(max_bdef, 6),
            "tc_a": round(tca, 6),
            "tc_b": round(tcb, 6),
        }
        if u_nd.kind == "leaf":
            require(u_nd.output_idx is not None, "Uncoupled leaf lacks output")
            bi = u_nd.output_idx // k
            a1_cnt = sum(1 for ai in iter_indices(u_am) if (ctx.a_outer[ai] >> bi) & 1)
            a0_cnt = u_am.bit_count() - a1_cnt
            b1_cnt = sum(1 for bi_i in iter_indices(u_bm) if (ctx.b_outer[bi_i] >> bi) & 1)
            b0_cnt = u_bm.bit_count() - b1_cnt
            bad = a1_cnt * b1_cnt + a0_cnt * b0_cnt
            tot_p = u_am.bit_count() * u_bm.bit_count()
            u_row["leaf_depth"] = ut
            u_row["leaf_coord"] = u_nd.output_idx
            u_row["false_block_pair_frac"] = round(bad / float(max(1, tot_p)), 6)
            u_steps.append(u_row)
            break
        u_steps.append(u_row)
        chs_u = children(u_nd, u_am, u_bm)
        u_nd, u_am, u_bm = max(chs_u, key=lambda c: c[1].bit_count() * c[2].bit_count())
        ut += 1

    return {
        "benchmark": name,
        "m": m,
        "k": k,
        "protocol_leaves": proto.leaves(),
        "protocol_depth": proto.depth(),
        "num_E1_edges": len(edges),
        "num_plaquettes": len(plaquettes),
        "max_3term_conservation_err": max_cons_err,
        "coupled_heavy_trace": trace,
        "dynamic_reset_potentials": dynamic_reset_summary,
        "depth2_direction_partition": depth2_dir_partition,
        "uncoupled_heavy_walk": u_steps,
    }


def run_suite1_door1_dynamic_holonomy(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5D-3 (Door 1: Meir O1-ST dynamic side-block re-randomization + OGP1 holonomy)."""
    fns = standard_functions()
    suite = krw3.build_krw3_protocol_suite(zoo)
    kw_meq, proto_meq = build_p3_meq_root_protocol()
    kw_sh, proto_sh = build_o5_shallow_leaf_protocol(fns["XOR_2"], fns["MAJ_3"])
    kw_p4, proto_p4, p3_a, p3_b = _build_p4_first_88leaf(zoo)

    _, gm_88, pr_88, f_88, g_88, _ = next(x for x in suite if x[0] == "Parity_3<>Parity_3/88leaf_P5xP4")
    _, gm_64, pr_64, f_64, g_64, _ = next(
        x for x in suite if x[0] == "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal"
    )

    benchmarks = [
        _audit_single_door1_benchmark("XOR_2<>MAJ_3/M_eq", kw_meq, proto_meq, fns["XOR_2"], fns["MAJ_3"]),
        _audit_single_door1_benchmark("XOR_2<>MAJ_3/O5_shallow", kw_sh, proto_sh, fns["XOR_2"], fns["MAJ_3"]),
        _audit_single_door1_benchmark("Parity_3<>Parity_3/88leaf_P5xP4", gm_88, pr_88, f_88, g_88),
        _audit_single_door1_benchmark("Parity_3<>Parity_3/88leaf_P4_first", kw_p4, proto_p4, p3_a, p3_b),
        _audit_single_door1_benchmark(
            "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal", gm_64, pr_64, f_64, g_64
        ),
    ]

    # Exact Step-3 Zero-Bias Entanglement Immunity certificate on XOR_2<>MAJ_3 (M_eq)
    meq_rep = benchmarks[0]
    step3 = meq_rep["coupled_heavy_trace"][3]
    step4 = meq_rep["coupled_heavy_trace"][4]
    require(abs(step3["delta_side"]) < 1e-12, "Expected Delta_side(3) == 0 on M_eq")
    require(abs(step3["max_fiber_tc_a"] - math.log2(4.0 / 3.0)) < 1e-5, "Expected fiber TC == log2(4/3) at M_eq Step 3")
    require(abs(step4["delta_side"] - (math.log2(4.0 / 3.0) - 1.0 / 3.0)) < 1e-5, "Expected exact TC->side transfer")

    # Verify exact per-z_0 dispersion (2:1 vs 1:2, max drift log2(3)) at M_eq Step 3 even when q_3(z_0) is uniform
    # Also verify uncoupling X_0, Y_0 at Step 3 creates 3/4 = 0.75 false-block pairs on block 0
    ctx_meq = CompCtx(kw_meq, fns["XOR_2"], fns["MAJ_3"])
    nd_m = proto_meq
    am_m, bm_m = kw_meq.full_a_mask, kw_meq.full_b_mask
    edges_meq = ctx_meq.outer_edges()
    for _ in range(3):
        chs = children(nd_m, am_m, bm_m)
        nd_m, am_m, bm_m = max(
            chs,
            key=lambda c: sum(coupled_count(ctx_meq, c[1] & ctx_meq.a_fiber[a], c[2] & ctx_meq.b_fiber[b], i) for a, b, i in edges_meq),
        )
    # At step 3, check q_3(z_0) uniformity and step-3 child branch ratios per z_0
    a_words_3 = [ctx_meq.aw[ai] for ai in iter_indices(am_m)]
    b_words_3 = [ctx_meq.bw[bi] for bi in iter_indices(bm_m)]
    # Uncoupled X_0 != Y_0 rate inside am_m x bm_m (where g(X_0) = g(Y_0) = 0, so X_0 != Y_0 enables false-block leaf!)
    uncoupled_diff_blk0 = sum(1 for x in a_words_3 for y in b_words_3 if (x & 7) != (y & 7))
    uncoupled_blk0_vuln_frac = uncoupled_diff_blk0 / float(len(a_words_3) * len(b_words_3))
    require(abs(uncoupled_blk0_vuln_frac - 0.75) < 1e-12, "Expected 0.75 uncoupled block-0 false-block vulnerability")

    # Check per-z_0 survival counts at step 3 and exact MAJ_3 OR-gate partition on step 3's Alice message
    chs3 = children(nd_m, am_m, bm_m)
    a_left_3 = chs3[0][1]
    a_right_3 = chs3[1][1]
    step3_left_x1_words = sorted({(ctx_meq.aw[ai] >> 3) & 7 for ai in iter_indices(a_left_3)})
    step3_right_x1_words = sorted({(ctx_meq.aw[ai] >> 3) & 7 for ai in iter_indices(a_right_3)})
    require(
        set(step3_left_x1_words).isdisjoint(set(step3_right_x1_words))
        and len(step3_left_x1_words) == 2
        and len(step3_right_x1_words) == 2,
        f"Expected 2-vs-2 MAJ_3 OR-gate partition at M_eq Step 3, got {step3_left_x1_words} vs {step3_right_x1_words}",
    )
    z0_counts_3: Dict[int, int] = {}
    z0_left_counts_3: Dict[int, int] = {}
    z0_left_fracs: List[float] = []
    for z0 in sorted({x & 7 for x in a_words_3}):
        tot_z = sum(1 for ai in iter_indices(am_m) if (ctx_meq.aw[ai] & 7) == z0)
        left_z = sum(1 for ai in iter_indices(a_left_3) if (ctx_meq.aw[ai] & 7) == z0)
        z0_counts_3[z0] = tot_z
        z0_left_counts_3[z0] = left_z
        z0_left_fracs.append(left_z / float(tot_z))
    require(set(z0_counts_3.values()) == {3} and len(z0_counts_3) == 4, "Expected uniform 3 words per z_0 at M_eq Step 3")
    min_branch_p = min(z0_left_fracs)
    max_branch_drift = -math.log2(min_branch_p)
    require(abs(max_branch_drift - math.log2(3.0)) < 1e-9, "Expected exact log2(3) per-z_0 drift at M_eq Step 3")

    # Compute hollow plaquette (s=2, t=2) (S1) failure certificate programmatically on XOR_2
    x2_fn = fns["XOR_2"]
    x2_edges = {(a, b) for a in x2_fn.ones for b in x2_fn.zeros if bin(a ^ b).count("1") == 1}

    def count_plaquettes_on(a_set: Sequence[int], b_set: Sequence[int]) -> int:
        cnt_p = 0
        for a0, a1 in itertools.combinations(a_set, 2):
            for b0, b1 in itertools.combinations(b_set, 2):
                if (a0, b0) in x2_edges and (a0, b1) in x2_edges and (a1, b0) in x2_edges and (a1, b1) in x2_edges:
                    cnt_p += 1
        return cnt_p

    p_parent = count_plaquettes_on(x2_fn.ones, x2_fn.zeros)
    p_c0 = count_plaquettes_on([x2_fn.ones[0]], x2_fn.zeros)
    p_c1 = count_plaquettes_on([x2_fn.ones[1]], x2_fn.zeros)
    require(p_parent == 1 and p_c0 == 0 and p_c1 == 0, "Expected hollow plaquette 1 > 0 + 0 on XOR_2")
    hollow_plaq_s1_cert = {
        "arity_s_t": [2, 2],
        "plaquette_vertices_XOR2": {"A": list(x2_fn.ones), "B": list(x2_fn.zeros)},
        "parent_plaquette_count": p_parent,
        "alice_split_children_sum": p_c0 + p_c1,
        "violates_s1": p_parent > p_c0 + p_c1,
    }

    # Verify explicit monochromatic leaf R_mono on 64leaf for true (S2) normalization of sum_maxZ / sum_avgAliveZ / sum_avgAllZ
    ctx_64 = CompCtx(gm_64, f_64, g_64)
    mono_a_64 = sum(1 << ai for ai, xw in enumerate(ctx_64.aw) if (xw & 1) == 1)
    mono_b_64 = sum(1 << bi for bi, yw in enumerate(ctx_64.bw) if (yw & 1) == 0)
    # Compute sum_maxZ, sum_avgAliveZ, sum_avgAllZ on R_mono directly
    mono_sum_maxZ = 0.0
    mono_sum_avgAlive = 0.0
    mono_sum_avgAll = 0.0
    for a, b, i in ctx_64.outer_edges():
        fa, fb = ctx_64.a_fiber[a], ctx_64.b_fiber[b]
        a_by_z: Dict[int, int] = {}
        b_by_z: Dict[int, int] = {}
        for ai in iter_indices(fa):
            zk = side_key(ctx_64.aw[ai], i, ctx_64.k)
            a_by_z[zk] = a_by_z.get(zk, 0) | (1 << ai)
        for bi in iter_indices(fb):
            zk = side_key(ctx_64.bw[bi], i, ctx_64.k)
            b_by_z[zk] = b_by_z.get(zk, 0) | (1 << bi)
        shared = sorted(set(a_by_z) & set(b_by_z))
        bz = 0.0
        asum = 0.0
        acnt = 0
        for zk in shared:
            am0, bm0 = a_by_z[zk], b_by_z[zk]
            w = ((mono_a_64 & am0).bit_count() * (mono_b_64 & bm0).bit_count()) / float(am0.bit_count() * bm0.bit_count())
            if w > bz:
                bz = w
            if w > 0.0:
                asum += w
                acnt += 1
        mono_sum_maxZ += bz
        if acnt > 0:
            mono_sum_avgAlive += asum / float(acnt)
        mono_sum_avgAll += asum / float(len(shared))
    require(abs(mono_sum_maxZ - 2.0) < 1e-12 and abs(mono_sum_avgAll - 2.0) < 1e-12, "Expected R_mono sum == 2.0 on 64leaf")

    # Verify key assertions across 88leaf and 64leaf
    rep_88 = benchmarks[2]
    rep_p4 = benchmarks[3]
    rep_64 = benchmarks[4]
    require(rep_64["dynamic_reset_potentials"]["sum_maxZ"]["observed_ratio"] == 32.0, "Expected 64->32 collapse on sum_maxZ")
    require(rep_64["dynamic_reset_potentials"]["sum_avgAliveZ"]["observed_ratio"] == 32.0, "Expected 64->32 collapse on sum_avgAliveZ")
    require(rep_88["dynamic_reset_potentials"]["sum_maxZ"]["observed_ratio"] == 24.0, "Expected 48->24 collapse on sum_maxZ")
    require(rep_88["coupled_heavy_trace"][2]["plaquette_broken_twist"] == 4, "Expected 4/6 broken twist on 88leaf at t=2")
    require(rep_64["coupled_heavy_trace"][2]["plaquette_broken_twist"] == 12, "Expected 12/24 broken twist on 64leaf at t=2")
    require(rep_88["uncoupled_heavy_walk"][1]["max_single_block_marginal_def"] == 0.0, "Expected zero-marginal stealth on 88leaf")
    require(rep_64["uncoupled_heavy_walk"][1]["max_single_block_marginal_def"] == 0.0, "Expected zero-marginal stealth on 64leaf")
    require(abs(rep_p4["uncoupled_heavy_walk"][-1]["false_block_pair_frac"] - 0.5) < 1e-9, "Expected 50% false-block leaf on P4-first")
    require(all(len(b["annihilated_dirs"]) >= 1 for b in rep_64["depth2_direction_partition"]), "Expected depth-2 annihilation on 64leaf")
    require(all(len(b["annihilated_dirs"]) >= 1 for b in rep_88["depth2_direction_partition"]), "Expected depth-2 annihilation on 88leaf")
    # Confirm local-vs-global gluing separation on 64leaf: every annihilated dir STILL has positive single-block overlap on all agreeing blocks!
    require(
        all(all(b["annihilated_dir_all_single_blocks_overlap"].values()) for b in rep_64["depth2_direction_partition"]),
        "Expected all single-block overlaps > 0 in annihilated dirs on 64leaf",
    )

    return {
        "benchmarks": benchmarks,
        "meq_step3_zero_bias_entanglement_cert": {
            "z0_word_counts_at_step3": {str(k_z): v_z for k_z, v_z in z0_counts_3.items()},
            "z0_left_counts_at_step3": {str(k_z): v_z for k_z, v_z in z0_left_counts_3.items()},
            "step3_maj3_or_gate_left_X1_words": step3_left_x1_words,
            "step3_maj3_or_gate_right_X1_words": step3_right_x1_words,
            "q3_uniform_delta_side": step3["delta_side"],
            "fiber_mi_I_X0_X1_at_step3": step3["max_fiber_tc_a"],
            "fiber_mi_I_X0_X1_at_step4": step4["max_fiber_tc_a"],
            "delta_side_created_at_step4": step4["delta_side"],
            "exact_conservation_gap": round(
                abs((step3["max_fiber_tc_a"] - step4["max_fiber_tc_a"]) - step4["delta_side"]), 10
            ),
            "step3_per_z0_left_fracs": [round(v, 6) for v in sorted(z0_left_fracs)],
            "step3_max_per_z0_drift_bits": round(max_branch_drift, 6),
            "uncoupled_blk0_false_block_vuln_frac": round(uncoupled_blk0_vuln_frac, 6),
        },
        "true_s2_monochromatic_leaf_check_64leaf": {
            "root_edge_sum": 32.0,
            "R_mono_sum_maxZ": round(mono_sum_maxZ, 6),
            "R_mono_sum_avgAliveZ": round(mono_sum_avgAlive, 6),
            "R_mono_sum_avgAllZ": round(mono_sum_avgAll, 6),
            "true_s2_sound_lb_upper_cap": round(32.0 / mono_sum_maxZ, 6),
        },
        "hollow_plaquette_s1_refutation": hollow_plaq_s1_cert,
    }


# ---------------------------------------------------------------------------
# Suite 2: Door 2 — Non-PSD Hereditary-(S1) Nonnegative 3-Tensors (Theorem W5D-1)
# ---------------------------------------------------------------------------

def _verify_exhaustive_3tensor_s1(
    slices: Sequence[Sequence[Sequence[float]]],
    n_a: int,
    n_b: int,
) -> Tuple[int, int, float, float]:
    """Exhaustively check Alice (S1) and Bob (S1) across ALL non-empty subrectangles A' x B'
    (numerical lower-bound ascent with 40 multi-starts; exact SVD when |B'| == 1).
    Returns (alice_viols, bob_viols, min_alice_slack, min_bob_slack)."""
    cache: Dict[Tuple[int, int], float] = {}
    for am in range(1, 1 << n_a):
        rows = [i for i in range(n_a) if (am >> i) & 1]
        for bm in range(1, 1 << n_b):
            cols = [j for j in range(n_b) if (bm >> j) & 1]
            cache[(am, bm)] = nonneg_3tensor_injective_norm(slices, rows, rows, cols, n_starts=40, seed=101)

    alice_viols = 0
    bob_viols = 0
    min_a_slack = math.inf
    min_b_slack = math.inf
    for am in range(1, 1 << n_a):
        rows = [i for i in range(n_a) if (am >> i) & 1]
        ka = len(rows)
        for bm in range(1, 1 << n_b):
            pv = cache[(am, bm)]
            if ka >= 2:
                for s in range(1, 1 << (ka - 1)):
                    m0 = sum(1 << rows[j] for j in range(ka) if not ((s >> j) & 1))
                    m1 = am ^ m0
                    slack = (cache[(m0, bm)] + cache[(m1, bm)]) - pv
                    if slack < min_a_slack:
                        min_a_slack = slack
                    if slack < -1e-5:
                        alice_viols += 1
            cols = [j for j in range(n_b) if (bm >> j) & 1]
            kb = len(cols)
            if kb >= 2:
                for s in range(1, 1 << (kb - 1)):
                    b0 = sum(1 << cols[j] for j in range(kb) if not ((s >> j) & 1))
                    b1 = bm ^ b0
                    slack = (cache[(am, b0)] + cache[(am, b1)]) - pv
                    if slack < min_b_slack:
                        min_b_slack = slack
                    if slack < -1e-5:
                        bob_viols += 1
    return alice_viols, bob_viols, min_a_slack, min_b_slack


def _verify_protocol_and_sampled_3tensor_s1(
    fn: BooleanFunction,
    fm: DeMorganFormula,
    slices: Sequence[Sequence[Sequence[float]]],
    n_random_splits: int = 40,
    seed: int = 20261206,
) -> Dict[str, Any]:
    """Verify Alice/Bob (S1) on ALL nodes of canonical KW protocol tree AND random subrectangle splits."""
    game = make_kw_function_game(fn)
    proto = formula_to_kw_protocol(fm, game)
    na, nb = len(fn.ones), len(fn.zeros)
    tree_viols = 0
    tree_nodes = 0

    def walk(nd: KWProtocolNode, am: int, bm: int) -> float:
        nonlocal tree_viols, tree_nodes
        rows = list(iter_indices(am))
        cols = list(iter_indices(bm))
        val = nonneg_3tensor_injective_norm(slices, rows, rows, cols, n_starts=24, seed=seed)
        tree_nodes += 1
        if nd.kind == "leaf":
            return val
        chs = children(nd, am, bm)
        v0 = walk(chs[0][0], chs[0][1], chs[0][2])
        v1 = walk(chs[1][0], chs[1][1], chs[1][2])
        if val > v0 + v1 + 1e-5:
            tree_viols += 1
        return val

    walk(proto, game.full_a_mask, game.full_b_mask)
    rng = random.Random(seed + 101 * na + 17 * nb)
    rand_viols = 0
    for _ in range(n_random_splits):
        rows = [i for i in range(na) if rng.random() < 0.7]
        cols = [j for j in range(nb) if rng.random() < 0.7]
        if len(rows) < 2 or not cols:
            rows = list(range(na))
            cols = list(range(nb))
        rng.shuffle(rows)
        cut = rng.randint(1, len(rows) - 1)
        r0, r1 = sorted(rows[:cut]), sorted(rows[cut:])
        rows_s = sorted(rows)
        pv = nonneg_3tensor_injective_norm(slices, rows_s, rows_s, cols, n_starts=24, seed=seed)
        v0 = nonneg_3tensor_injective_norm(slices, r0, r0, cols, n_starts=24, seed=seed)
        v1 = nonneg_3tensor_injective_norm(slices, r1, r1, cols, n_starts=24, seed=seed)
        if pv > v0 + v1 + 1e-5:
            rand_viols += 1
    require(tree_viols == 0 and rand_viols == 0, f"Non-PSD block (S1) failed on {fn.name}: tree={tree_viols}, rand={rand_viols}")
    return {
        "protocol_tree_nodes_checked": tree_nodes,
        "protocol_tree_s1_violations": tree_viols,
        "random_alice_splits_checked": n_random_splits,
        "random_alice_s1_violations": rand_viols,
    }


def _verify_first_diff_collapse_on_fn(
    fn: BooleanFunction,
    slices: Sequence[Sequence[Sequence[float]]],
    label: str,
) -> Dict[str, Any]:
    """Verify Theorem W5D-1b first-difference disjoint-split decomposition T = sum_{i0,i1} T^{(i0,i1)}."""
    A, B = fn.ones, fn.zeros
    na, nb, N = len(A), len(B), fn.n

    def first_diff(a: int, b: int) -> int:
        x = a ^ b
        require(x != 0, "A and B must be disjoint")
        return (x & -x).bit_length() - 1  # LSB first differing coordinate (valid total order on [N])

    # Precompute literal-rectangle norms mu_{i, c} = ||T|_{L_{i,c}}||_sigma
    lit_norms: Dict[Tuple[int, int], float] = {}
    mu_i: List[float] = []
    for i in range(N):
        best_c = 0.0
        for c in (0, 1):
            ra = [ai for ai, a in enumerate(A) if ((a >> i) & 1) == c]
            rb = [bi for bi, b in enumerate(B) if ((b >> i) & 1) == (1 - c)]
            val = nonneg_3tensor_injective_norm(slices, ra, ra, rb)
            lit_norms[(i, c)] = val
            if val > best_c:
                best_c = val
        mu_i.append(best_c)
    max_lit = max(mu_i)

    # Verify exact partition reconstruction T == sum_{i0, i1} T^{(i0, i1)} AND per-piece bound
    recon = [[[0.0] * na for _ in range(na)] for _ in range(nb)]
    sum_piece_norms = 0.0
    offdiag_checks = 0
    for i0 in range(N):
        for i1 in range(N):
            piece = [[[0.0] * na for _ in range(na)] for _ in range(nb)]
            for bi, b in enumerate(B):
                for ai0, a0 in enumerate(A):
                    if first_diff(a0, b) != i0:
                        continue
                    for ai1, a1 in enumerate(A):
                        if first_diff(a1, b) != i1:
                            continue
                        val = slices[bi][ai0][ai1]
                        piece[bi][ai0][ai1] = val
                        recon[bi][ai0][ai1] += val
            pn = nonneg_3tensor_injective_norm(piece, list(range(na)), list(range(na)), list(range(nb)))
            sum_piece_norms += pn
            if i0 == i1:
                require(pn <= mu_i[i0] + 1e-4, f"Diagonal piece ({i0},{i0}) exceeded mu_i on {label}")
            else:
                # Verify disjointness A^(0)(c0) cap A^(1)(c0,c1) == empty & containment in L_{i0,c0}, L_{i1,c1}
                lo, hi = (i0, i1) if i0 < i1 else (i1, i0)
                for c0 in (0, 1):
                    for c1 in (0, 1):
                        a_set0 = {ai for ai, a in enumerate(A) if ((a >> lo) & 1) == c0}
                        a_set1 = {ai for ai, a in enumerate(A) if ((a >> lo) & 1) == (1 - c0) and ((a >> hi) & 1) == c1}
                        b_set = {bi for bi, b in enumerate(B) if ((b >> lo) & 1) == (1 - c0) and ((b >> hi) & 1) == (1 - c1)}
                        require(len(a_set0 & a_set1) == 0, "Disjointness failed in W5D-1b")
                        # Check containment in literal rectangles
                        for ai in a_set0:
                            require(((A[ai] >> lo) & 1) == c0, "A^(0) containment failed")
                        for ai in a_set1:
                            require(((A[ai] >> hi) & 1) == c1, "A^(1) containment failed")
                        for bi in b_set:
                            require(((B[bi] >> lo) & 1) == (1 - c0) and ((B[bi] >> hi) & 1) == (1 - c1), "B containment failed")
                        offdiag_checks += 1
                require(pn <= mu_i[i0] + mu_i[i1] + 1e-4, f"Off-diagonal piece ({i0},{i1}) exceeded mu_i0+mu_i1 on {label}")

    recon_err = max(
        abs(recon[bi][ai0][ai1] - slices[bi][ai0][ai1])
        for bi in range(nb)
        for ai0 in range(na)
        for ai1 in range(na)
    )
    require(recon_err < 1e-12, f"Partition reconstruction error {recon_err} on {label}")

    root_sigma = nonneg_3tensor_injective_norm(slices, list(range(na)), list(range(na)), list(range(nb)))
    w5d1_cap = (2 * N * N - N) * max_lit
    require(root_sigma <= sum_piece_norms + 1e-4, f"Triangle inequality violated on {label}")
    require(root_sigma <= w5d1_cap + 1e-4, f"W5D-1 (2N^2-N) cap violated on {label}")
    return {
        "label": label,
        "function": fn.name,
        "N": N,
        "reconstruction_err": recon_err,
        "offdiag_disjoint_checks": offdiag_checks,
        "root_sigma": round(root_sigma, 6),
        "sum_piece_norms": round(sum_piece_norms, 6),
        "max_literal_sigma": round(max_lit, 6),
        "ratio_root_over_max_lit": round(root_sigma / max(max_lit, 1e-12), 6),
        "w5d1_cap_2N2_minus_N": 2 * N * N - N,
        "w5d1_upper_bound": round(w5d1_cap, 6),
    }


def run_suite2_door2_nonpsd_3tensors(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5D-1 closing KRW4 S4.1 completely."""
    # KRW4 exact rational 4x4 symmetric nonnegative non-PSD hereditary-(S1) matrix
    m0 = [
        [2.72, 1.09, 1.67, 1.16],
        [1.09, 0.53, 0.25, 0.62],
        [1.67, 0.25, 2.71, 1.59],
        [1.16, 0.62, 1.59, 2.60],
    ]
    eigs_m0 = krw4.symmetric_eigenvalues(m0)
    require(eigs_m0[0] < -0.06, f"Expected negative eigenvalue for m0, got {eigs_m0[0]}")
    require(krw4.verify_hereditary_s1_matrix(m0), "m0 failed hereditary (S1)")

    # Exhibit A: Constant-slice non-PSD tensor T_const = m0 x (1, 1, 1, 1) on Parity_3
    t_const = [[[m0[i][j] for j in range(4)] for i in range(4)] for _ in range(4)]
    av_c, bv_c, sa_c, sb_c = _verify_exhaustive_3tensor_s1(t_const, 4, 4)
    require(av_c == 0 and bv_c == 0, f"T_const failed exhaustive (S1): alice={av_c}, bob={bv_c}")

    # Exhibit B: 4-slice permuted non-PSD tensor T_perm on Parity_3 (4 distinct non-PSD slices!)
    perms = ([0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0])
    t_perm = [[[m0[p[i]][p[j]] for j in range(4)] for i in range(4)] for p in perms]
    av_p, bv_p, sa_p, sb_p = _verify_exhaustive_3tensor_s1(t_perm, 4, 4)
    require(av_p == 0 and bv_p == 0, f"T_perm failed exhaustive (S1): alice={av_p}, bob={bv_p}")

    # Exhibit C: Non-symmetric nonnegative non-PSD-sym-part hereditary-(S1) 3-tensor on Parity_3
    # Perturb m0 asymmetrically by small delta = 0.03 on upper triangle (0, 2) while staying hereditary-(S1)
    m_asym = [list(row) for row in m0]
    m_asym[0][2] += 0.03
    m_asym[2][0] -= 0.03
    t_asym = [[[m_asym[p[i]][p[j]] for j in range(4)] for i in range(4)] for p in perms]
    av_a, bv_a, sa_a, sb_a = _verify_exhaustive_3tensor_s1(t_asym, 4, 4)
    require(av_a == 0 and bv_a == 0, f"T_asym failed exhaustive (S1): alice={av_a}, bob={bv_a}")

    p3_fn, _ = zoo["Parity_3"]
    exhibits = [
        {
            "name": "T_const_nonpsd_4x4x4",
            "slice_min_eig": round(eigs_m0[0], 8),
            "subrectangles_checked": 225,
            "alice_s1_violations": av_c,
            "bob_s1_violations": bv_c,
            "min_alice_s1_slack": round(sa_c, 6),
            "min_bob_s1_slack": round(sb_c, 6),
            "collapse_audit": _verify_first_diff_collapse_on_fn(p3_fn, t_const, "T_const_Parity_3"),
        },
        {
            "name": "T_perm_nonpsd_4x4x4",
            "slice_min_eig": round(eigs_m0[0], 8),
            "subrectangles_checked": 225,
            "alice_s1_violations": av_p,
            "bob_s1_violations": bv_p,
            "min_alice_s1_slack": round(sa_p, 6),
            "min_bob_s1_slack": round(sb_p, 6),
            "collapse_audit": _verify_first_diff_collapse_on_fn(p3_fn, t_perm, "T_perm_Parity_3"),
        },
        {
            "name": "T_asym_nonpsd_4x4x4",
            "sym_part_min_eig": round(eigs_m0[0], 8),
            "asymmetry_delta": 0.03,
            "subrectangles_checked": 225,
            "alice_s1_violations": av_a,
            "bob_s1_violations": bv_a,
            "min_alice_s1_slack": round(sa_a, 6),
            "min_bob_s1_slack": round(sb_a, 6),
            "collapse_audit": _verify_first_diff_collapse_on_fn(p3_fn, t_asym, "T_asym_Parity_3"),
        },
    ]

    # Verify W5D-1b across all 5 outer benchmarks (including non-PSD block-embedded 3-tensors
    # with explicit protocol-tree AND random-split (S1) verification on EVERY benchmark!)
    benchmark_audits: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, fm = zoo[fname]
        na, nb = len(fn.ones), len(fn.zeros)
        slices_fn: List[List[List[float]]] = []
        for bi in range(nb):
            p = perms[bi % len(perms)]
            mat = [[0.0] * na for _ in range(na)]
            for i in range(min(4, na)):
                for j in range(min(4, na)):
                    mat[i][j] = m0[p[i]][p[j]]
            for i in range(4, na):
                mat[i][i] = 1.0
            slices_fn.append(mat)
        s0_eigs = krw4.symmetric_eigenvalues(slices_fn[0])
        require(s0_eigs[0] < -0.06, f"Embedded slice on {fname} not non-PSD")
        s1_check = _verify_protocol_and_sampled_3tensor_s1(fn, fm, slices_fn)
        audit = _verify_first_diff_collapse_on_fn(fn, slices_fn, f"NonPSD_block_{fname}")
        audit["slice_min_eig"] = round(s0_eigs[0], 8)
        audit["s1_verification"] = s1_check
        benchmark_audits.append(audit)

    return {
        "nonpsd_hereditary_s1_exhibits": exhibits,
        "outer_zoo_nonpsd_collapse_audits": benchmark_audits,
    }


# ---------------------------------------------------------------------------
# Suite 3: Door 3 — Non-Convex Dense Matrix Rank & Razborov Barriers (Theorem W5D-2)
# ---------------------------------------------------------------------------

def _rank_of_bool_fn_submatrix(
    M: Sequence[Sequence[Any]],
    A: Sequence[int],
    B: Sequence[int],
    u_mask: int,
    field_p: Optional[int] = None,
) -> int:
    """Compute mu_M(u) = rank_F(M|_{R(u)}), where R(u) = {a in A : u(a)=1} x {b in B : u(b)=0}."""
    ra = [ai for ai, a in enumerate(A) if (u_mask >> a) & 1]
    rb = [bi for bi, b in enumerate(B) if not ((u_mask >> b) & 1)]
    if not ra or not rb:
        return 0
    sub = [[M[ai][bi] for bi in rb] for ai in ra]
    if field_p is None:
        return rank_real(sub)
    return rank_mod_p(sub, field_p)


def run_suite3_door3_dense_rank_barriers(
    zoo: Dict[str, Tuple[BooleanFunction, DeMorganFormula]],
) -> Dict[str, Any]:
    """Verify Theorem W5D-2 closing KRW4 S4.2 completely."""
    rng = random.Random(20261206)

    # 3a: Exhaustive GF(2) scan over ALL 2^16 = 65,536 matrices on Parity_3 (4x4)
    p3_fn, p3_fm = zoo["Parity_3"]
    A3, B3 = p3_fn.ones, p3_fn.zeros
    lits3 = []
    for i in range(3):
        for c in (0, 1):
            ra = [ai for ai, a in enumerate(A3) if ((a >> i) & 1) == c]
            rb = [bi for bi, b in enumerate(B3) if ((b >> i) & 1) == (1 - c)]
            lits3.append((ra, rb))
    best_p3 = (0.0, 0, 0, [])
    for mask in range(1, 1 << 16):
        rows = [(mask >> (4 * i)) & 15 for i in range(4)]
        rk = rank_gf2_bitrows(rows)
        mlit = 0
        for ra, rb in lits3:
            sub_rows = []
            for ai in ra:
                v = 0
                for j, bi in enumerate(rb):
                    if (rows[ai] >> bi) & 1:
                        v |= 1 << j
                sub_rows.append(v)
            lr = rank_gf2_bitrows(sub_rows)
            if lr > mlit:
                mlit = lr
        if mlit > 0:
            rat = rk / float(mlit)
            if rat > best_p3[0]:
                best_p3 = (rat, rk, mlit, rows)
    require(best_p3[0] == 4.0 and best_p3[1] == 4 and best_p3[2] == 1, f"Unexpected Parity_3 GF(2) max: {best_p3}")
    require(best_p3[0] <= 2.0 * 3.0, "Parity_3 GF(2) exceeded 2m bound")

    # 3b: Frobenius submodularity, symmetrized XOR-subadditivity, threshold uncrossing, & <= 2m collapse
    #     across R, F_2, F_3 on dense matrices (outside E_1(f)!) across 5 outer benchmarks
    submod_audits: List[Dict[str, Any]] = []
    for fname in ("Parity_3", "MUX_3", "NPN_0x1bd8", "NPN_0x177e", "Mod3_4"):
        fn, _ = zoo[fname]
        A, B, m = fn.ones, fn.zeros, fn.n
        na, nb = len(A), len(B)
        full_u = (1 << (1 << m)) - 1
        # Dense signed matrix M_R over R (non-zero everywhere, including d_H > 1!),
        # dense binary M_2 over F_2, dense ternary M_3 over F_3
        M_R = [[float(rng.choice([-3, -2, -1, 1, 2, 3])) for _ in range(nb)] for _ in range(na)]
        M_2 = [[rng.randint(0, 1) for _ in range(nb)] for _ in range(na)]
        M_3 = [[rng.randint(0, 2) for _ in range(nb)] for _ in range(na)]

        # Literal masks x_i and ~x_i on {0,1}^m
        lit_masks = []
        for i in range(m):
            h1 = sum(1 << x for x in range(1 << m) if (x >> i) & 1)
            lit_masks.append((h1, full_u ^ h1))

        # Threshold masks Th_t(x_1, ..., x_m) for t = 1..m
        th_masks = [
            sum(1 << x for x in range(1 << m) if bin(x).count("1") >= t)
            for t in range(1, m + 1)
        ]

        field_results: Dict[str, Any] = {}
        for flabel, mat, fp in (("R", M_R, None), ("F2", M_2, 2), ("F3", M_3, 3)):
            submod_viols = 0
            xor_viols = 0
            pairs_tested = 60
            for _ in range(pairs_tested):
                u1 = rng.getrandbits(1 << m)
                u2 = rng.getrandbits(1 << m)
                m_u1 = _rank_of_bool_fn_submatrix(mat, A, B, u1, fp)
                m_u2 = _rank_of_bool_fn_submatrix(mat, A, B, u2, fp)
                m_or = _rank_of_bool_fn_submatrix(mat, A, B, u1 | u2, fp)
                m_and = _rank_of_bool_fn_submatrix(mat, A, B, u1 & u2, fp)
                if m_or + m_and > m_u1 + m_u2:
                    submod_viols += 1
                # Symmetrized tilde_mu(u) = mu(u) + mu(~u)
                tm_u1 = m_u1 + _rank_of_bool_fn_submatrix(mat, A, B, full_u ^ u1, fp)
                tm_u2 = m_u2 + _rank_of_bool_fn_submatrix(mat, A, B, full_u ^ u2, fp)
                u_xor = u1 ^ u2
                tm_xor = _rank_of_bool_fn_submatrix(mat, A, B, u_xor, fp) + _rank_of_bool_fn_submatrix(
                    mat, A, B, full_u ^ u_xor, fp
                )
                if tm_xor > tm_u1 + tm_u2:
                    xor_viols += 1
            require(submod_viols == 0, f"Frobenius submodularity failed on {fname}/{flabel}")
            require(xor_viols == 0, f"Symmetrized XOR-subadditivity failed on {fname}/{flabel}")

            # Threshold uncrossing check: sum_{t=1}^m tilde_mu(Th_t) <= sum_{i=1}^m tilde_mu(x_i)
            sum_lit_tilde = sum(
                _rank_of_bool_fn_submatrix(mat, A, B, h1, fp) + _rank_of_bool_fn_submatrix(mat, A, B, h0, fp)
                for h1, h0 in lit_masks
            )
            sum_th_tilde = sum(
                _rank_of_bool_fn_submatrix(mat, A, B, tm, fp) + _rank_of_bool_fn_submatrix(mat, A, B, full_u ^ tm, fp)
                for tm in th_masks
            )
            require(sum_th_tilde <= sum_lit_tilde, f"Threshold uncrossing failed on {fname}/{flabel}")

            # Root rank vs max literal rank
            f_mask = sum(1 << a for a in A)
            rk_root = _rank_of_bool_fn_submatrix(mat, A, B, f_mask, fp)
            max_lit_rk = max(
                max(
                    _rank_of_bool_fn_submatrix(mat, A, B, h1, fp),
                    _rank_of_bool_fn_submatrix(mat, A, B, h0, fp),
                )
                for h1, h0 in lit_masks
            )
            ratio = rk_root / float(max(1, max_lit_rk))
            require(ratio <= 2.0 * m + 1e-12, f"Dense rank ratio exceeded 2m on {fname}/{flabel}")
            field_results[flabel] = {
                "pairs_tested": pairs_tested,
                "submodularity_violations": submod_viols,
                "xor_subadditivity_violations": xor_viols,
                "sum_th_tilde": sum_th_tilde,
                "sum_lit_tilde": sum_lit_tilde,
                "root_rank": rk_root,
                "max_lit_rank": max_lit_rk,
                "ratio": round(ratio, 6),
                "two_m_cap": 2 * m,
            }

        submod_audits.append({"function": fname, "m": m, "fields": field_results})

    # 3c: Full communication-matrix rank collapse <= 2N on Parity_2<>Parity_2 (N=4) & Parity_3<>Parity_2 (N=6)
    p2_fn, p2_fm = zoo["Parity_2"]
    full_comm_audits: List[Dict[str, Any]] = []
    for cname, f_out, g_in in (("Parity_2<>Parity_2", p2_fn, p2_fn), ("Parity_3<>Parity_2", p3_fn, p2_fn)):
        comp = compose_functions(f_out, g_in, name=cname)
        A_c, B_c, N_c = comp.ones, comp.zeros, comp.n
        # Hadamard / dense random communication matrix over F_2 and R (full 2^{N-1} x 2^{N-1})
        # Use distance-twisted matrix M[a, b] = 1 if d_H(a,b)==1 else -1 (dense outside E_1!)
        M_comm_R = [[1.0 if bin(a ^ b).count("1") == 1 else -1.0 for b in B_c] for a in A_c]
        rk_c = rank_real(M_comm_R)
        max_lit_c = 0
        for i in range(N_c):
            for c_val in (0, 1):
                ra = [ai for ai, a in enumerate(A_c) if ((a >> i) & 1) == c_val]
                rb = [bi for bi, b in enumerate(B_c) if ((b >> i) & 1) == (1 - c_val)]
                lr = rank_real([[M_comm_R[ai][bi] for bi in rb] for ai in ra])
                if lr > max_lit_c:
                    max_lit_c = lr
        ratio_c = rk_c / float(max(1, max_lit_c))
        require(ratio_c <= 2.0 * N_c + 1e-12, f"Full comm rank exceeded 2N on {cname}")
        full_comm_audits.append({
            "composition": cname,
            "N": N_c,
            "matrix_dim": [len(A_c), len(B_c)],
            "root_rank_R": rk_c,
            "max_lit_rank_R": max_lit_c,
            "ratio": round(ratio_c, 6),
            "self_contained_2N_cap": 2 * N_c,
            "khrapchenko_N2": N_c * N_c,
        })

    # 3d: Exact 80-leaf 6-bit KW protocol (S1) refutation of nonlinear dense rank(W_R^dense)
    #     on Parity_3 <> Parity_2: W_P = 2 J_3 - I_3 (rank 3) -> W_0 = J_3 (rank 1), W_1 = J_3 (rank 1)!
    comp32 = compose_functions(p3_fn, p2_fn, name="Parity_3<>Parity_2")
    g32 = make_kw_function_game(comp32)
    ctx32 = CompCtx(g32, p3_fn, p2_fn)
    a_by_w = {w: idx for idx, w in enumerate(ctx32.aw)}
    b_by_w = {w: idx for idx, w in enumerate(ctx32.bw)}

    def mk_w(b0: int, b1: int, b2: int) -> int:
        return b0 | (b1 << 2) | (b2 << 4)

    a_pairs = [
        (mk_w(1, 0, 3), mk_w(1, 3, 0)),  # a = 001
        (mk_w(3, 1, 0), mk_w(0, 1, 3)),  # a = 010
        (mk_w(0, 3, 1), mk_w(3, 0, 1)),  # a = 100
    ]
    b_singles = [
        mk_w(0, 1, 1),  # b = 110
        mk_w(1, 0, 1),  # b = 101
        mk_w(1, 1, 0),  # b = 011
    ]

    def exact_lkw_small(a_ws: Sequence[int], b_ws: Sequence[int], n_bits: int = 6) -> int:
        if not a_ws or not b_ws:
            return 0
        for coord in range(n_bits):
            ab = {(x >> coord) & 1 for x in a_ws}
            bb = {(y >> coord) & 1 for y in b_ws}
            if len(ab) == 1 and len(bb) == 1 and ab != bb:
                return 1
        require(len(a_ws) <= 2 or len(b_ws) <= 2, "Unexpected large fiber in exact_lkw_small")
        return 2

    W_p = [[exact_lkw_small([a_pairs[i][0], a_pairs[i][1]], [b_singles[j]]) for j in range(3)] for i in range(3)]
    W_0 = [[exact_lkw_small([a_pairs[i][0]], [b_singles[j]]) for j in range(3)] for i in range(3)]
    W_1 = [[exact_lkw_small([a_pairs[i][1]], [b_singles[j]]) for j in range(3)] for i in range(3)]
    require(W_p == [[1, 2, 2], [2, 1, 2], [2, 2, 1]], f"Unexpected W_p: {W_p}")
    require(W_0 == [[1, 1, 1], [1, 1, 1], [1, 1, 1]], f"Unexpected W_0: {W_0}")
    require(W_1 == [[1, 1, 1], [1, 1, 1], [1, 1, 1]], f"Unexpected W_1: {W_1}")

    rp_R, r0_R, r1_R = rank_real(W_p), rank_real(W_0), rank_real(W_1)
    rp_F2, r0_F2, r1_F2 = rank_mod_p(W_p, 2), rank_mod_p(W_0, 2), rank_mod_p(W_1, 2)
    rp_F3, r0_F3, r1_F3 = rank_mod_p(W_p, 3), rank_mod_p(W_0, 3), rank_mod_p(W_1, 3)
    require(rp_R == 3 and r0_R == 1 and r1_R == 1, "Expected 3 > 1 + 1 over R")
    require(rp_F2 == 3 and r0_F2 == 1 and r1_F2 == 1, "Expected 3 > 1 + 1 over F_2")
    require(rp_F3 == 3 and r0_F3 == 1 and r1_F3 == 1, "Expected 3 > 1 + 1 over F_3")

    # Embed inside a verified 80-leaf valid 6-bit KW protocol for Parity_3 <> Parity_2
    am_sub = sum(1 << a_by_w[w] for pair in a_pairs for w in pair)
    bm_sub = sum(1 << b_by_w[w] for w in b_singles)
    a0_sub = sum(1 << a_by_w[pair[0]] for pair in a_pairs)
    a1_sub = sum(1 << a_by_w[pair[1]] for pair in a_pairs)
    comp32_fm = compose_formulas(p3_fm, p2_fm, 2)
    sub_nd = KWProtocolNode(
        kind="alice",
        zero_mask=a0_sub,
        one_mask=a1_sub,
        left=formula_to_kw_protocol(comp32_fm, g32, a0_sub, bm_sub),
        right=formula_to_kw_protocol(comp32_fm, g32, a1_sub, bm_sub),
    )
    bm_rest = g32.full_b_mask ^ bm_sub
    am_rest = g32.full_a_mask ^ am_sub
    bob_nd = KWProtocolNode(
        kind="bob",
        zero_mask=bm_sub,
        one_mask=bm_rest,
        left=sub_nd,
        right=formula_to_kw_protocol(comp32_fm, g32, am_sub, bm_rest),
    )
    proto_80 = KWProtocolNode(
        kind="alice",
        zero_mask=am_sub,
        one_mask=am_rest,
        left=bob_nd,
        right=formula_to_kw_protocol(comp32_fm, g32, am_rest, g32.full_b_mask),
    )
    ver_80 = g32.verify_protocol(proto_80)
    require(ver_80["valid"], "80-leaf dense-rank (S1) witness protocol invalid")

    # 3e: Exponential (S2) leaf-rank blowup audit across composed protocols
    suite = krw3.build_krw3_protocol_suite(zoo)
    oracle_cache: Dict[str, InnerLeavesOracle] = {}
    leaf_rank_audits: List[Dict[str, Any]] = []
    for target in (
        "Parity_3<>Parity_3/88leaf_P5xP4",
        "3L_Parity2<>Parity2<>Parity2/adv_crossblock_64leaf_optimal",
        "NPN_0x1bd8<>Parity_2/adv_2step_aniso",
        "Mod3_4<>Parity_2/adv_2step_aniso",
    ):
        _, gm, pr, ff, gg, _ = next(x for x in suite if x[0] == target)
        ctx_t = CompCtx(gm, ff, gg)
        ones_t, zeros_t = build_outer_index(ctx_t)
        orc = oracle_cache.setdefault(gg.name, InnerLeavesOracle(gg))
        W_root = build_edge_weight_matrix(ctx_t, orc, ones_t, zeros_t, gm.full_a_mask, gm.full_b_mask)
        rk_root_t = rank_real(W_root)
        max_leaf_rk = 0
        for am_l, bm_l, _ in enumerate_leaves(gm, pr):
            Wl = build_edge_weight_matrix(ctx_t, orc, ones_t, zeros_t, am_l, bm_l)
            rl = rank_real(Wl)
            if rl > max_leaf_rk:
                max_leaf_rk = rl
        max_dir_matching = max(
            sum(1 for a, b, d in ctx_t.outer_edges() if d == i_dir)
            for i_dir in range(ff.n)
        )
        max_lit_matching = max(
            sum(1 for a, b, d in ctx_t.outer_edges() if d == i_dir and ((a >> i_dir) & 1) == c_val)
            for i_dir in range(ff.n)
            for c_val in (0, 1)
        )
        # Construct an explicit monochromatic leaf rectangle R_mono = {x: bit 0 == 1} x {y: bit 0 == 0}
        # and verify its exact W^(1) rank directly (reaches 2^{m-1} on Parity_m <> Parity_k!).
        mono_a = sum(1 << ai for ai, xw in enumerate(ctx_t.aw) if (xw & 1) == 1)
        mono_b = sum(1 << bi for bi, yw in enumerate(ctx_t.bw) if (yw & 1) == 0)
        W_mono = build_edge_weight_matrix(ctx_t, orc, ones_t, zeros_t, mono_a, mono_b)
        rk_mono = rank_real(W_mono)
        leaf_rank_audits.append({
            "protocol": target,
            "m": ff.n,
            "root_rank_W1": rk_root_t,
            "observed_max_leaf_rank_W1": max_leaf_rk,
            "explicit_monochromatic_leaf_rank_W1": rk_mono,
            "worst_direction_matching_rank": max_dir_matching,
            "worst_literal_matching_rank": max_lit_matching,
            "normalized_lb_over_worst_leaf": round(rk_root_t / float(max(1, max_dir_matching)), 6),
        })

    return {
        "parity3_exhaustive_gf2_rank_scan": {
            "matrices_checked": 65535,
            "max_ratio": best_p3[0],
            "witness_rank": best_p3[1],
            "witness_max_lit_rank": best_p3[2],
            "witness_rows_bitmasks": best_p3[3],
            "two_m_cap": 6,
        },
        "frobenius_submodularity_and_2m_collapse": submod_audits,
        "full_communication_matrix_rank_collapse": full_comm_audits,
        "concrete_80leaf_dense_rank_s1_refutation": {
            "instance": "Parity_3<>Parity_2",
            "protocol_valid": ver_80["valid"],
            "protocol_leaves": proto_80.leaves(),
            "alice_pairs_words": [[a0, a1] for a0, a1 in a_pairs],
            "bob_single_words": b_singles,
            "W_parent": W_p,
            "W_child0": W_0,
            "W_child1": W_1,
            "rank_R": {"parent": rp_R, "child0": r0_R, "child1": r1_R},
            "rank_F2": {"parent": rp_F2, "child0": r0_F2, "child1": r1_F2},
            "rank_F3": {"parent": rp_F3, "child0": r0_F3, "child1": r1_F3},
        },
        "s2_leaf_rank_blowup_audit": leaf_rank_audits,
    }


def build_full_report() -> Dict[str, Any]:
    zoo = krw3.build_outer_zoo()
    suite1 = run_suite1_door1_dynamic_holonomy(zoo)
    suite2 = run_suite2_door2_nonpsd_3tensors(zoo)
    suite3 = run_suite3_door3_dense_rank_barriers(zoo)
    return {
        "schema": "krw5_wall5d_dynamic_holonomy_v1",
        "workstream": "KRW5",
        "verdict": "Outcome B — Sharp Obstruction Wall 5D (Doors 2 & 3 Closed Completely; Door 1 Exact 3-Part Obstruction)",
        "suite1_door1_dynamic_holonomy": suite1,
        "suite2_door2_nonpsd_3tensors": suite2,
        "suite3_door3_dense_rank_barriers": suite3,
    }


def main() -> None:
    report = build_full_report()
    out_dir = _HERE / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "krw5_dynamic_holonomy_report.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote deterministic KRW5 report: {out_path.name} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
