#!/usr/bin/env python3
"""KRW2 / O1-ST: PAC-Bayes single-trajectory (PB-ST) laboratory.

Pure stdlib, `python3 -B -O` safe: zero `assert` statements (explicit `require`).

Dictionary (draft `krw2-o1st-pacbayes-attack.md` §1):
  prior      pi_ab   = U(A_a) x U(B_b)            product outer-edge fiber prior (WF1 `IsFullSupportPrior`)
  coupled    pi^c_ab = pi_ab( . | S_c)            S_c = {g(X_r)=g(Y_r) => X_r = Y_r}  (P1 `M_compat` domain)
  posterior  Q_v     = prior( . | R_v)            Bayesian conditioning on the transcript rectangle
  KL(Q_v || prior) = log2 1/prior(R_v)            (exact; WF1 `kl_dirac_eq_log_inv` generalised)

Checks implemented (each one an executable recognition of a draft statement):
  * B1  conditioning ceiling: max literal-rectangle mass >= 1/(2N) (std) for pi, pi^c, uniform.
  * B2  ledger identity  log 1/pi^c(R) = log 1/pi(R) + log 1/Ov(R) - B_diag   (exact Fractions).
  * B3  product-compatibility rigidity on every protocol node rectangle + mass bound 2^{-2 B_diag}.
  * W1  product-conditioning heavy walk     (Branch A: may end in a false-block leaf).
  * W2  coupled-conditioning heavy walk     (Branch B: always legit; meters cross-party MI).
  * W3  anti-separation (AS) dodge walk     (product posterior, heaviest AS-preserving child).
  * FREE-DODGE: does a root-to-legit-leaf path exist with every step keeping >= 1/2 of the
    speaker's fiber mass (<= 1 bit of KL per step)?  Computed exactly by DP per outer edge.
  * False-block mass profile F_ab = sum_{false leaves} pi_ab(R_l) per outer edge.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))

from kw_solver import (  # noqa: E402  read-only import of landed KRW1 lab
    BooleanFunction,
    KWGame,
    KWProtocolNode,
    require,
)


# ---------------------------------------------------------------------------
# Composition context
# ---------------------------------------------------------------------------

class CompCtx:
    """Precomputed block structure of KW_{f<>g} for walks and fiber masses."""

    def __init__(self, game: KWGame, f: BooleanFunction, g: BooleanFunction) -> None:
        require(game.alice_words is not None and game.bob_words is not None, "game lacks words")
        self.game, self.f, self.g = game, f, g
        self.m, self.k = f.n, g.n
        self.N = self.m * self.k
        self.bm = (1 << self.k) - 1
        self.aw: Tuple[int, ...] = tuple(game.alice_words)
        self.bw: Tuple[int, ...] = tuple(game.bob_words)
        gt = g.tt
        self.a_outer = [self._outer(x) for x in self.aw]
        self.b_outer = [self._outer(y) for y in self.bw]
        self.g_sizes = (len(g.zeros), len(g.ones))
        # fiber masks
        self.a_fiber: Dict[int, int] = {}
        for idx, a in enumerate(self.a_outer):
            self.a_fiber[a] = self.a_fiber.get(a, 0) | (1 << idx)
        self.b_fiber: Dict[int, int] = {}
        for idx, b in enumerate(self.b_outer):
            self.b_fiber[b] = self.b_fiber.get(b, 0) | (1 << idx)
        del gt

    def _outer(self, w: int) -> int:
        o = 0
        for r in range(self.m):
            if self.g.tt[(w >> (r * self.k)) & self.bm]:
                o |= 1 << r
        return o

    def block(self, w: int, r: int) -> int:
        return (w >> (r * self.k)) & self.bm

    def outer_edges(self) -> List[Tuple[int, int, int]]:
        """All (a, b, i) with f(a)=1, f(b)=0, b = a xor e_i."""
        out = []
        for a in range(1 << self.m):
            if not self.f.tt[a]:
                continue
            for i in range(self.m):
                b = a ^ (1 << i)
                if not self.f.tt[b]:
                    out.append((a, b, i))
        return out

    def b_diag_bits(self, a: int, i: int) -> float:
        return sum(math.log2(self.g_sizes[(a >> r) & 1]) for r in range(self.m) if r != i)


def iter_indices(mask: int):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


# ---------------------------------------------------------------------------
# Masses under the product and coupled priors
# ---------------------------------------------------------------------------

def side_key(w: int, i: int, k: int) -> int:
    """Word with block i erased (the side-block vector z)."""
    return w & ~(((1 << k) - 1) << (i * k))


def coupled_count(ctx: CompCtx, am: int, bm: int, i: int) -> int:
    """#{(X,Y) in am x bm : X_{-i} = Y_{-i}} (pairs of S_c inside a single outer edge fiber)."""
    cnt: Dict[int, int] = {}
    for bi in iter_indices(bm):
        key = side_key(ctx.bw[bi], i, ctx.k)
        cnt[key] = cnt.get(key, 0) + 1
    tot = 0
    for ai in iter_indices(am):
        tot += cnt.get(side_key(ctx.aw[ai], i, ctx.k), 0)
    return tot


def coupled_mi_bits(ctx: CompCtx, am: int, bm: int, i: int) -> float:
    """Mutual information I(X;Y) under the uniform law on S_c-pairs inside am x bm."""
    byk: Dict[int, List[int]] = {}
    for bi in iter_indices(bm):
        byk.setdefault(side_key(ctx.bw[bi], i, ctx.k), []).append(bi)
    pairs = 0
    a_deg: List[int] = []
    b_deg: Dict[int, int] = {}
    for ai in iter_indices(am):
        lst = byk.get(side_key(ctx.aw[ai], i, ctx.k), [])
        if lst:
            a_deg.append(len(lst))
            pairs += len(lst)
            for bi in lst:
                b_deg[bi] = b_deg.get(bi, 0) + 1
    if pairs == 0:
        return 0.0
    hxy = math.log2(pairs)
    hx = -sum((d / pairs) * math.log2(d / pairs) for d in a_deg)
    hy = -sum((d / pairs) * math.log2(d / pairs) for d in b_deg.values())
    return max(0.0, hx + hy - hxy)


# ---------------------------------------------------------------------------
# Protocol tree utilities
# ---------------------------------------------------------------------------

def children(node: KWProtocolNode, am: int, bm: int) -> List[Tuple[KWProtocolNode, int, int]]:
    require(node.left is not None and node.right is not None, "internal node lacks children")
    if node.kind == "alice":
        return [(node.left, am & node.zero_mask, bm), (node.right, am & node.one_mask, bm)]
    return [(node.left, am, bm & node.zero_mask), (node.right, am, bm & node.one_mask)]


def enumerate_leaves(game: KWGame, proto: KWProtocolNode) -> List[Tuple[int, int, int]]:
    out: List[Tuple[int, int, int]] = []

    def rec(nd: KWProtocolNode, am: int, bm: int) -> None:
        if am == 0 or bm == 0:
            return
        if nd.kind == "leaf":
            require(nd.output_idx is not None, "leaf lacks output")
            out.append((am, bm, nd.output_idx))
            return
        for ch, ca, cb in children(nd, am, bm):
            rec(ch, ca, cb)

    rec(proto, game.full_a_mask, game.full_b_mask)
    return out


def enumerate_nodes(game: KWGame, proto: KWProtocolNode) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []

    def rec(nd: KWProtocolNode, am: int, bm: int) -> None:
        if am == 0 or bm == 0:
            return
        out.append((am, bm))
        if nd.kind == "leaf":
            return
        for ch, ca, cb in children(nd, am, bm):
            rec(ch, ca, cb)

    rec(proto, game.full_a_mask, game.full_b_mask)
    return out


# ---------------------------------------------------------------------------
# B1: conditioning ceiling (literal rectangle cover)
# ---------------------------------------------------------------------------

def literal_cover_check(ctx: CompCtx) -> Dict[str, Any]:
    """For uniform, product-edge and coupled-edge priors: max literal-rectangle mass vs 1/(2N)."""
    game = ctx.game
    lits: List[Tuple[int, int]] = []
    for coord in range(ctx.N):
        a1 = a0 = b1 = b0 = 0
        for ai, x in enumerate(ctx.aw):
            if (x >> coord) & 1:
                a1 |= 1 << ai
            else:
                a0 |= 1 << ai
        for bi, y in enumerate(ctx.bw):
            if (y >> coord) & 1:
                b1 |= 1 << bi
            else:
                b0 |= 1 << bi
        lits.append((a1, b0))
        lits.append((a0, b1))
    # cover property (every pair lies in some literal rectangle) is a tautology of KW; we verify
    # the averaging consequence numerically for three priors.
    na, nb = game.num_a, game.num_b
    unif_max = max(a.bit_count() * b.bit_count() for a, b in lits) / (na * nb)
    worst_prod = 1.0
    worst_coup = 1.0
    for a, b, i in ctx.outer_edges():
        fa, fb = ctx.a_fiber.get(a, 0), ctx.b_fiber.get(b, 0)
        if fa == 0 or fb == 0:
            continue
        sa, sb = fa.bit_count(), fb.bit_count()
        pm = max((la & fa).bit_count() * (lb & fb).bit_count() for la, lb in lits) / (sa * sb)
        tot_c = coupled_count(ctx, fa, fb, i)
        cm = max(coupled_count(ctx, la & fa, lb & fb, i) for la, lb in lits) / tot_c
        worst_prod = min(worst_prod, pm)
        worst_coup = min(worst_coup, cm)
    floor = 1.0 / (2 * ctx.N)
    return {
        "N": ctx.N,
        "floor_1_over_2N": round(floor, 6),
        "uniform_max_literal_mass": round(unif_max, 6),
        "min_over_edges_product_max_literal_mass": round(worst_prod, 6),
        "min_over_edges_coupled_max_literal_mass": round(worst_coup, 6),
        "certificate_ceiling_bits": round(math.log2(2 * ctx.N), 6),
        "B1_holds": unif_max >= floor - 1e-12 and worst_prod >= floor - 1e-12 and worst_coup >= floor - 1e-12,
    }


# ---------------------------------------------------------------------------
# B2 ledger identity and B3 rigidity on protocol node rectangles
# ---------------------------------------------------------------------------

def rect_in_Sc_fiber(ctx: CompCtx, am: int, bm: int, i: int) -> bool:
    for ai in iter_indices(am):
        x = ctx.aw[ai]
        for bi in iter_indices(bm):
            if side_key(x, i, ctx.k) != side_key(ctx.bw[bi], i, ctx.k):
                return False
    return True


def rigidity_condition(ctx: CompCtx, am: int, bm: int, i: int) -> bool:
    """B3 condition inside one edge fiber: every agreeing block r != i is one common word."""
    for r in range(ctx.m):
        if r == i:
            continue
        words = {ctx.block(ctx.aw[ai], r) for ai in iter_indices(am)}
        words |= {ctx.block(ctx.bw[bi], r) for bi in iter_indices(bm)}
        if len(words) > 1:
            return False
    return True


def ledger_and_rigidity(ctx: CompCtx, proto: KWProtocolNode, extra_rects: int = 0) -> Dict[str, Any]:
    nodes = enumerate_nodes(ctx.game, proto)
    ledger_checked = 0
    ledger_max_err = Fraction(0)
    cs_checked = 0
    cs_violations = 0
    rig_checked = 0
    rig_violations = 0
    rig_mass_violations = 0
    t2b_violations = 0
    for a, b, i in ctx.outer_edges():
        fa, fb = ctx.a_fiber.get(a, 0), ctx.b_fiber.get(b, 0)
        if fa == 0 or fb == 0:
            continue
        sa, sb = fa.bit_count(), fb.bit_count()
        tot_c = coupled_count(ctx, fa, fb, i)
        pi_Sc = Fraction(tot_c, sa * sb)
        bdiag_exact = Fraction(1, 1)
        for r in range(ctx.m):
            if r != i:
                bdiag_exact *= ctx.g_sizes[(a >> r) & 1]
        if pi_Sc != 1 / bdiag_exact:  # T2b
            t2b_violations += 1
        for am, bm in nodes:
            ra, rb = am & fa, bm & fb
            if ra == 0 or rb == 0:
                continue
            pi_R = Fraction(ra.bit_count() * rb.bit_count(), sa * sb)
            cR = coupled_count(ctx, ra, rb, i)
            if cR > 0:
                pic_R = Fraction(cR, tot_c)
                ov = Fraction(cR, ra.bit_count() * rb.bit_count())
                # multiplicative form of the ledger with T2b substituted: pi^c(R) = pi(R) * Ov(R) * B_diag,
                # B_diag read off g's fiber sizes (NOT from pi(S_c), which would make this a tautology);
                # the error is non-zero unless T2b's pi(S_c) = 1/B_diag holds on this edge.
                err = abs(pic_R - pi_R * ov * bdiag_exact)
                ledger_max_err = max(ledger_max_err, err)
                ledger_checked += 1
                # B8(a) Cauchy-Schwarz exchange inequality: pi(R) >= pi^c(R)^2
                cs_checked += 1
                if pi_R < pic_R * pic_R:
                    cs_violations += 1
            # B3 on small rectangles only (quadratic check)
            if ra.bit_count() * rb.bit_count() <= 4096:
                rig_checked += 1
                inside = rect_in_Sc_fiber(ctx, ra, rb, i)
                cond = rigidity_condition(ctx, ra, rb, i)
                if inside != cond:
                    rig_violations += 1
                if inside and pi_R > Fraction(1, 1) / (bdiag_exact * bdiag_exact):
                    rig_mass_violations += 1
    return {
        "ledger_rects_checked": ledger_checked,
        "ledger_max_abs_error": str(ledger_max_err),
        "ledger_exact": ledger_max_err == 0,
        "T2b_coupled_mass_violations": t2b_violations,
        "cs_exchange_rects_checked": cs_checked,
        "cs_exchange_violations": cs_violations,
        "rigidity_rects_checked": rig_checked,
        "rigidity_iff_violations": rig_violations,
        "rigidity_mass_bound_violations": rig_mass_violations,
    }


# ---------------------------------------------------------------------------
# Walks
# ---------------------------------------------------------------------------

def as_violation(ctx: CompCtx, am: int, bm: int, i: int) -> Optional[Tuple[int, int]]:
    """Return an agreeing (r, j) with X_rj const = e and Y_rj const = 1-e on am x bm (else None)."""
    if am == 0 or bm == 0:
        return None
    for r in range(ctx.m):
        if r == i:
            continue
        for j in range(ctx.k):
            pos = r * ctx.k + j
            xs = {(ctx.aw[ai] >> pos) & 1 for ai in iter_indices(am)}
            if len(xs) != 1:
                continue
            ys = {(ctx.bw[bi] >> pos) & 1 for bi in iter_indices(bm)}
            if len(ys) == 1 and xs != ys:
                return (r, j)
    return None


def leaf_is_legit(ctx: CompCtx, out_idx: int, i: int) -> bool:
    return (out_idx // ctx.k) == i


def walk(ctx: CompCtx, proto: KWProtocolNode, edge: Tuple[int, int, int], policy: str,
         tie_break: str = "left") -> Dict[str, Any]:
    """Single trajectory restricted to the outer edge fiber `edge`.

    Ties between equally heavy children go to the left child (`tie_break="left"`, the default used
    for every stored result) or to the right child (`"right"`).  W1's false-block landings on the
    88-leaf protocol are tie-break artefacts: the right-first walk is legitimate on 12/12 edges."""
    require(tie_break in ("left", "right"), "tie_break must be left or right")
    a, b, i = edge
    am, bm = ctx.a_fiber[a], ctx.b_fiber[b]
    node = proto
    kl = 0.0
    max_step = 0.0
    max_mi = coupled_mi_bits(ctx, am, bm, i) if policy == "coupled" else 0.0
    forced = 0
    depth = 0
    tot_c0 = coupled_count(ctx, am, bm, i)
    while node.kind != "leaf":
        chs = [(ch, ca, cb) for ch, ca, cb in children(node, am, bm) if ca and cb]
        require(len(chs) >= 1, "walk fell off the fiber")
        if policy == "coupled":
            cur = coupled_count(ctx, am, bm, i)
            scored = []
            for ch, ca, cb in chs:
                c = coupled_count(ctx, ca, cb, i)
                if c > 0:
                    scored.append((c / cur, ch, ca, cb))
        else:
            spk_a = node.kind == "alice"
            cur = (am if spk_a else bm).bit_count()
            scored = [(((ca if spk_a else cb).bit_count()) / cur, ch, ca, cb) for ch, ca, cb in chs]
        if policy == "as_dodge":
            ok = [s for s in scored if as_violation(ctx, s[2], s[3], i) is None]
            if not ok:
                forced += 1
                ok = scored
            scored = ok
        if tie_break == "right":
            scored = scored[::-1]
        scored.sort(key=lambda s: -s[0])  # stable: ties keep the order chosen above
        p, node, am, bm = scored[0]
        step = -math.log2(p)
        kl += step
        max_step = max(max_step, step)
        if policy == "coupled":
            max_mi = max(max_mi, coupled_mi_bits(ctx, am, bm, i))
        depth += 1
    require(node.output_idx is not None, "leaf lacks output")
    legit = leaf_is_legit(ctx, node.output_idx, i)
    res = {
        "policy": policy,
        "edge": [a, b, i],
        "leaf_depth": depth,
        "legit_leaf": legit,
        "kl_bits": round(kl, 6),
        "max_step_kl_bits": round(max_step, 6),
        "forced_as_violations": forced,
    }
    if policy == "coupled":
        res["max_cross_party_mi_bits"] = round(max_mi, 6)
        res["leaf_coupled_mass"] = round(coupled_count(ctx, am, bm, i) / tot_c0, 8)
        fa0, fb0 = ctx.a_fiber[a], ctx.b_fiber[b]
        prod_mass = (am.bit_count() / fa0.bit_count()) * (bm.bit_count() / fb0.bit_count())
        res["leaf_product_kl_bits"] = round(-math.log2(prod_mass), 6)
        res["rate2_ok"] = (-math.log2(prod_mass)) <= 2 * depth + 1e-9
    return res


def free_dodge_exists(ctx: CompCtx, proto: KWProtocolNode, edge: Tuple[int, int, int]) -> Dict[str, Any]:
    """Exact DP: is there a path to a legit leaf where each step keeps >= 1/2 of the speaker's fiber mass?

    Also returns the minimax per-step KL over all legit-reaching paths and the min total KL.
    """
    a, b, i = edge

    def rec(nd: KWProtocolNode, am: int, bm: int) -> Tuple[float, float, float]:
        # returns (minimax_step_kl, min_total_kl, min_excess = KL - length) over legit-reaching paths
        if nd.kind == "leaf":
            if leaf_is_legit(ctx, nd.output_idx, i):  # type: ignore[arg-type]
                return (0.0, 0.0, 0.0)
            return (math.inf, math.inf, math.inf)
        best_mm, best_tot, best_ex = math.inf, math.inf, math.inf
        spk_a = nd.kind == "alice"
        cur = (am if spk_a else bm).bit_count()
        for ch, ca, cb in children(nd, am, bm):
            if ca == 0 or cb == 0:
                continue
            p = ((ca if spk_a else cb).bit_count()) / cur
            st = -math.log2(p)
            mm, tot, ex = rec(ch, ca, cb)
            best_mm = min(best_mm, max(st, mm))
            best_tot = min(best_tot, st + tot)
            best_ex = min(best_ex, st - 1.0 + ex)
        return (best_mm, best_tot, best_ex)

    mm, tot, ex = rec(proto, ctx.a_fiber[a], ctx.b_fiber[b])
    return {
        "edge": [a, b, i],
        "minimax_step_kl_bits": round(mm, 6) if mm < math.inf else None,
        "min_total_kl_bits_to_legit": round(tot, 6) if tot < math.inf else None,
        "min_excess_kl_minus_length_bits": round(ex, 6) if ex < math.inf else None,
        "free_dodge": mm <= 1.0 + 1e-12,
    }


def fiber_leaf_ledger(ctx: CompCtx, proto: KWProtocolNode,
                      edge: Tuple[int, int, int]) -> List[Tuple[Fraction, int, bool, int]]:
    """Every leaf meeting the fiber of `edge`: (exact pi_ab mass, tree depth, legit?, output index).

    Independent of `free_dodge_exists`: masses are read off the leaf rectangle itself, not
    accumulated step by step, so `min over legit leaves of log2 1/mass - depth` cross-checks the DP."""
    a, b, i = edge
    fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
    sa, sb = fa.bit_count(), fb.bit_count()
    out: List[Tuple[Fraction, int, bool, int]] = []

    def rec(nd: KWProtocolNode, am: int, bm: int, d: int) -> None:
        if nd.kind == "leaf":
            require(nd.output_idx is not None, "leaf lacks output")
            out.append((Fraction(am.bit_count() * bm.bit_count(), sa * sb), d,
                        leaf_is_legit(ctx, nd.output_idx, i), nd.output_idx))
            return
        for ch, ca, cb in children(nd, am, bm):
            if ca and cb:
                rec(ch, ca, cb, d + 1)

    rec(proto, fa, fb, 0)
    return out


def exact_false_mass(ctx: CompCtx, proto: KWProtocolNode, edge: Tuple[int, int, int]) -> Fraction:
    """F_ab as an exact Fraction."""
    return sum((m for m, _, lg, _ in fiber_leaf_ledger(ctx, proto, edge) if not lg), Fraction(0))


def j_marginal(g: BooleanFunction, c: int, J: Sequence[int]) -> Dict[Tuple[int, ...], Fraction]:
    """Law of y_J for y uniform on g^{-1}(c) (exact)."""
    words = [y for y in range(1 << g.n) if g.tt[y] == c]
    law: Dict[Tuple[int, ...], Fraction] = {}
    for y in words:
        w = tuple((y >> j) & 1 for j in J)
        law[w] = law.get(w, Fraction(0)) + Fraction(1, len(words))
    return law


def collision(law: Dict[Tuple[int, ...], Fraction]) -> Fraction:
    """sum_w P(w)^2; equals 2^{-|J|} iff the law is uniform on {0,1}^J (Cauchy-Schwarz)."""
    return sum((p * p for p in law.values()), Fraction(0))


def false_block_profile(ctx: CompCtx, proto: KWProtocolNode) -> Dict[str, Any]:
    leaves = enumerate_leaves(ctx.game, proto)
    per_edge = []
    for a, b, i in ctx.outer_edges():
        fa, fb = ctx.a_fiber.get(a, 0), ctx.b_fiber.get(b, 0)
        if fa == 0 or fb == 0:
            continue
        sa, sb = fa.bit_count(), fb.bit_count()
        F = 0.0
        max_false = 0.0
        max_legit = 0.0
        for am, bm, oi in leaves:
            mass = (am & fa).bit_count() * (bm & fb).bit_count() / (sa * sb)
            if mass == 0:
                continue
            if leaf_is_legit(ctx, oi, i):
                max_legit = max(max_legit, mass)
            else:
                F += mass
                max_false = max(max_false, mass)
        per_edge.append({"edge": [a, b, i], "false_mass": round(F, 6),
                         "max_false_leaf_mass": round(max_false, 6),
                         "max_legit_leaf_mass": round(max_legit, 6)})
    Fs = [e["false_mass"] for e in per_edge]
    # all-pairs violation fraction (pairs with output block r where g(X_r) = g(Y_r))
    tot = bad = 0
    for am, bm, oi in leaves:
        r = oi // ctx.k
        a1 = sum(1 for ai in iter_indices(am) if (ctx.a_outer[ai] >> r) & 1)
        a0 = am.bit_count() - a1
        b1 = sum(1 for bi in iter_indices(bm) if (ctx.b_outer[bi] >> r) & 1)
        b0 = bm.bit_count() - b1
        bad += a1 * b1 + a0 * b0
        tot += am.bit_count() * bm.bit_count()
    return {
        "num_leaves": len(leaves),
        "mean_edge_false_mass": round(sum(Fs) / max(1, len(Fs)), 6),
        "max_edge_false_mass": round(max(Fs) if Fs else 0.0, 6),
        "all_pairs_false_block_fraction": round(bad / max(1, tot), 6),
        "per_edge": per_edge,
    }


def analyze_instance(name: str, game: KWGame, proto: KWProtocolNode, f: BooleanFunction,
                     g: BooleanFunction, max_edges: int = 64, heavy_checks: bool = True) -> Dict[str, Any]:
    ver = game.verify_protocol(proto)
    require(ver["valid"], f"{name}: protocol invalid")
    ctx = CompCtx(game, f, g)
    edges = ctx.outer_edges()[:max_edges]
    rep: Dict[str, Any] = {
        "instance": name,
        "N": ctx.N,
        "protocol_leaves": proto.leaves(),
        "protocol_depth": proto.depth(),
        "num_outer_edges_tested": len(edges),
    }
    rep["false_block_profile"] = false_block_profile(ctx, proto)
    rep["B1_literal_cover"] = literal_cover_check(ctx)
    if heavy_checks:
        rep["B2_B3"] = ledger_and_rigidity(ctx, proto)
    walks: Dict[str, List[Dict[str, Any]]] = {"product": [], "coupled": [], "as_dodge": []}
    dodge: List[Dict[str, Any]] = []
    for e in edges:
        for pol in walks:
            walks[pol].append(walk(ctx, proto, e, pol))
        dodge.append(free_dodge_exists(ctx, proto, e))
    summ: Dict[str, Any] = {}
    for pol, lst in walks.items():
        summ[pol] = {
            "false_block_leaf_rate": round(sum(1 for w in lst if not w["legit_leaf"]) / max(1, len(lst)), 6),
            "max_step_kl_bits": round(max(w["max_step_kl_bits"] for w in lst), 6),
            "mean_kl_minus_depth": round(sum(w["kl_bits"] - w["leaf_depth"] for w in lst) / max(1, len(lst)), 6),
            "forced_as_violation_rate": round(sum(1 for w in lst if w["forced_as_violations"]) / max(1, len(lst)), 6),
        }
        if pol == "coupled":
            summ[pol]["max_cross_party_mi_bits"] = max(w["max_cross_party_mi_bits"] for w in lst)
            summ[pol]["rate2_all_ok"] = all(w["rate2_ok"] for w in lst)
            summ[pol]["all_legit"] = all(w["legit_leaf"] for w in lst)
    summ["free_dodge_rate"] = round(sum(1 for d in dodge if d["free_dodge"]) / max(1, len(dodge)), 6)
    mm = [d["minimax_step_kl_bits"] for d in dodge if d["minimax_step_kl_bits"] is not None]
    summ["worst_minimax_step_kl_bits"] = max(mm) if mm else None
    ex = [d["min_excess_kl_minus_length_bits"] for d in dodge if d["min_excess_kl_minus_length_bits"] is not None]
    summ["worst_min_excess_bits"] = max(ex) if ex else None
    rep["walk_summary"] = summ
    rep["walk_examples"] = {pol: lst[:2] for pol, lst in walks.items()}
    rep["free_dodge_examples"] = dodge[:4]
    return rep
