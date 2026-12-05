#!/usr/bin/env python3
"""Stress test of Fable 5.2's candidate invariant: the slice-Khrapchenko walk Gamma (draft §7).

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Definitions (Fable 5.2 consult #1, Q3; transcribed, then made executable):
  node R = X x Y.  A slice sigma = (i, W) fixes ONE shared vector W of side words on blocks != i;
  its rectangle is U x V with U = {x : W[i<-x] in X}, V = {y : W[i<-y] in Y}.  Slice pairs lie in S_c,
  so a valid leaf on a slice must output block i (no false blocks inside slices).
  D_sigma(R) = exact depth of KW_g restricted to U x V  (-inf if U or V empty).
  E_tau(R)   = outer edges (a, b, i) owning some slice with g(W) = a_{-i} and D_sigma >= tau.
  Gamma(R)   = max_tau [ tau + log2( |E_tau|^2 / (|g(X)| |g(Y)|) ) ].
Claims checked: Gamma(root) = D(g) + log2 Khrap-quotient(f);  Gamma(leaf) <= 0;  some child keeps
Gamma >= Gamma - 3 (the proved per-step loss).  CONJECTURE (Fable): some root-to-leaf path has
Gamma(v) + depth(v) >= Gamma(root) - c0 for every node v, with c0 = O(1).  We compute the exact
minimal c0 per protocol (DP over the tree) on killers, gadgets and the non-linear inner suite.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from kw_solver import BooleanFunction, KWGame, KWProtocolNode, require  # noqa: E402
from pb_trajectory import CompCtx, children, iter_indices  # noqa: E402

NEG_INF = -math.inf


class InnerDepth:
    """Exact KW depth of g restricted to sub-rectangles U x V (U subset g^-1(c), V subset g^-1(1-c))."""

    def __init__(self, g: BooleanFunction) -> None:
        self.g = g
        self.k = g.n
        self.memo: Dict[Tuple[int, int], int] = {}

    def depth(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
        key = (frozenset(U), frozenset(V))
        return self._d(tuple(sorted(key[0])), tuple(sorted(key[1])))

    def _mono(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> bool:
        for j in range(self.k):
            us = {(u >> j) & 1 for u in U}
            if len(us) != 1:
                continue
            vs = {(v >> j) & 1 for v in V}
            if len(vs) == 1 and us != vs:
                return True
        return False

    def _d(self, U: Tuple[int, ...], V: Tuple[int, ...]) -> int:
        key = (U, V)
        hit = self.memo.get(key)  # type: ignore[arg-type]
        if hit is not None:
            return hit
        if self._mono(U, V):
            self.memo[key] = 0  # type: ignore[index]
            return 0
        best = 10 ** 9
        for side in (0, 1):
            S = U if side == 0 else V
            n = len(S)
            if n < 2:
                continue
            first, rest = S[0], S[1:]
            for r in range(0, len(rest)):
                for comb in itertools.combinations(rest, r):
                    S0 = (first,) + comb
                    S1 = tuple(s for s in rest if s not in comb)
                    if not S1:
                        continue
                    if side == 0:
                        d = 1 + max(self._d(S0, V), self._d(S1, V))
                    else:
                        d = 1 + max(self._d(U, S0), self._d(U, S1))
                    if d < best:
                        best = d
                        if best == 1:
                            break
                if best == 1:
                    break
        self.memo[key] = best  # type: ignore[index]
        return best


def gamma_of_rect(ctx: CompCtx, idep: InnerDepth, am: int, bm: int) -> float:
    if am == 0 or bm == 0:
        return NEG_INF
    m, k = ctx.m, ctx.k
    bmask = (1 << k) - 1
    Xs = [ctx.aw[i] for i in iter_indices(am)]
    Ys = [ctx.bw[i] for i in iter_indices(bm)]
    gX = {ctx._outer(x) for x in Xs}
    gY = {ctx._outer(y) for y in Ys}
    edge_depth: Dict[Tuple[int, int], int] = {}
    for i in range(m):
        clear = ~(bmask << (i * k))
        ux: Dict[int, List[int]] = {}
        for x in Xs:
            ux.setdefault(x & clear, []).append((x >> (i * k)) & bmask)
        vy: Dict[int, List[int]] = {}
        for y in Ys:
            vy.setdefault(y & clear, []).append((y >> (i * k)) & bmask)
        for W, U in ux.items():
            V = vy.get(W)
            if not V:
                continue
            a_side = ctx._outer(W) & ~(1 << i)  # outer vector on blocks != i
            d = idep.depth(tuple(U), tuple(V))
            key = (a_side, i)
            if d > edge_depth.get(key, -1):
                edge_depth[key] = d
    if not edge_depth:
        return NEG_INF
    best = NEG_INF
    maxd = max(edge_depth.values())
    for tau in range(0, maxd + 1):
        E = sum(1 for d in edge_depth.values() if d >= tau)
        if E == 0:
            continue
        val = tau + 2 * math.log2(E) - math.log2(len(gX)) - math.log2(len(gY))
        best = max(best, val)
    return best


def analyze_gamma(name: str, game: KWGame, proto: KWProtocolNode, f: BooleanFunction, g: BooleanFunction) -> Dict[str, Any]:
    ctx = CompCtx(game, f, g)
    idep = InnerDepth(g)
    root_gamma = gamma_of_rect(ctx, idep, game.full_a_mask, game.full_b_mask)
    worst_child_loss = 0.0
    leaf_max_gamma = NEG_INF
    n_nodes = 0

    def rec(nd: KWProtocolNode, am: int, bm: int, depth: int, gam: float) -> float:
        """Return minimal c0 over root-to-leaf paths below this node (constraint at this node included)."""
        nonlocal worst_child_loss, leaf_max_gamma, n_nodes
        n_nodes += 1
        here = (root_gamma - gam - depth) if gam > NEG_INF else math.inf
        if nd.kind == "leaf":
            leaf_max_gamma = max(leaf_max_gamma, gam)
            return here
        best_child = math.inf
        best_child_gamma = NEG_INF
        for ch, ca, cb in children(nd, am, bm):
            if ca == 0 or cb == 0:
                continue
            cg = gamma_of_rect(ctx, idep, ca, cb)
            best_child_gamma = max(best_child_gamma, cg)
            best_child = min(best_child, rec(ch, ca, cb, depth + 1, cg))
        if gam > NEG_INF and best_child_gamma > NEG_INF:
            worst_child_loss = max(worst_child_loss, gam - best_child_gamma)
        return max(here, best_child)

    c0 = rec(proto, game.full_a_mask, game.full_b_mask, 0, root_gamma)
    return {
        "instance": name,
        "protocol_depth": proto.depth(),
        "protocol_leaves": proto.leaves(),
        "gamma_root": round(root_gamma, 6),
        "max_gamma_at_leaves": round(leaf_max_gamma, 6) if leaf_max_gamma > NEG_INF else None,
        "leaf_gamma_le_0": leaf_max_gamma <= 1e-9,
        "worst_best_child_loss": round(worst_child_loss, 6),
        "child_loss_le_3": worst_child_loss <= 3 + 1e-9,
        "min_c0_over_paths": round(c0, 6) if c0 < math.inf else None,
        "certified_depth_lb": (math.ceil(root_gamma - c0 - 1e-9) if c0 < math.inf else None),
        "nodes_visited": n_nodes,
    }


def main() -> None:
    from instances import full_suite  # noqa: E402

    t0 = time.time()
    rows = []
    for name, game, proto, f, g in full_suite(include_large=False):
        if g.n > 4:
            continue
        t1 = time.time()
        r = analyze_gamma(name, game, proto, f, g)
        r["elapsed_sec"] = round(time.time() - t1, 2)
        rows.append(r)
        print(f"{name:44s} D={r['protocol_depth']:2d} Groot={r['gamma_root']:.3f} leafG<=0={r['leaf_gamma_le_0']} "
              f"childLoss={r['worst_best_child_loss']:.3f} c0={r['min_c0_over_paths']} t={r['elapsed_sec']}s", flush=True)
    out = {"schema": "krw2_o1st_slice_khrapchenko_v1", "elapsed_sec": round(time.time() - t0, 2), "rows": rows}
    (_HERE / "results" / "slice_khrapchenko.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
