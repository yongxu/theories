#!/usr/bin/env python3
"""Exact small-instance search: standard KW_{f<>g} depth vs strong KW_f (*) KW_g depth.

Pure stdlib, `python3 -B -O` safe (zero `assert`; explicit `require`).

Both games are decided by the SAME rectangle-closure procedure (formula-rectangle duality):
    R_0 = maximal monochromatic rectangles of the relation,
    R_d = R_{d-1} u {(A1|A2, B1&B2)} u {(A1&A2, B1|B2)},
with Pareto pruning (sound: both combinators are monotone) and NO frontier truncation.
A depth value is reported only when it is decided exactly; any instance whose closure exceeds
`size_cap` is reported as `unknown` (never as a lower bound).

Question asked (O1-ST, Rule 2): does any tiny full-function pair (f, g) already exhibit
D_std(f<>g) < D_strong(f, g)?  A `no gap found` outcome is recorded as *still unknown beyond the
searched range*, never as evidence that no gap exists.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))

from kw_solver import (  # noqa: E402  (read-only import of the landed KRW1 lab)
    BooleanFunction,
    KWGame,
    make_function,
    make_kw_function_game,
    make_strong_composition_game,
    compose_functions,
    require,
)


def _pareto(rects: Sequence[Tuple[int, int]]) -> List[Tuple[int, int]]:
    items = sorted(set(rects), key=lambda r: r[0].bit_count() + r[1].bit_count(), reverse=True)
    kept: List[Tuple[int, int]] = []
    for am, bm in items:
        dom = False
        for ka, kb in kept:
            if (am & ka) == am and (bm & kb) == bm:
                dom = True
                break
        if not dom:
            kept.append((am, bm))
    return kept


def exact_depth(game: KWGame, max_depth: int = 5, size_cap: int = 2500) -> Dict[str, Any]:
    """Exact KW depth by rectangle closure; `unknown` when the Pareto layer exceeds `size_cap`."""
    require(game.max_mono_rects is not None, "game needs maximal monochromatic rectangles")
    fa, fb = game.full_a_mask, game.full_b_mask
    layer = _pareto([(am, bm) for am, bm, _ in game.max_mono_rects])
    if (fa, fb) in layer:
        return {"status": "exact", "depth": 0}
    for d in range(1, max_depth + 1):
        # depth d achievable iff root = combination of two depth-(d-1) rectangles
        full_b = [r for r in layer if r[1] == fb]
        full_a = [r for r in layer if r[0] == fa]
        for i in range(len(full_b)):
            for j in range(i, len(full_b)):
                if (full_b[i][0] | full_b[j][0]) == fa:
                    return {"status": "exact", "depth": d}
        for i in range(len(full_a)):
            for j in range(i, len(full_a)):
                if (full_a[i][1] | full_a[j][1]) == fb:
                    return {"status": "exact", "depth": d}
        if d == max_depth:
            return {"status": "exact_lower", "depth_gt": max_depth}
        if len(layer) > size_cap:
            return {"status": "unknown", "decided_gt": d, "layer_size": len(layer)}
        nxt = list(layer)
        n = len(layer)
        for i in range(n):
            a1, b1 = layer[i]
            for j in range(i + 1, n):
                a2, b2 = layer[j]
                nb = b1 & b2
                if nb:
                    nxt.append((a1 | a2, nb))
                na = a1 & a2
                if na:
                    nxt.append((na, b1 | b2))
        layer = _pareto(nxt)
    return {"status": "exact_lower", "depth_gt": max_depth}


def _depends_on_all(tt: Sequence[int], n: int) -> bool:
    for v in range(n):
        if all(tt[x] == tt[x ^ (1 << v)] for x in range(1 << n)):
            return False
    return True


def npn_classes(n: int) -> List[Tuple[int, ...]]:
    """Canonical representatives of NPN classes of n-bit functions depending on all inputs."""
    seen = set()
    reps: List[Tuple[int, ...]] = []
    perms = list(itertools.permutations(range(n)))
    for code in range(1 << (1 << n)):
        tt = tuple((code >> x) & 1 for x in range(1 << n))
        if not _depends_on_all(tt, n):
            continue
        orbit = []
        for p in perms:
            for neg in range(1 << n):
                for out in (0, 1):
                    t2 = []
                    for x in range(1 << n):
                        y = 0
                        for v in range(n):
                            if (x >> v) & 1:
                                y |= 1 << p[v]
                        t2.append(tt[y ^ neg] ^ out)
                    orbit.append(tuple(t2))
        canon = min(orbit)
        if canon not in seen:
            seen.add(canon)
            reps.append(canon)
    return reps


def fn_from_tt(name: str, n: int, tt: Sequence[int]) -> BooleanFunction:
    t = tuple(tt)
    return make_function(name, n, lambda x: t[x])


def depth_interval(res: Dict[str, Any]) -> Tuple[int, float]:
    """[lo, hi] for the depth from one `exact_depth` result (hi = inf when undecided)."""
    if res["status"] == "exact":
        return res["depth"], res["depth"]
    if res["status"] == "exact_lower":
        return res["depth_gt"] + 1, math.inf
    return res["decided_gt"] + 1, math.inf


def bracket_decide(row: Dict[str, Any]) -> str:
    """Decide the pair with D_std <= D_strong (a strong protocol solves the standard game).

    'no_gap' when D_std's lower bound meets D_strong's upper bound, 'gap' when D_std's upper bound is
    below D_strong's lower bound, else 'unknown'.  This decides pairs whose std closure hit the size
    cap but whose strong depth is exact and equal to the std lower bound (draft E4: 21 + 6 = 27)."""
    s_lo, s_hi = depth_interval(row["std"])
    t_lo, t_hi = depth_interval(row["strong"])
    s_hi = min(s_hi, t_hi)
    if s_lo >= t_hi:
        return "no_gap"
    if s_hi < t_lo:
        return "gap"
    return "unknown"


def summarise(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    dec = [bracket_decide(r) for r in rows]
    return {
        "num_both_exact": sum(1 for r in rows if r["std"]["status"] == "exact" and r["strong"]["status"] == "exact"),
        "num_decided_no_gap": dec.count("no_gap"),
        "num_decided_gap": dec.count("gap"),
        "num_undecided": dec.count("unknown"),
        "decided_by_bracket_only": [f"{r['f']}<>{r['g']}" for r, d in zip(rows, dec)
                                    if d != "unknown" and r["strict_gap"] is None],
    }


def run_search(size_cap: int = 2500, verbose: bool = True) -> Dict[str, Any]:
    t0 = time.time()
    outer2 = {"AND_2": (0, 0, 0, 1), "XOR_2": (0, 1, 1, 0)}
    inner2 = {"AND_2": (0, 0, 0, 1), "XOR_2": (0, 1, 1, 0)}
    rows: List[Dict[str, Any]] = []
    pairs: List[Tuple[str, BooleanFunction, str, BooleanFunction]] = []
    for fname, ftt in outer2.items():
        for gname, gtt in inner2.items():
            pairs.append((fname, fn_from_tt(fname, 2, ftt), gname, fn_from_tt(gname, 2, gtt)))
    reps3 = npn_classes(3)
    for idx, gtt in enumerate(reps3):
        g = fn_from_tt(f"g3_{idx}", 3, gtt)
        for fname, ftt in outer2.items():
            pairs.append((fname, fn_from_tt(fname, 2, ftt), g.name, g))
        for fname2, ftt2 in inner2.items():
            pairs.append((g.name, g, fname2, fn_from_tt(fname2, 2, ftt2)))
    for fname, f, gname, g in pairs:
        comp = compose_functions(f, g)
        std = exact_depth(make_kw_function_game(comp), max_depth=5, size_cap=size_cap)
        strong = exact_depth(make_strong_composition_game(f, g), max_depth=5, size_cap=size_cap)
        gap: Optional[bool] = None
        if std["status"] == "exact" and strong["status"] == "exact":
            gap = std["depth"] < strong["depth"]
        elif std["status"] == "exact" and strong["status"] == "exact_lower":
            gap = True
        row = {
            "f": fname, "g": gname, "g_tt": list(g.tt) if hasattr(g, "tt") else None,
            "std": std, "strong": strong, "strict_gap": gap,
        }
        rows.append(row)
        if verbose:
            print(f"{fname:6s} <> {gname:7s}  std={std}  strong={strong}  gap={gap}", flush=True)
    gaps = [r for r in rows if r["strict_gap"] is True]
    unknown = [r for r in rows if r["strict_gap"] is None]
    return {
        "schema": "krw2_o1st_witness_search_v1",
        "size_cap": size_cap,
        "num_pairs": len(rows),
        "num_npn3_classes": len(reps3),
        "strict_gaps": gaps,
        "num_unknown": len(unknown),
        "bracket_summary": summarise(rows),
        "rows": rows,
        "elapsed_sec": round(time.time() - t0, 2),
    }


def main() -> None:
    out = _HERE / "results" / "witness_search.json"
    if "--resummarise" in sys.argv:
        # recompute only the derived summary from the stored rows (no search rerun)
        rep = json.loads(out.read_text(encoding="utf-8"))
        rep["bracket_summary"] = summarise(rep["rows"])
        out.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
        print("resummarise (stored rows, no search rerun):", json.dumps(rep["bracket_summary"]))
        return
    rep = run_search()
    out.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(f"pairs={rep['num_pairs']} gaps={len(rep['strict_gaps'])} unknown={rep['num_unknown']} t={rep['elapsed_sec']}s")


if __name__ == "__main__":
    main()
