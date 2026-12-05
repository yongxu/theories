#!/usr/bin/env python3
"""T4d / O-AD: the uniform-O(1) amortised-dodge statement `AD` is refuted (draft §2 T4d, §4).

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Family: P_k = E[b1 : 0..k-2] in front of the canonical XOR_2 <> Parity_k formula protocol
(`instances.parity_gadget_family`).  On the two outer edges with i = 0 (gadget block r = 1 != i):

  * Alice's k-1 announcements each keep exactly 1/2 of her fiber (excess 0 each);
  * Bob's single `equal` step keeps exactly 2^{-(k-1)} (T4a; Parity_k fibers are (k-1)-wise uniform),
    excess k - 2;
  * the canonical tail's two outer XOR_2 steps are fixed by the fiber (cost 0, excess -1 each);
  * every inner Parity_k step reveals the parity of a proper sub-block of one party's still-uniform
    affine set, so it keeps exactly 1/2 (excess 0).
  Hence EVERY legitimate leaf has KL - length = (k - 2) - 2 = k - 4 exactly, for every k >= 2.

Coarser, structure-free bound also checked: a legitimate leaf on such an edge has
pi_ab(R) <= 2^{-2k} (X_{1,J} = Y_{1,J} = w and X_{0,j} != Y_{0,j}), while depth(P_k) = k + 2 + D_par(k)
with D_par(k) = 2 ceil(log2 k); so KL - length >= k - 2 - 2 ceil(log2 k) -> infinity.

Both are checked here exactly, twice: by the DP `free_dodge_exists` and by enumerating every leaf
rectangle (`fiber_leaf_ledger`, exact Fractions).  Writes results/ad_refutation.json.
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from kw_solver import require  # noqa: E402
from instances import parity_gadget_family  # noqa: E402
from pb_trajectory import CompCtx, fiber_leaf_ledger, free_dodge_exists  # noqa: E402


def excess_bits(mass: Fraction, depth: int) -> float:
    return math.log2(mass.denominator / mass.numerator) - depth


def analyse_k(k: int) -> Dict[str, Any]:
    name, game, proto, f, g = parity_gadget_family(k)
    require(game.verify_protocol(proto)["valid"], f"{name}: protocol invalid")
    ctx = CompCtx(game, f, g)
    depth = proto.depth()
    depth_formula = k + 2 + 2 * math.ceil(math.log2(k))
    edges: List[Dict[str, Any]] = []
    for e in ctx.outer_edges():
        dp = free_dodge_exists(ctx, proto, e)
        legit = [(m, d) for m, d, lg, _ in fiber_leaf_ledger(ctx, proto, e) if lg]
        exc = sorted({round(excess_bits(m, d), 9) for m, d in legit})
        max_legit_mass = max(m for m, _ in legit)
        ratios = [math.log2(m.denominator / m.numerator) / d for m, d in legit]
        edges.append({
            "edge": list(e),
            "gadget_block_is_false_block": e[2] != 1,
            "dp_min_excess_bits": dp["min_excess_kl_minus_length_bits"],
            "dp_minimax_step_bits": dp["minimax_step_kl_bits"],
            "free_dodge": dp["free_dodge"],
            "leaf_min_excess_bits": exc[0],
            "leaf_excess_values": exc,
            "num_legit_leaves": len(legit),
            # the coarse bound applies only where the gadget block is a false block (i != 1)
            "max_legit_leaf_mass_le_2^-2k": (max_legit_mass <= Fraction(1, 2 ** (2 * k))) if e[2] != 1 else None,
            "legit_cost_over_length_min": round(min(ratios), 6),
            "legit_cost_over_length_max": round(max(ratios), 6),
        })
    gad = [x for x in edges if x["gadget_block_is_false_block"]]
    return {
        "k": k,
        "instance": name,
        "protocol_depth": depth,
        "protocol_depth_formula_k_plus_2_plus_2ceil_log2k": depth_formula,
        "protocol_leaves": proto.leaves(),
        "theorem_excess_k_minus_4": k - 4,
        "coarse_bound_k_minus_2_minus_2ceil_log2k": k - 2 - 2 * math.ceil(math.log2(k)),
        "theorem_holds_on_every_legit_leaf": all(x["leaf_excess_values"] == [float(k - 4)] for x in gad),
        "dp_agrees": all(x["dp_min_excess_bits"] == x["leaf_min_excess_bits"] for x in edges),
        "coarse_mass_bound_holds_on_gadget_edges": all(x["max_legit_leaf_mass_le_2^-2k"] for x in gad_edges(edges)),
        "edges": edges,
    }


def gad_edges(edges: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    return [x for x in edges if x["gadget_block_is_false_block"]]


def run(ks) -> Dict[str, Any]:
    rows = []
    for k in ks:
        t = time.time()
        r = analyse_k(k)
        r["elapsed_sec"] = round(time.time() - t, 2)
        rows.append(r)
        gad = [x for x in r["edges"] if x["gadget_block_is_false_block"]]
        print(f"k={k} D={r['protocol_depth']} (formula {r['protocol_depth_formula_k_plus_2_plus_2ceil_log2k']}) "
              f"L={r['protocol_leaves']} min_excess(i=0 edges)={[x['leaf_min_excess_bits'] for x in gad]} "
              f"k-4={k - 4} every_legit_leaf={r['theorem_holds_on_every_legit_leaf']} dp_agrees={r['dp_agrees']} "
              f"mass<=2^-2k={r['coarse_mass_bound_holds_on_gadget_edges']} "
              f"cost/length in [{min(x['legit_cost_over_length_min'] for x in gad)}, "
              f"{max(x['legit_cost_over_length_max'] for x in gad)}] t={r['elapsed_sec']}s", flush=True)
    return {"schema": "krw2_o1st_ad_refutation_v1", "rows": rows}


def main() -> None:
    ks = list(range(3, 9 if "--k8" in sys.argv else 8))
    rep = run(ks)
    (_HERE / "results" / "ad_refutation.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
