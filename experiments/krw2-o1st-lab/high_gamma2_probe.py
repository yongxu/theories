#!/usr/bin/env python3
"""KRW2 Phase 2: Exhaustive 4-Bit NPN Scan for Maximum gamma_2 = log2(L(g)/Adv(g)^2)
and O1-ST / Phi_{1/2} / Lambda_spec Evaluation in the T6 Nonlinear Regime (L(g) >> Adv(g)^2).

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Workflow:
  1. Enumerate all 222 4-variable NPN equivalence classes and filter to the genuine 4-variable
     non-degenerate functions (`depends on all 4 coords`).
  2. Run a single shared bottom-up De Morgan formula DP across all 65,536 4-bit truth tables
     to obtain exact `L(g)` for every NPN class up to exact DP depth (and MITM/exact check above).
  3. Compute exact Hamming-1 spectral lower bound `base_spectral_adv2` across all classes, then
     certify two-sided `[Adv^2_primal, Adv^2_dual]` brackets (`adversary_bracket.py`) on the top
     candidates ranked by `L(g) / base_spectral_adv2(g)`.
  4. Compose the top high-gamma_2 4-bit nonlinear winners with `XOR_2` (both `canonical` and
     `2L_Meq_AB` cross-block equitable split protocols) and run `Gamma`, `Phi_{1/2}`, and `Lambda_spec`.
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
sys.path.insert(0, str(_HERE))

from kw_solver import (  # noqa: E402
    BooleanFunction,
    DeMorganFormula,
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_function,
    make_kw_function_game,
    require,
    solve_exact_demorgan_leaves,
)
from deficit_atlas import build_optimal_parity_formula  # noqa: E402
from adversary_bracket import dual_upper, norm_lower, primal_lower  # noqa: E402
from instances import xor_m  # noqa: E402
from phi_half_potential import (  # noqa: E402
    InnerLeaves,
    _build_layered_crossblock_protocol,
    analyze_potentials,
)
from slice_khrapchenko import InnerDepth  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact 4-bit NPN canonicalizer & global bottom-up L(g) solver
# ---------------------------------------------------------------------------

def _depends_all_4(mask: int) -> bool:
    for j in range(4):
        step = 1 << j
        diff = False
        for x in range(16):
            if ((x >> j) & 1) == 0 and (((mask >> x) & 1) != ((mask >> (x ^ step)) & 1)):
                diff = True
                break
        if not diff:
            return False
    return True


def enumerate_4bit_npn() -> Tuple[List[int], List[int]]:
    """Return (all_npn_reps, genuine_4var_npn_reps) across all 65,536 4-bit Boolean functions."""
    perms: List[List[int]] = []
    for p in itertools.permutations(range(4)):
        for neg in range(16):
            mp = [sum((((x >> p[j]) & 1) ^ ((neg >> j) & 1)) << j for j in range(4)) for x in range(16)]
            perms.append(mp)

    seen = bytearray(65536)
    all_reps: List[int] = []
    gen_reps: List[int] = []
    for m in range(65536):
        if seen[m]:
            continue
        all_reps.append(m)
        if _depends_all_4(m):
            gen_reps.append(m)
        for mp in perms:
            nm = 0
            for i, src in enumerate(mp):
                if (m >> src) & 1:
                    nm |= 1 << i
            seen[nm] = 1
            seen[65535 ^ nm] = 1
    return all_reps, gen_reps


def _fn_from_mask(name: str, rep: int) -> BooleanFunction:
    return make_function(name, 4, lambda x, r=rep: (r >> x) & 1)


def global_4bit_exact_leaves(target_reps: Sequence[int], max_dp_leaves: int = 8) -> Dict[int, Dict[str, Any]]:
    """Compute exact (up to max_dp_leaves+1) and MITM-tight formula leaves for all `target_reps`.

    Reuses the single shared `by_leaves[1..max_dp_leaves]` table in memory for MITM (`<= 2*max_dp_leaves`)
    so all 208 classes finish in ~2s without rebuilding the DP table per function.
    """
    full = 0xFFFF
    need = set(target_reps)
    parent: Dict[int, Tuple[int, Any]] = {}
    by_leaves: List[List[int]] = [[] for _ in range(max_dp_leaves + 1)]
    found_rep: Dict[int, Tuple[int, Any]] = {}

    def record(msk: int, L: int, info: Any) -> bool:
        if msk in parent:
            return False
        parent[msk] = (L, info)
        by_leaves[L].append(msk)
        if msk in need:
            found_rep[msk] = (L, info)
        return True

    for msk in (0, full):
        if msk in need:
            found_rep[msk] = (0, None)

    for j in range(4):
        pos = sum((1 << x) for x in range(16) if (x >> j) & 1)
        record(pos, 1, DeMorganFormula("lit", var=j, neg=False))
        record(full ^ pos, 1, DeMorganFormula("lit", var=j, neg=True))

    def reconstruct(msk: int) -> DeMorganFormula:
        _, info = parent[msk]
        if isinstance(info, DeMorganFormula):
            return info
        op, a, b = info
        return DeMorganFormula(op, left=reconstruct(a), right=reconstruct(b))

    for L in range(2, max_dp_leaves + 1):
        if len(found_rep) == len(need):
            break
        for l1 in range(1, L // 2 + 1):
            l2 = L - l1
            s1 = by_leaves[l1]
            s2 = by_leaves[l2]
            same = (l1 == l2)
            for idx, a in enumerate(s1):
                start_j = idx if same else 0
                for jdx in range(start_j, len(s2)):
                    b = s2[jdx]
                    record(a & b, L, ("and", a, b))
                    record(a | b, L, ("or", a, b))

    results: Dict[int, Dict[str, Any]] = {}
    mitm_limit = 2 * max_dp_leaves
    for rep in target_reps:
        if rep in found_rep:
            L, _ = found_rep[rep]
            results[rep] = {
                "exact": True,
                "min_leaves": L,
                "formula": None if L == 0 else reconstruct(rep),
            }
            continue
        # Shared in-memory MITM over by_leaves[1..max_dp_leaves]
        supers = [[m for m in by_leaves[l] if (m & rep) == rep] for l in range(max_dp_leaves + 1)]
        subs = [[m for m in by_leaves[l] if (m | rep) == rep] for l in range(max_dp_leaves + 1)]
        found_mitm: Optional[Tuple[int, DeMorganFormula]] = None
        for L in range(max_dp_leaves + 1, mitm_limit + 1):
            for l1 in range(max(1, L - max_dp_leaves), L // 2 + 1):
                l2 = L - l1
                for a in supers[l1]:
                    for b in supers[l2]:
                        if (a & b) == rep:
                            found_mitm = (L, DeMorganFormula("and", left=reconstruct(a), right=reconstruct(b)))
                            break
                    if found_mitm is not None:
                        break
                if found_mitm is not None:
                    break
                for a in subs[l1]:
                    for b in subs[l2]:
                        if (a | b) == rep:
                            found_mitm = (L, DeMorganFormula("or", left=reconstruct(a), right=reconstruct(b)))
                            break
                    if found_mitm is not None:
                        break
                if found_mitm is not None:
                    break
            if found_mitm is not None:
                break
        if found_mitm is not None:
            L_ub, form_ub = found_mitm
            results[rep] = {
                "exact": L_ub <= max_dp_leaves + 1,
                "min_leaves": L_ub,
                "formula": form_ub,
            }
        else:
            fn = _fn_from_mask(f"npn_{rep:04x}", rep)
            il = InnerLeaves(fn)
            ex_l = il.leaves(fn.ones, fn.zeros)
            results[rep] = {"exact": True, "min_leaves": ex_l, "formula": None}
    return results


# ---------------------------------------------------------------------------
# 2. Fast spectral Adv^2 screening + two-sided Adversary Bracket certification
# ---------------------------------------------------------------------------

def base_spectral_adv2(g: BooleanFunction) -> float:
    X, Y = list(g.ones), list(g.zeros)
    if not X or not Y:
        return 0.0
    G0 = [[1.0 if (X[a] ^ Y[b]).bit_count() == 1 else 0.0 for b in range(len(Y))] for a in range(len(X))]
    nrm = norm_lower(G0)
    return nrm * nrm


def certify_adv2_bracket(g: BooleanFunction, steps: int = 800) -> Dict[str, Any]:
    p_val, _ = primal_lower(g, steps=steps, lr=0.05)
    d_val, _ = dual_upper(g, steps=steps, lr=0.05)
    return {"adv2_low": round(p_val * p_val, 6), "adv2_high": round(d_val * d_val, 6)}


def algebraic_degree(mask: int, n: int = 4) -> int:
    """Exact ANF algebraic degree via Mobius transform over GF(2)."""
    c = [(mask >> i) & 1 for i in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for x in range(1 << n):
            if x & step:
                c[x] ^= c[x ^ step]
    return max((i.bit_count() for i, v in enumerate(c) if v), default=0)


def main() -> None:
    t0 = time.time()
    all_npn, gen_npn = enumerate_4bit_npn()
    print(f"4-bit NPN: total={len(all_npn)}, genuine_4var={len(gen_npn)} ({round(time.time() - t0, 3)}s)", flush=True)

    # Bottom-up DP up to L = 8 + in-memory MITM across all 4-bit classes (~2s)
    t1 = time.time()
    leaf_map = global_4bit_exact_leaves(gen_npn, max_dp_leaves=8)
    print(f"Fast DP + shared MITM L(g) finished in {round(time.time() - t1, 2)}s", flush=True)

    # Screen all genuine 4-var classes by spectral Adv^2 lower bound
    screened: List[Dict[str, Any]] = []
    for rep in gen_npn:
        fn = _fn_from_mask(f"f4_{rep:04x}", rep)
        L_ub = leaf_map[rep]["min_leaves"]
        sp2 = base_spectral_adv2(fn)
        khr = khrapchenko_bound(fn)["bound"]
        ratio_ub = L_ub / sp2 if sp2 > 0 else 0.0
        screened.append({
            "mask_hex": f"0x{rep:04x}",
            "mask": rep,
            "ones": len(fn.ones),
            "zeros": len(fn.zeros),
            "anf_degree": algebraic_degree(rep, 4),
            "exact_L": L_ub,
            "khrapchenko": round(khr, 6),
            "spectral_adv2_lb": round(sp2, 6),
            "gamma2_spectral_ub": round(math.log2(ratio_ub), 6) if ratio_ub > 0 else 0.0,
        })

    # Rank by L_ub(g) / spectral_adv2_lb descending; certify exact L(g) + two-sided Adv^2 on top 20
    screened.sort(key=lambda r: (-r["gamma2_spectral_ub"], -r["exact_L"], r["mask"]))
    print("\nTop 20 genuine 4-var NPN classes certified (exact L + primal/dual Adv2):")
    top_candidates = screened[:20]
    certified: List[Dict[str, Any]] = []
    for row in top_candidates:
        rep = row["mask"]
        fn = _fn_from_mask(f"f4_{rep:04x}", rep)
        ex_l = row["exact_L"] if leaf_map[rep]["exact"] else InnerLeaves(fn).leaves(fn.ones, fn.zeros)
        if leaf_map[rep]["formula"] is None or leaf_map[rep]["formula"].leaves() > ex_l:
            sol = solve_exact_demorgan_leaves(fn, max_leaves=ex_l, build_cap=8)
            if sol.get("formula") is not None:
                leaf_map[rep]["formula"] = sol["formula"]
        br = certify_adv2_bracket(fn, steps=1800)
        g2_lo = math.log2(ex_l / br["adv2_high"])
        g2_hi = math.log2(ex_l / br["adv2_low"])
        rec = {
            **row,
            "exact_L": ex_l,
            "adv2_low": br["adv2_low"],
            "adv2_high": br["adv2_high"],
            "gamma2_low": round(g2_lo, 6),
            "gamma2_high": round(g2_hi, 6),
        }
        certified.append(rec)

    certified.sort(key=lambda r: (-r["gamma2_low"], -r["exact_L"], r["mask"]))
    for idx, r in enumerate(certified[:15], 1):
        print(
            f"  #{idx:2d} {r['mask_hex']} ({r['ones']}:{r['zeros']} deg={r['anf_degree']}) "
            f"L={r['exact_L']:2d} Khr={r['khrapchenko']:.3f} Adv2 in [{r['adv2_low']:.3f}, {r['adv2_high']:.3f}] "
            f"gamma2 in [{r['gamma2_low']:.4f}, {r['gamma2_high']:.4f}]",
            flush=True,
        )

    # Compose top 4 highest certified gamma2 winners with XOR_2 (canonical + 2L_Meq_AB cross-block)
    print("\n=== Evaluating Gamma, Phi_{1/2}, Lambda_spec on Top 4 High-gamma2 Nonlinear Inner Functions ===")
    xor2 = xor_m(2)
    f_form = build_optimal_parity_formula([0, 1])

    def blk(w: int, r: int, k: int) -> int:
        return (w >> (r * k)) & ((1 << k) - 1)

    def meq_pair(r1: int, r2: int, u_idx: int, inv: bool):
        def _pred(w: int, g: BooleanFunction, k: int) -> int:
            b1, b2, bu = blk(w, r1, k), blk(w, r2, k), blk(w, u_idx, k)
            cmp_b2 = (b2 ^ ((1 << k) - 1)) if inv else b2
            return g.tt[bu] ^ (1 if b1 == cmp_b2 else 0)
        return _pred

    eval_rows: List[Dict[str, Any]] = []
    for idx, winner in enumerate(certified[:4], 1):
        rep = winner["mask"]
        g = _fn_from_mask(f"Top{idx}_{rep:04x}", rep)
        g_form = leaf_map[rep]["formula"]
        require(g_form is not None, f"missing witness formula for {winner['mask_hex']}")
        require(g_form.leaves() == winner["exact_L"], "formula leaf mismatch")
        comp = compose_functions(xor2, g)
        kw = make_kw_function_game(comp)
        comp_form = compose_formulas(f_form, g_form, 4)
        proto_can = formula_to_kw_protocol(comp_form, kw)
        require(kw.verify_protocol(proto_can)["valid"], f"{g.name} canonical invalid")

        shared_id = InnerDepth(g)
        shared_il = InnerLeaves(g)
        t_a = time.time()
        res_can = analyze_potentials(
            f"XOR_2<>{g.name}/canonical",
            kw,
            proto_can,
            xor2,
            g,
            shared_id,
            shared_il,
        )
        res_can["gamma2_low"] = winner["gamma2_low"]
        res_can["elapsed_sec"] = round(time.time() - t_a, 2)
        eval_rows.append(res_can)

        nm_m, kw_m, pr_m, f_m, g_m = _build_layered_crossblock_protocol(
            f"XOR_2<>{g.name}/2L_Meq_AB",
            xor2,
            g,
            [("alice", meq_pair(0, 1, 0, True)), ("bob", meq_pair(0, 1, 1, True))],
            g_form=g_form,
        )
        t_b = time.time()
        res_meq = analyze_potentials(nm_m, kw_m, pr_m, f_m, g_m, shared_id, shared_il)
        res_meq["gamma2_low"] = winner["gamma2_low"]
        res_meq["elapsed_sec"] = round(time.time() - t_b, 2)
        eval_rows.append(res_meq)

        for res in (res_can, res_meq):
            gm, pm, lm = res["metrics"]["gamma"], res["metrics"]["phi_half"], res["metrics"]["lambda_spec"]
            print(
                f"  {res['instance']:34s} D={res['protocol_depth']:2d} "
                f"| G:c0={gm['min_c0']} loss={gm['worst_best_child_loss']} "
                f"| Phi:rt={pm['root']} c0={pm['min_c0']} loss={pm['worst_best_child_loss']} "
                f"| Lam:c0={lm['min_c0']} ({res['elapsed_sec']}s)",
                flush=True,
            )

    out = {
        "schema": "krw2_phase2_high_gamma2_probe_v1",
        "elapsed_sec": round(time.time() - t0, 2),
        "total_4bit_npn_classes": len(all_npn),
        "genuine_4var_npn_classes": len(gen_npn),
        "max_L_distribution": {str(L): sum(1 for r in screened if r["exact_L"] == L) for L in sorted({r["exact_L"] for r in screened})},
        "top24_certified_gamma2": certified,
        "composed_potential_evaluations": eval_rows,
    }
    (_HERE / "results" / "high_gamma2_probe.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved high_gamma2_probe.json in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
