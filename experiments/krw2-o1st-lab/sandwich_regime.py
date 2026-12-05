#!/usr/bin/env python3
"""B6 quadratic sandwich & regime map (draft §6).  Pure stdlib, `python3 -B -O` safe.

Delta(f,g) := log2 L_strong(f,g) - log2 L_std(f<>g) satisfies
    0 <= Delta <= gamma2(f) + gamma2(g),   gamma2(h) := log2( L(h) / Adv(h)^2 ),
from (i) strong protocols solve standard, (ii) SC1 substitution L_strong <= L(f) L(g), (iii) P1 / M_compat.
For parity, L(P_n) <= U(n) := 4^t + 3 r 2^t (n = 2^t + r, 0 <= r <= 2^t), U(n) <= (9/8) n^2, Adv(P_n) = n.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path
from typing import Any, Dict, List

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from kw_solver import make_function, require, solve_exact_demorgan_leaves, standard_functions  # noqa: E402
from two_phase_probe import base_spectral_adv2  # noqa: E402
from instances import inner_suite  # noqa: E402
from adversary_bracket import adversary_bracket, dual_value, nae3_exact_certificates, primal_value  # noqa: E402


def parity_upper_closed(n: int) -> int:
    require(n >= 1, "n >= 1")
    t = n.bit_length() - 1  # 2^t <= n < 2^{t+1}
    r = n - (1 << t)
    return 4 ** t + 3 * r * (1 << t)


def parity_upper_recursive(nmax: int) -> List[int]:
    U = [0, 1]
    for n in range(2, nmax + 1):
        U.append(min(2 * (U[a] + U[n - a]) for a in range(1, n // 2 + 1)))
    return U


def gamma2_row(name: str, g) -> Dict[str, Any]:
    """Exact L and a certified Adv^2 bracket, hence a gamma2 bracket (draft E5).

    `Adv2_hamming1_spectral` (KRW1's `base_spectral_adv2`) is ONE feasible adversary matrix, i.e. a
    LOWER bound on Adv^2; it is kept for reference only and is never used as Adv^2."""
    res = solve_exact_demorgan_leaves(g, max_leaves=16)
    br = adversary_bracket(g)
    lo2, hi2 = br["adv2_lower"], br["adv2_upper"]
    if name == "NAE_3":  # exact hand certificates, Adv^2 = 9/2
        G, P = nae3_exact_certificates()
        lo2 = max(lo2, primal_value(g, G) ** 2)
        hi2 = min(hi2, dual_value(g, P) ** 2)
    L_up = res.get("upper_leaves") or res.get("min_leaves")
    if res.get("exact"):
        L_lo, L_src = res["min_leaves"], "exhaustive formula search"
    else:
        # no formula with <= searched_up_to leaves; and L >= Adv^2 [Lit, Laplante-Lee-Szegedy 2006]
        L_lo = max(res.get("searched_up_to", 0) + 1, math.ceil(lo2 - 1e-9))
        L_src = "formula search lower bound and L >= Adv^2"
    L_cert = L_up is not None and L_lo == L_up
    L = L_up if L_cert else None
    if L is not None:
        hi2 = min(hi2, float(L))  # L >= Adv^2
    row: Dict[str, Any] = {
        "g": name, "L_exact": L, "L_exact_certified": L_cert, "L_certificate": L_src if L_cert else None,
        "L_bracket": [L_lo, L_up],
        "Adv2_lower": round(lo2, 6), "Adv2_upper": round(hi2, 6),
        "Adv2_exact_to_1e-4": abs(hi2 - lo2) <= 1e-4 * hi2,
        "Adv2_hamming1_spectral": round(base_spectral_adv2(g)["adv2"], 6),
    }
    if L is not None:
        require(lo2 <= L * (1 + 1e-9), f"{name}: Adv^2 lower bound exceeds L")
        # gamma2 >= 0 because L >= Adv^2; max(0, .) only removes float round-off
        row["gamma2_bits_lower"] = round(max(0.0, math.log2(L / hi2)), 6)
        row["gamma2_bits_upper"] = round(max(0.0, math.log2(L / lo2)), 6)
    return row


def run() -> Dict[str, Any]:
    nmax = 256
    U = parity_upper_recursive(nmax)
    closed_ok = all(U[n] == parity_upper_closed(n) for n in range(1, nmax + 1))
    ratios = [(U[n] / (n * n), n) for n in range(1, nmax + 1)]
    max_ratio, arg = max(ratios)
    par = {
        "nmax": nmax,
        "recursive_equals_closed_form": closed_ok,
        "max_U_over_n2": round(max_ratio, 8),
        "argmax_n": arg,
        "nine_eighths": 9 / 8,
        "bound_holds": max_ratio <= 9 / 8 + 1e-15,
        "U_samples": {n: U[n] for n in (3, 5, 6, 7, 9, 11, 21, 43)},
        "Delta_parity_bound_bits": round(2 * math.log2(9 / 8), 6),
    }
    fns = standard_functions()
    inn = inner_suite()
    gs = {"XOR_2": fns["XOR_2"], "AND_2": fns["AND_2"], "MAJ_3": fns["MAJ_3"], "NAE_3": fns["NAE_3"],
          "Parity_3": fns["Parity_3"], "MUX_3": fns["MUX_3"], "IP_4": inn["IP_4"][0], "Res1_4": inn["Res1_4"][0],
          "Parity_4": fns["Parity_4"]}
    rows = []
    for name, g in gs.items():
        rows.append(gamma2_row(name, g))
    killers = [
        {"pair": "Parity_3<>Parity_3", "L_std_lower": 82, "L_std_lower_source": "P3 one-step peel (KRW1, verified #34/#38)",
         "L_strong_upper": 100, "Delta_upper_bits": round(math.log2(100 / 82), 6)},
        {"pair": "XOR_2<>MAJ_3", "L_std_lower": 16, "L_std_lower_source": "P1 M_compat (KRW1, Lean FrontierBridge)",
         "L_strong_upper": 20, "Delta_upper_bits": round(math.log2(20 / 16), 6)},
    ]
    return {"schema": "krw2_o1st_sandwich_v2", "parity": par, "gamma2_table": rows, "killers": killers}


def main() -> None:
    rep = run()
    (_HERE / "results" / "sandwich_regime.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"parity": rep["parity"], "killers": rep["killers"]}, indent=1))
    for r in rep["gamma2_table"]:
        print(json.dumps(r))


if __name__ == "__main__":
    main()
