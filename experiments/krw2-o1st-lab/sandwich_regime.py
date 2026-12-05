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
        res = solve_exact_demorgan_leaves(g, max_leaves=16)
        L = res.get("min_leaves")
        adv2 = base_spectral_adv2(g)
        a2 = adv2.get("adv2", adv2.get("bound", None))
        if a2 is None:
            a2 = max(v for v in adv2.values() if isinstance(v, float))
        rows.append({"g": name, "L_exact": L, "L_exact_certified": bool(res.get("exact")),
                     "Adv2": round(a2, 6),
                     "gamma2_bits": round(math.log2(L / a2), 6) if (L and a2 > 0) else None})
    killers = [
        {"pair": "Parity_3<>Parity_3", "L_std_lower": 82, "L_std_lower_source": "P3 one-step peel (KRW1, verified #34/#38)",
         "L_strong_upper": 100, "Delta_upper_bits": round(math.log2(100 / 82), 6)},
        {"pair": "XOR_2<>MAJ_3", "L_std_lower": 16, "L_std_lower_source": "P1 M_compat (KRW1, Lean FrontierBridge)",
         "L_strong_upper": 20, "Delta_upper_bits": round(math.log2(20 / 16), 6)},
    ]
    return {"schema": "krw2_o1st_sandwich_v1", "parity": par, "gamma2_table": rows, "killers": killers}


def main() -> None:
    rep = run()
    (_HERE / "results" / "sandwich_regime.json").write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"parity": rep["parity"], "killers": rep["killers"]}, indent=1))
    for r in rep["gamma2_table"]:
        print(r)


if __name__ == "__main__":
    main()
