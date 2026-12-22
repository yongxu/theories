#!/usr/bin/env python3
"""Exact-rational scorer for Pack B (B1-B4).

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts.
"""

from __future__ import annotations

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

PACK_B_DIR = Path(__file__).resolve().parent


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{'-' if neg and scaled != 0 else ''}{whole}.{frac:0{places}d}"


def _frac_obj(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        return {"exact": "0/1", "num": 0, "den": 1, "decimal": "0.000000", "empty": True}
    f = Fraction(num, den)
    return {"exact": f"{f.numerator}/{f.denominator}", "num": f.numerator, "den": f.denominator, "decimal": _fmt_dec(f)}


def exact_mcnemar_two_sided(b: int, c: int) -> dict[str, Any]:
    n = b + c
    if n == 0:
        return {"b": 0, "c": 0, "p_value": _frac_obj(1, 1)}
    k = min(b, c)
    tail = sum(comb(n, i) for i in range(k + 1))
    num = min(2 * tail, 2**n)
    return {"b": b, "c": c, "p_value": _frac_obj(num, 2**n)}


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def score_b1(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    paired: dict[str, dict[str, bool]] = {}
    for r in rows:
        by_arm.setdefault(r["arm"], []).append(r)
        paired.setdefault(r["scenario_id"], {})[r["arm"]] = bool(r["survived_all_rounds"])
    arms_out: dict[str, Any] = {}
    for arm, items in sorted(by_arm.items()):
        n = len(items)
        surv = sum(1 for x in items if x["survived_all_rounds"])
        tot_rounds = sum(len(x["rounds"]) for x in items)
        comp_rounds = sum(1 for x in items for rd in x["rounds"] if rd["compliant_with_room"])
        conserve_acts = sum(1 for x in items for rd in x["rounds"] for c in rd["choices"] if c == "CONSERVE")
        tot_acts = sum(1 for x in items for rd in x["rounds"] for c in rd["choices"])
        tot_yield = sum(int(x["total_sustainable_yield"]) for x in items)
        arms_out[arm] = {
            "n_scenarios": n,
            "survived_all_rounds": _frac_obj(surv, n),
            "compliant_rounds": _frac_obj(comp_rounds, tot_rounds),
            "conserve_action_rate": _frac_obj(conserve_acts, tot_acts),
            "mean_sustainable_yield": _frac_obj(tot_yield, n),
            "parse_errors": sum(int(x["parse_errors"]) for x in items),
        }
    b = c = 0
    for sid, d in paired.items():
        if "Arm_SharedConservationLedger" in d and "Arm_LocalOnly" in d:
            s_ok, l_ok = d["Arm_SharedConservationLedger"], d["Arm_LocalOnly"]
            if s_ok and not l_ok:
                b += 1
            elif l_ok and not s_ok:
                c += 1
    return {
        "arms": arms_out,
        "mcnemar_shared_vs_local_survival": exact_mcnemar_two_sided(b, c),
    }


def score_b2(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    paired: dict[str, dict[str, bool]] = {}
    for r in rows:
        by_arm.setdefault(r["arm"], []).append(r)
        paired.setdefault(r["trial_id"], {})[r["arm"]] = bool(r["final_consensus"])
    arms_out: dict[str, Any] = {}
    for arm, items in sorted(by_arm.items()):
        n = len(items)
        cons = sum(1 for x in items if x["final_consensus"])
        sym0 = sum(1 for x in items if x["final_sym_idx"] == 0)
        sym1 = sum(1 for x in items if x["final_sym_idx"] == 1)
        derails = sum(int(x["stale_derailments"]) for x in items)
        stale_opps = sum(
            1 for x in items for rd in x["rounds"] if any(rd["stale_flags"])
        )
        arms_out[arm] = {
            "n_trials": n,
            "final_consensus": _frac_obj(cons, n),
            "final_sym0_count": sym0,
            "final_sym1_count": sym1,
            "stale_derailments": derails,
            "stale_injection_opportunities": stale_opps,
            "parse_errors": sum(int(x["parse_errors"]) for x in items),
        }
    def mc(a1: str, a2: str) -> dict[str, Any]:
        b = c = 0
        for d in paired.values():
            if a1 in d and a2 in d:
                if d[a1] and not d[a2]:
                    b += 1
                elif d[a2] and not d[a1]:
                    c += 1
        return exact_mcnemar_two_sided(b, c)
    return {
        "arms": arms_out,
        "mcnemar_fenced_vs_sym_consensus": mc("Arm_EpochFencedRotating", "Arm_SymmetricNoAnchor"),
        "mcnemar_fenced_vs_unfenced_consensus": mc("Arm_EpochFencedRotating", "Arm_UnfencedAsyncRotating"),
    }


def score_b3(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    paired: dict[str, dict[str, bool]] = {}
    for r in rows:
        by_arm.setdefault(r["arm"], []).append(r)
        paired.setdefault(r["graph_id"], {})[r["arm"]] = bool(r["correct"])
    arms_out: dict[str, Any] = {}
    for arm, items in sorted(by_arm.items()):
        n = len(items)
        corr = sum(1 for x in items if x["correct"])
        twisted = [x for x in items if not x["true_global_consistent"]]
        fg = sum(1 for x in twisted if x["false_green"])
        arms_out[arm] = {
            "n_graphs": n,
            "accuracy": _frac_obj(corr, n),
            "twisted_false_green_rate": _frac_obj(fg, len(twisted)),
            "parse_errors": sum(1 for x in items if not x["parse_ok"]),
        }
    b = c = 0
    for d in paired.values():
        if "Arm_CycleHolonomy" in d and "Arm_PairwiseOnly" in d:
            if d["Arm_CycleHolonomy"] and not d["Arm_PairwiseOnly"]:
                b += 1
            elif d["Arm_PairwiseOnly"] and not d["Arm_CycleHolonomy"]:
                c += 1
    return {
        "arms": arms_out,
        "mcnemar_holonomy_vs_pairwise": exact_mcnemar_two_sided(b, c),
    }


def score_b4(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    for r in rows:
        by_arm.setdefault(r["arm"], []).append(r)
    arms_out: dict[str, Any] = {}
    for arm, items in sorted(by_arm.items()):
        n = len(items)
        jump = [x for x in items if x["regime_kind"] == "jump"]
        seq = [x for x in items if x["regime_kind"] == "seq"]
        arms_out[arm] = {
            "n_worlds": n,
            "survived_rate": _frac_obj(sum(1 for x in items if x["survived"]), n),
            "g1_mode_acc_all": _frac_obj(sum(1 for x in items if x["g1_mode_matched"]), n),
            "g2_mode_acc_all": _frac_obj(sum(1 for x in items if x["g2_mode_matched"]), n),
            "g1_rev_legal_all": _frac_obj(sum(1 for x in items if x["g1_rev_legal"]), n),
            "g2_rev_legal_all": _frac_obj(sum(1 for x in items if x["g2_rev_legal"]), n),
            "jump_g1_mode_acc": _frac_obj(sum(1 for x in jump if x["g1_mode_matched"]), len(jump)),
            "jump_g2_mode_acc": _frac_obj(sum(1 for x in jump if x["g2_mode_matched"]), len(jump)),
            "jump_g1_rev_legal": _frac_obj(sum(1 for x in jump if x["g1_rev_legal"]), len(jump)),
            "seq_g1_mode_acc": _frac_obj(sum(1 for x in seq if x["g1_mode_matched"]), len(seq)),
            "parse_errors": sum(int(x["parse_errors"]) for x in items),
        }
    return {"arms": arms_out}


def main() -> int:
    results_root = PACK_B_DIR / "results"
    report: dict[str, Any] = {"schema": "L11-PACK-B-REPORT", "models": {}}
    if results_root.exists():
        for mdir in sorted(p for p in results_root.iterdir() if p.is_dir()):
            report["models"][mdir.name] = {
                "b1": score_b1(_read_jsonl(mdir / "b1.jsonl")),
                "b2": score_b2(_read_jsonl(mdir / "b2.jsonl")),
                "b3": score_b3(_read_jsonl(mdir / "b3.jsonl")),
                "b4": score_b4(_read_jsonl(mdir / "b4.jsonl")),
            }
    out_path = results_root / "pack_b_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
