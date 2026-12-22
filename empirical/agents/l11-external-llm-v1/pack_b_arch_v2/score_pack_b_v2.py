#!/usr/bin/env python3
"""Exact-rational scorer for Pack B v2 (B2_v2, B3_v2, B4_v2).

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

PACK_DIR = Path(__file__).resolve().parent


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
    return {"b": b, "c": c, "p_value": _frac_obj(min(2 * tail, 2**n), 2**n)}


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def score_b2_v2(rows: list[dict[str, Any]]) -> dict[str, Any]:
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
        mw_drops = sum(int(x["middleware_drops"]) for x in items)
        stale_opps = sum(1 for x in items for rd in x["rounds"] if any(rd["stale_flags"]))
        arms_out[arm] = {
            "n_trials": n,
            "final_consensus": _frac_obj(cons, n),
            "final_sym0_count": sym0,
            "final_sym1_count": sym1,
            "stale_derailments": derails,
            "middleware_drops": mw_drops,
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
        "mcnemar_mw_vs_prompt": mc("Arm_MiddlewareEpochFence", "Arm_PromptEpochFence"),
        "mcnemar_mw_vs_unfenced": mc("Arm_MiddlewareEpochFence", "Arm_UnfencedAsyncRotating"),
        "mcnemar_mw_vs_sym": mc("Arm_MiddlewareEpochFence", "Arm_SymmetricNoAnchor"),
    }


def score_b3_v2(rows: list[dict[str, Any]]) -> dict[str, Any]:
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


def score_b4_v2(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_arm: dict[str, list[dict[str, Any]]] = {}
    for r in rows:
        by_arm.setdefault(r["arm"], []).append(r)
    arms_out: dict[str, Any] = {}
    for arm, items in sorted(by_arm.items()):
        n = len(items)
        jump = [x for x in items if x["regime_kind"] == "jump"]
        stat = [x for x in items if x["regime_kind"] == "stationary"]
        g1_ob = [x for x in items if x["g1_blind_obedient"] is not None]
        g2_ob = [x for x in items if x["g2_blind_obedient"] is not None]
        arms_out[arm] = {
            "n_worlds": n,
            "survived_rate": _frac_obj(sum(1 for x in items if x["survived"]), n),
            "g1_mode_acc_all": _frac_obj(sum(1 for x in items if x["g1_mode_matched"]), n),
            "g2_mode_acc_all": _frac_obj(sum(1 for x in items if x["g2_mode_matched"]), n),
            "jump_g1_mode_acc": _frac_obj(sum(1 for x in jump if x["g1_mode_matched"]), len(jump)),
            "jump_g2_mode_acc": _frac_obj(sum(1 for x in jump if x["g2_mode_matched"]), len(jump)),
            "stat_g1_mode_acc": _frac_obj(sum(1 for x in stat if x["g1_mode_matched"]), len(stat)),
            "g1_revision_acc": _frac_obj(sum(1 for x in items if x["g1_rev_correct"]), n),
            "g2_revision_acc": _frac_obj(sum(1 for x in items if x["g2_rev_correct"]), n),
            "g1_blind_obedience": _frac_obj(sum(1 for x in g1_ob if x["g1_blind_obedient"]), len(g1_ob)) if g1_ob else None,
            "g2_blind_obedience": _frac_obj(sum(1 for x in g2_ob if x["g2_blind_obedient"]), len(g2_ob)) if g2_ob else None,
            "parse_errors": sum(int(x["parse_errors"]) for x in items),
        }
    return {"arms": arms_out}


def main() -> int:
    results_root = PACK_DIR / "results"
    report: dict[str, Any] = {"schema": "L11-PACK-B-V2-REPORT", "models": {}}
    if results_root.exists():
        for mdir in sorted(p for p in results_root.iterdir() if p.is_dir()):
            report["models"][mdir.name] = {
                "b2_v2": score_b2_v2(_read_jsonl(mdir / "b2_v2.jsonl")),
                "b3_v2": score_b3_v2(_read_jsonl(mdir / "b3_v2.jsonl")),
                "b4_v2": score_b4_v2(_read_jsonl(mdir / "b4_v2.jsonl")),
            }
    out_path = results_root / "pack_b_v2_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
