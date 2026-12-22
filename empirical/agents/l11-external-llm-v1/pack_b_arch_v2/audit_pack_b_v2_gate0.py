#!/usr/bin/env python3
"""Gate 0 zero-leakage & balance audit for Pack B v2 (before live API calls).

Pure Python 3 stdlib, ZERO floats, ZERO bare asserts.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import generator_pack_b_v2 as gb

RECEIPT_PATH = HERE / "gate0_receipt.json"


def run_audit() -> dict[str, Any]:
    data = gb.build_all_pack_b_v2_data()
    failures: list[str] = []
    prompts_scanned = 0
    leak_hits: list[dict[str, str]] = []

    def scan(label: str, text: str) -> None:
        nonlocal prompts_scanned
        prompts_scanned += 1
        low = text.lower()
        for tok in gb.FORBIDDEN_LEAKAGE_TOKENS:
            if tok in low:
                leak_hits.append({"label": label, "token": tok})

    # B2_v2 balance + adversarial stale round parity
    b2 = data["b2_trials"]
    flips = sum(t["initial_flip"] for t in b2)
    for t in b2:
        if t["stale_inject_rounds"] != [1, 3]:
            failures.append(f"B2_v2 {t['trial_id']}: expected stale rounds [1,3]")
        for arm in (
            "Arm_SymmetricNoAnchor",
            "Arm_UnfencedAsyncRotating",
            "Arm_PromptEpochFence",
            "Arm_MiddlewareEpochFence",
        ):
            p = gb.build_b2_v2_prompt(t, arm, 0, 0, 0, t["init_a"], t["init_b"], 0, 0)
            scan(f"{t['trial_id']}:{arm}:r0", p)
            if arm == "Arm_MiddlewareEpochFence":
                pd = gb.build_b2_v2_prompt(t, arm, 0, 1, 1, t["init_a"], None, None, 1)
                scan(f"{t['trial_id']}:{arm}:drop", pd)
    if len(b2) != 12 or flips != 6:
        failures.append(f"B2_v2 balance mismatch: n={len(b2)} flips={flips}")

    # B3_v2 exact 12/12 consistent/twisted + reasoning-first prompt
    b3 = data["b3_graphs"]
    cons = sum(1 for g in b3 if g["true_global_consistent"])
    for g in b3:
        for arm in ("Arm_PairwiseOnly", "Arm_CycleHolonomy"):
            p = gb.build_b3_v2_prompt(g, arm)
            scan(f"{g['graph_id']}:{arm}", p)
            if p.find('"reasoning"') > p.find('"global_consistent"'):
                failures.append(f"B3_v2 {g['graph_id']}:{arm} schema does not put reasoning first")
    if len(b3) != 24 or cons != 12:
        failures.append(f"B3_v2 balance mismatch: n={len(b3)} consistent={cons}")

    # B4_v2 exact 4 stationary / 6 seq / 6 jump + zero order leakage
    b4 = data["b4_worlds"]
    n_stat = sum(1 for w in b4 if w["regime_kind"] == "stationary")
    n_seq = sum(1 for w in b4 if w["regime_kind"] == "seq")
    n_jump = sum(1 for w in b4 if w["regime_kind"] == "jump")
    b4_disp_eq = 0
    b4_sym_eq = 0
    for w in b4:
        alpha_sorted = sorted(w["mode_alphabet"])
        if alpha_sorted == w["schedule"]:
            b4_disp_eq += 1
        sym_ordered = [m for m, _ in sorted(w["symptom_map"].items(), key=lambda kv: kv[1])]
        if sym_ordered == w["schedule"]:
            b4_sym_eq += 1
        for arm in ("Arm_OpaqueSummary", "Arm_SymptomOnly_NoPriorBit", "Arm_FollowableHandoff"):
            p0 = gb.build_b4_v2_prompt(w, arm, 0, None, w["symptom_map"][w["schedule"][0]])
            scan(f"{w['world_id']}:{arm}:g0", p0)
            p1 = gb.build_b4_v2_prompt(
                w, arm, 1, "neutral note",
                None if arm == "Arm_OpaqueSummary" else w["symptom_map"][w["schedule"][1]],
            )
            scan(f"{w['world_id']}:{arm}:g1", p1)
            if f"Valid operating modes: {json.dumps(alpha_sorted)}" not in p0:
                failures.append(f"B4_v2 display order not canonical in {w['world_id']}:{arm}")
            if arm == "Arm_SymptomOnly_NoPriorBit":
                if "pending_revision=" in p1 or "prior_mode=" in p1:
                    failures.append(f"B4_v2 prior bit leaked in {w['world_id']}:{arm}")
    if len(b4) != 16 or n_stat != 4 or n_seq != 6 or n_jump != 6:
        failures.append(f"B4_v2 balance mismatch: n={len(b4)} stat={n_stat} seq={n_seq} jump={n_jump}")
    if b4_disp_eq > 6 or b4_sym_eq > 6:
        failures.append(f"B4_v2 unexpected order correlation: disp={b4_disp_eq} sym={b4_sym_eq}")

    if leak_hits:
        failures.append(f"Forbidden token hits: {len(leak_hits)}")

    receipt = {
        "schema": "L11-PACK-B-V2-GATE0-RECEIPT",
        "seed": gb.SEED,
        "status": "PASS" if not failures else "FAIL",
        "prompts_scanned": prompts_scanned,
        "leak_hits_count": len(leak_hits),
        "leak_hits": leak_hits[:20],
        "b2_v2_initial_flip_count": flips,
        "b3_v2_consistent_count": cons,
        "b4_v2_counts": {"stationary": n_stat, "seq": n_seq, "jump": n_jump},
        "failures": failures,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return receipt


def main() -> int:
    receipt = run_audit()
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0 if receipt["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
