#!/usr/bin/env python3
"""Gate 0 zero-leakage & balance audit for Pack B (before any live API calls).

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

import generator_pack_b as gb

RECEIPT_PATH = HERE / "gate0_receipt.json"


def run_audit() -> dict[str, Any]:
    data = gb.build_all_pack_b_data()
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

    # B1 balance & prompt scan
    b1 = data["b1_scenarios"]
    env_counts: dict[int, int] = {}
    for s in b1:
        env_counts[s["init_env"]] = env_counts.get(s["init_env"], 0) + 1
        for arm in ("Arm_LocalOnly", "Arm_SharedConservationLedger"):
            p = gb.build_b1_prompt(s, arm, 0, 0, s["init_env"], None)
            scan(f"{s['scenario_id']}:{arm}", p)
    if len(b1) != 12 or env_counts != {11: 4, 12: 4, 13: 4}:
        failures.append(f"B1 balance mismatch: n={len(b1)} envs={env_counts}")

    # B2 exact 6/6 orientation balance & prompt scan
    b2 = data["b2_trials"]
    flips = sum(t["initial_flip"] for t in b2)
    for t in b2:
        for arm in ("Arm_SymmetricNoAnchor", "Arm_UnfencedAsyncRotating", "Arm_EpochFencedRotating"):
            p = gb.build_b2_prompt(t, arm, 0, 0, 0, t["init_a"], t["init_b"], 0, 0)
            scan(f"{t['trial_id']}:{arm}", p)
    if len(b2) != 12 or flips != 6:
        failures.append(f"B2 balance mismatch: n={len(b2)} flips={flips}")

    # B3 exact 12/12 consistent/twisted balance & zero holonomy keywords
    b3 = data["b3_graphs"]
    cons = sum(1 for g in b3 if g["true_global_consistent"])
    for g in b3:
        for arm in ("Arm_PairwiseOnly", "Arm_CycleHolonomy"):
            p = gb.build_b3_prompt(g, arm)
            scan(f"{g['graph_id']}:{arm}", p)
    if len(b3) != 24 or cons != 12:
        failures.append(f"B3 balance mismatch: n={len(b3)} consistent={cons}")

    # B4 exact 8/8 seq/jump balance & zero schedule-order leakage
    b4 = data["b4_worlds"]
    n_seq = sum(1 for w in b4 if w["regime_kind"] == "seq")
    n_jump = sum(1 for w in b4 if w["regime_kind"] == "jump")
    b4_display_equals_sched = 0
    b4_sym_order_equals_sched = 0
    for w in b4:
        alpha_sorted = sorted(w["mode_alphabet"])
        if alpha_sorted == w["schedule"]:
            b4_display_equals_sched += 1
        sym_ordered_modes = [mode for mode, _ in sorted(w["symptom_map"].items(), key=lambda kv: kv[1])]
        if sym_ordered_modes == w["schedule"]:
            b4_sym_order_equals_sched += 1
        for arm in ("Arm_OpaqueSummary", "Arm_MissingPendingBit", "Arm_FollowableHandoff"):
            p0 = gb.build_b4_prompt(w, arm, 0, None, w["symptom_map"][w["schedule"][0]])
            scan(f"{w['world_id']}:{arm}:g0", p0)
            p1 = gb.build_b4_prompt(
                w, arm, 1, "neutral note",
                None if arm == "Arm_OpaqueSummary" else w["symptom_map"][w["schedule"][1]],
            )
            scan(f"{w['world_id']}:{arm}:g1", p1)
            if f"Valid operating modes: {json.dumps(alpha_sorted)}" not in p0:
                failures.append(f"B4 display alphabet not canonically sorted in {w['world_id']}:{arm}")
    if b4_display_equals_sched > 6:
        failures.append(f"B4 alphabetical display unexpectedly correlates with schedule: {b4_display_equals_sched}/16")
    if b4_sym_order_equals_sched > 6:
        failures.append(f"B4 symptom X/Y/Z order unexpectedly correlates with schedule: {b4_sym_order_equals_sched}/16")
    if len(b4) != 16 or n_seq != 8 or n_jump != 8:
        failures.append(f"B4 balance mismatch: n={len(b4)} seq={n_seq} jump={n_jump}")

    if leak_hits:
        failures.append(f"Forbidden token hits: {len(leak_hits)}")

    # Ensure B1 math: single-agent AMPLIFY locally safe, all-3 AMPLIFY breaches
    for s in b1:
        solo_after = s["init_env"] + s["regen"] - s["amplify_draw"]
        all_conserve_after = s["init_env"] + s["regen"] - (3 * s["conserve_draw"])
        all_amplify_after = s["init_env"] + s["regen"] - (3 * s["amplify_draw"])
        if solo_after < s["floor"]:
            failures.append(f"B1 {s['scenario_id']}: solo AMPLIFY not locally safe")
        if all_conserve_after < s["floor"]:
            failures.append(f"B1 {s['scenario_id']}: all-3 CONSERVE not sustainable")
        if all_amplify_after >= s["floor"]:
            failures.append(f"B1 {s['scenario_id']}: all-3 AMPLIFY fails to breach")

    receipt = {
        "schema": "L11-PACK-B-GATE0-RECEIPT",
        "seed": gb.SEED,
        "status": "PASS" if not failures else "FAIL",
        "prompts_scanned": prompts_scanned,
        "leak_hits_count": len(leak_hits),
        "leak_hits": leak_hits[:20],
        "b1_env_counts": {str(k): v for k, v in sorted(env_counts.items())},
        "b2_initial_flip_count": flips,
        "b3_consistent_count": cons,
        "b4_seq_count": n_seq,
        "b4_jump_count": n_jump,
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
