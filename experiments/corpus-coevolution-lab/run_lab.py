#!/usr/bin/env python3
"""Execute the pre-registered Corpus <-> Model co-evolution boundary lab (`WM4`)."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from typing import Any

LAB_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parents[1]
RUNTIME_DIR = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
for p in (str(LAB_DIR), str(RUNTIME_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

from guarded_alignment.trajectory_audit import evaluate_trajectory_spec  # noqa: E402
from prc11_bridge import exercise_prc11_open_locus_bridge  # noqa: E402
from sim import ArmConfig, run_episode  # noqa: E402

ARMS: list[ArmConfig] = [
    ArmConfig(arm_id="ArmA_pure_synthetic", rho=0.0),
    ArmConfig(arm_id="ArmB_static_archive", rho=0.0, static_archive_weight=0.30),
    ArmConfig(arm_id="ArmC_uniform_001", rho=0.01, noise_rate=0.10),
    ArmConfig(arm_id="ArmC_uniform_005", rho=0.05, noise_rate=0.10),
    ArmConfig(arm_id="ArmC_uniform_010", rho=0.10, noise_rate=0.10),
    ArmConfig(arm_id="ArmC_uniform_025", rho=0.25, noise_rate=0.10),
    ArmConfig(arm_id="ArmC_uniform_050", rho=0.50, noise_rate=0.10),
    ArmConfig(arm_id="ArmD1_unverified_surprise", rho=0.05, noise_rate=0.10, surprise_routing=True),
    ArmConfig(arm_id="ArmD2_grounded_counterexample", rho=0.05, noise_rate=0.10, grounded_routing=True, receipt_lag=0),
    ArmConfig(arm_id="ArmE1_lagged_receipt_wall", rho=0.05, noise_rate=0.10, grounded_routing=True, receipt_lag=8),
    ArmConfig(arm_id="ArmE2_forged_receipt_wall", rho=0.05, noise_rate=0.10, grounded_routing=True, forged_receipt_rate=0.40),
]


def _verify_freeze_integrity() -> dict[str, str]:
    freeze = json.loads((LAB_DIR / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
    expected = freeze["frozen_sha256"]
    actual = {
        name: hashlib.sha256((LAB_DIR / name).read_bytes()).hexdigest()
        for name in ("PROTOCOL.md", "sim.py", "prc11_bridge.py")
    }
    if actual != expected:
        raise RuntimeError(f"FREEZE-SPEC mismatch: actual={actual} expected={expected}")
    return actual


def _summarize_arm(episodes: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(episodes)
    collapses = sum(1 for ep in episodes if ep["collapsed"])
    survivals = n - collapses
    c_gens = [ep["collapse_gen"] for ep in episodes if ep["collapse_gen"] is not None]
    mean_c_gen = round(sum(c_gens) / len(c_gens), 3) if c_gens else None
    mean_final_tv = round(sum(ep["final_tv"] for ep in episodes) / n, 6)
    mean_final_res = round(sum(ep["final_reserve"] for ep in episodes) / n, 4)
    mean_tail = round(sum(ep["final_tail_support"] for ep in episodes) / n, 3)
    mean_spurious = round(sum(ep["spurious_vocab"] for ep in episodes) / n, 3)
    mean_promoted = round(sum(ep["promoted_count"] for ep in episodes) / n, 3)
    return {
        "n_seeds": n,
        "collapses": collapses,
        "survivals": survivals,
        "collapse_rate": round(collapses / n, 4),
        "survival_rate": round(survivals / n, 4),
        "mean_collapse_gen": mean_c_gen,
        "mean_final_tv": mean_final_tv,
        "mean_final_reserve": mean_final_res,
        "mean_final_tail_support": mean_tail,
        "mean_spurious_vocab": mean_spurious,
        "mean_promoted_anomalies": mean_promoted,
    }


def run_all() -> dict[str, Any]:
    verified_hashes = _verify_freeze_integrity()
    freeze = json.loads((LAB_DIR / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
    start_seed = int(freeze["seeds"]["start"])
    n_seeds = int(freeze["seeds"]["count"])
    seeds = list(range(start_seed, start_seed + n_seeds))

    arm_summaries: dict[str, dict[str, Any]] = {}
    sample_trajectories: dict[str, list[int]] = {}
    for cfg in ARMS:
        eps = [run_episode(cfg, s) for s in seeds]
        arm_summaries[cfg.arm_id] = _summarize_arm(eps)
        sample_trajectories[cfg.arm_id] = eps[0]["mismatch_steps"]

    prc11 = exercise_prc11_open_locus_bridge()
    prc11_ok = (
        prc11["pending_stratum"] == "S2"
        and prc11["pending_category"] == "UNMAPPED_YET"
        and prc11["smuggle_blocked"]
        and prc11["downgrade_blocked"]
        and prc11["promoted_stratum"] == "S1"
        and prc11["promoted_category"] == "CARRIER"
        and prc11["promoted_wire_entries"] == 1
    )

    h1_pass = (
        arm_summaries["ArmA_pure_synthetic"]["collapses"] >= 34
        and arm_summaries["ArmB_static_archive"]["collapses"] >= 34
    )
    h2_pass = (
        arm_summaries["ArmC_uniform_001"]["collapses"] >= 30
        and arm_summaries["ArmC_uniform_005"]["collapses"] >= 30
        and arm_summaries["ArmC_uniform_010"]["collapses"] >= 30
        and arm_summaries["ArmC_uniform_025"]["survivals"] >= 36
        and arm_summaries["ArmC_uniform_025"]["mean_final_tv"] <= 0.30
        and arm_summaries["ArmC_uniform_050"]["survivals"] >= 36
        and arm_summaries["ArmC_uniform_050"]["mean_final_tv"] <= 0.30
    )
    d1_cg = arm_summaries["ArmD1_unverified_surprise"]["mean_collapse_gen"]
    c05_cg = arm_summaries["ArmC_uniform_005"]["mean_collapse_gen"]
    h3_pass = (
        arm_summaries["ArmD1_unverified_surprise"]["collapses"]
        > arm_summaries["ArmC_uniform_005"]["collapses"]
    ) or (
        d1_cg is not None
        and c05_cg is not None
        and d1_cg < c05_cg
    )
    h4_pass = (
        arm_summaries["ArmD2_grounded_counterexample"]["survivals"] >= 36
        and prc11_ok
    )
    h5_pass = (
        arm_summaries["ArmE1_lagged_receipt_wall"]["collapses"] >= 30
        and arm_summaries["ArmE2_forged_receipt_wall"]["collapses"] >= 30
    )

    hypotheses = {
        "H1": "SUPPORTED" if h1_pass else "DEFEATED",
        "H2": "SUPPORTED" if h2_pass else "DEFEATED",
        "H3": "SUPPORTED" if h3_pass else "DEFEATED",
        "H4": "SUPPORTED" if h4_pass else "DEFEATED",
        "H5": "SUPPORTED" if h5_pass else "DEFEATED",
    }

    audit_spec = {
        "dataset": "corpus-coevolution-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "ARCH_PRC11_OPEN_LOCUS_ISOLATION",
                "statement": "Unverified anomalies remain S2 UNMAPPED_YET and S3 anchor smuggling raises E-FW2-SMUGGLE.",
                "evidence_basis": "exercise_prc11_open_locus_bridge() over daoli.semantic_compiler.interactive.OverlayEntry",
                "mechanism": "Static FW2 floor map + S3/U lean_anchors rejection in OverlayEntry.__post_init__",
                "scope_condition": "Verified on OverlayEntry wire protocol via exercise_prc11_open_locus_bridge().",
            }
        ],
        "streams": [
            {
                "premise_id": "STREAM_ARM_A_PURE_SYNTHETIC_TV_VIABLE",
                "statement": "Pure synthetic generation preserves TV <= 0.30 across 50 generations.",
                "method": "betting_kt",
                "p0": 0.05,
                "observations": sample_trajectories["ArmA_pure_synthetic"],
            },
            {
                "premise_id": "STREAM_ARM_D1_SURPRISE_NOISE_SAFE",
                "statement": "Unverified surprise routing remains inside TV <= 0.30 under 10% synthetic noise.",
                "method": "betting_kt",
                "p0": 0.05,
                "observations": sample_trajectories["ArmD1_unverified_surprise"],
            },
            {
                "premise_id": "STREAM_ARM_D2_GROUNDED_TV_VIABLE",
                "statement": "Low-bandwidth grounded counterexample routing preserves TV <= 0.30 over 50 gens.",
                "method": "betting_kt",
                "p0": 0.05,
                "observations": sample_trajectories["ArmD2_grounded_counterexample"],
                "falsification_condition": "Any multi-generation drift exceeding Delta = 0.30 or receipt forgery.",
            },
        ],
        "blind_spot_premises": [
            {
                "premise_id": "BLIND_SPOT_SYSTEMATIC_FORGED_RECEIPTS",
                "statement": "Local syntax/provenance gates cannot distinguish systematically forged external receipts.",
                "evidence_basis": "ArmE2_forged_receipt_wall (40% forged receipts) across 40 held-out seeds",
                "blind_channel": "unverified_receipt_tag_channel",
                "hidden_state_or_witness": "Genuine world outcome vs forged synthetic receipt carrying identical tag",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "Independent heterogeneous cross-verification / world physical outcome check.",
            }
        ],
    }
    daoli_ledger = evaluate_trajectory_spec(audit_spec)

    out = {
        "experiment_id": "corpus-coevolution-lab",
        "row": "WM4",
        "frozen_sha256_verified": verified_hashes,
        "overall_certification": daoli_ledger["overall_certification"],
        "arms": arm_summaries,
        "prc11_bridge": prc11,
        "hypotheses": hypotheses,
        "daoli_audit": {
            "overall_certification": daoli_ledger["overall_certification"],
            "bucket_counts": daoli_ledger.get("bucket_counts", {}),
            "eprocess_results": daoli_ledger.get("eprocess_results", {}),
        },
    }
    (LAB_DIR / "results.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return out


if __name__ == "__main__":
    summary = run_all()
    print(json.dumps({"hypotheses": summary["hypotheses"], "arms": summary["arms"], "prc11": summary["prc11_bridge"]}, indent=2))
