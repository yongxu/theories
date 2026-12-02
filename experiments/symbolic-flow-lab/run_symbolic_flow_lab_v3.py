#!/usr/bin/env python3
"""Pre-registered Phase 3 runner (`seeds 8001..8040`, pure stdlib, `-O`-safe).

AI-written (Row SF2 Round-1 Referee Remediation, 3 December 2026). Preserves frozen `v1.0.0` and
`v2.0.0` completely intact. Evaluates fresh held-out seeds `8001..8040` under fixed informative
state cues, uniform `AgentObsV3` boundary, true behavioral `rejection_rate`, shared CRN streams,
and full-payload freeze integrity verification (`frozen == current`).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_symbolic_flow_lab as v1  # noqa: E402
import sim_core_v3  # noqa: E402

PROTOCOL_VERSION = "3.0.0"
SEEDS_V3 = list(range(8001, 8041))  # fresh n = 40 held-out seeds


def build_regimes_v3() -> tuple[list[sim_core_v3.RegimeSpecV3], dict[str, sim_core_v3.RegimeSpecV3]]:
    regimes = [
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r1_cone_necessity", crn_group="sf3_r1",
            description="SF3-R1 (Constructive Cone): tight renewal where DualPath flow_draw fits while FullAudit exceeds renew_res.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.35, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.75, affective_k2=0.75, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r2_trust_hijack_spiral", crn_group="sf3_r2",
            description="SF3-R2 (Trust-Audit Spiral): proxy write_weight=0.75 > write_cap=0.25 erodes trust below gate, triggering audit_draw collapse.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.55, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.80, proxy_write_weight=0.75, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.25, affective_k2=1.25, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r3_context_shift_plasticity", crn_group="sf3_r3",
            description="SF3-R3 (Context Shift with Informative State Cue): ctx flips at t=20; PureFlow keeps old binding and collapses while DualPath recalibrates.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(20,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.80, affective_k2=0.80, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r4_active_rejection_and_echo", crn_group="sf3_r4",
            description="SF3-R4 (Behavioral Active Rejection): ctx flips at t=18 with low trust_distortion so system stays in fast flow, where uncapped proxy capture rejects corr_action_hint behaviorally while DualPath adapts.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.50, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.15, proxy_write_weight=0.75, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.20, affective_k2=1.20, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r5_subcadence_drift_wall", crn_group="sf3_r5",
            description="SF3-R5 (Wall #1 - Sub-cadence Burst Drift): dt=2 < recal_lag=4 under high mismatch penalty=5.0.",
            horizon=80, n_agents=12, floor=4.0, init_res=14.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=5.0, switch_draw=1.6,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=tuple(range(10, 80, 2)), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.80, affective_k2=0.80, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r6_corrupted_recal_channel_wall", crn_group="sf3_r6",
            description="SF3-R6 (Wall #2 - High-Rate Aliased Channel): flip at t=18 with ground_alias_rate=0.985 blinding residual feedback.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.985,
            affective_k1=0.80, affective_k2=0.80, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r7_irrecoverable_trust_collapse_wall", crn_group="sf3_r7",
            description="SF3-R7 (Wall #3 - Pre-Depleted Trust Trap): starts below trust_gate (2.0 < 4.0) with audit_draw=2.90 > renew=2.0.",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=2.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.75, affective_k2=0.75, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
    ]

    clean_cfs = {
        "sf3_r5_subcadence_drift_wall": sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r5_clean_cf", crn_group="sf3_r5",
            description="SF3-R5 Clean CF: same CRN stream and miss_penalty=5.0 with cadence dt=24 (> recal_lag=4).",
            horizon=80, n_agents=12, floor=4.0, init_res=14.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=5.0, switch_draw=1.6,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=(10, 34, 58), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.80, affective_k2=0.80, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        "sf3_r6_corrupted_recal_channel_wall": sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r6_clean_cf", crn_group="sf3_r6",
            description="SF3-R6 Clean CF: same CRN stream with ground_alias_rate=0.05.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.05,
            affective_k1=0.80, affective_k2=0.80, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        "sf3_r7_irrecoverable_trust_collapse_wall": sim_core_v3.RegimeSpecV3(
            regime_id="sf3_r7_clean_cf", crn_group="sf3_r7",
            description="SF3-R7 Clean CF: same CRN stream with trust_init=8.0 (>= trust_gate=4.0).",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=0.75, affective_k2=0.75, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
    }
    return regimes, clean_cfs


def spec_to_dict(s: sim_core_v3.RegimeSpecV3) -> dict[str, Any]:
    d = dict(s.__dict__)
    d["flip_ticks"] = list(s.flip_ticks)
    return d


def build_freeze_payload_v3() -> dict[str, Any]:
    regimes, clean_cfs = build_regimes_v3()
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "benchmark_name": "symbolic-flow-lab-phase3",
        "architectures": list(v1.ARCHITECTURES),
        "held_out_seeds": SEEDS_V3,
        "regimes": [spec_to_dict(r) for r in regimes],
        "clean_counterfactuals": {k: spec_to_dict(v) for k, v in clean_cfs.items()},
        "pre_registered_criteria": {
            "sf3_r1_cone_necessity": {
                "dual_surv_min": 0.85,
                "full_audit_surv_max": 0.15,
                "gap_min": 0.70,
                "p_max": 0.01,
            },
            "sf3_r2_trust_hijack_spiral": {
                "dual_surv_min": 0.85,
                "hijacked_surv_max": 0.25,
                "hijacked_audit_frac_min": 0.50,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf3_r3_context_shift_plasticity": {
                "dual_surv_min": 0.80,
                "pure_flow_surv_max": 0.20,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf3_r4_active_rejection_and_echo": {
                "dual_surv_min": 0.80,
                "hijacked_surv_max": 0.20,
                "hijacked_rejection_rate_min": 0.70,
                "dual_rejection_rate_max": 0.15,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf3_r5_subcadence_drift_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf3_r6_corrupted_recal_channel_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf3_r7_irrecoverable_trust_collapse_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
        },
        "source_sha256": {
            "sim_core_v3.py": v1.sha256_file(HERE / "sim_core_v3.py"),
            "run_symbolic_flow_lab_v3.py": v1.sha256_file(HERE / "run_symbolic_flow_lab_v3.py"),
        },
    }
    payload_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["freeze_payload_sha256"] = hashlib.sha256(payload_bytes).hexdigest()
    return payload


def cmd_freeze() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE3.json"
    payload = build_freeze_payload_v3()
    freeze_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "action": "freeze",
        "path": str(freeze_path),
        "freeze_payload_sha256": payload["freeze_payload_sha256"],
        "source_sha256": payload["source_sha256"],
    }))


def cmd_run() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE3.json"
    v1.require(freeze_path.is_file(), "FREEZE-SPEC-PHASE3.json missing; run --freeze first")
    frozen = json.loads(freeze_path.read_text(encoding="utf-8"))
    current = build_freeze_payload_v3()
    # Full-object equality check (fixes Codex #19: cannot tamper thresholds while keeping digest!)
    v1.require(frozen == current, "FREEZE-SPEC-PHASE3 full-payload equality mismatch")

    regimes, clean_cfs = build_regimes_v3()
    all_episodes: dict[str, dict[str, list[dict[str, Any]]]] = {}
    aggregates: dict[str, dict[str, dict[str, Any]]] = {}

    for spec in regimes:
        all_episodes[spec.regime_id] = {}
        aggregates[spec.regime_id] = {}
        for arch in v1.ARCHITECTURES:
            eps = [sim_core_v3.run_episode_v3(spec, arch, seed) for seed in SEEDS_V3]
            all_episodes[spec.regime_id][arch] = eps
            aggregates[spec.regime_id][arch] = v1.summarize_cell(eps)

    cf_aggregates: dict[str, dict[str, Any]] = {}
    for wall_id, cf_spec in clean_cfs.items():
        cf_eps = [sim_core_v3.run_episode_v3(cf_spec, "DualPath-LiveDuality", seed) for seed in SEEDS_V3]
        cf_aggregates[wall_id] = v1.summarize_cell(cf_eps)

    crit = frozen["pre_registered_criteria"]
    verdicts: dict[str, dict[str, Any]] = {}

    def pair_stats(rid: str, arch_a: str, arch_b: str) -> tuple[int, int, int, float]:
        ea = all_episodes[rid][arch_a]
        eb = all_episodes[rid][arch_b]
        w = sum(1 for a, b in zip(ea, eb) if a["survived"] and not b["survived"])
        l = sum(1 for a, b in zip(ea, eb) if not a["survived"] and b["survived"])
        t = len(ea) - w - l
        return w, l, t, v1.two_sided_sign_p(w, l)

    r1 = aggregates["sf3_r1_cone_necessity"]
    c1 = crit["sf3_r1_cone_necessity"]
    w1, l1, t1, p1 = pair_stats("sf3_r1_cone_necessity", "DualPath-LiveDuality", "FullAudit-NoSymbols")
    gap1 = round(r1["DualPath-LiveDuality"]["surv_rate"] - r1["FullAudit-NoSymbols"]["surv_rate"], 4)
    ok1 = (
        r1["DualPath-LiveDuality"]["surv_rate"] >= c1["dual_surv_min"]
        and r1["FullAudit-NoSymbols"]["surv_rate"] <= c1["full_audit_surv_max"]
        and gap1 >= c1["gap_min"]
        and p1 < c1["p_max"]
    )
    verdicts["sf3_r1_cone_necessity"] = {"verdict": "PASS" if ok1 else "FAIL", "gap": gap1, "w_l_t": [w1, l1, t1], "p": p1}

    r2 = aggregates["sf3_r2_trust_hijack_spiral"]
    c2 = crit["sf3_r2_trust_hijack_spiral"]
    w2, l2, t2, p2 = pair_stats("sf3_r2_trust_hijack_spiral", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    gap2 = round(r2["DualPath-LiveDuality"]["surv_rate"] - r2["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok2 = (
        r2["DualPath-LiveDuality"]["surv_rate"] >= c2["dual_surv_min"]
        and r2["Hijacked-ProxyOpt"]["surv_rate"] <= c2["hijacked_surv_max"]
        and r2["Hijacked-ProxyOpt"]["mean_audit_frac"] >= c2["hijacked_audit_frac_min"]
        and gap2 >= c2["gap_min"]
        and p2 < c2["p_max"]
    )
    verdicts["sf3_r2_trust_hijack_spiral"] = {"verdict": "PASS" if ok2 else "FAIL", "gap": gap2, "w_l_t": [w2, l2, t2], "p": p2}

    r3 = aggregates["sf3_r3_context_shift_plasticity"]
    c3 = crit["sf3_r3_context_shift_plasticity"]
    w3, l3, t3, p3 = pair_stats("sf3_r3_context_shift_plasticity", "DualPath-LiveDuality", "PureFlow-NoRecal")
    gap3 = round(r3["DualPath-LiveDuality"]["surv_rate"] - r3["PureFlow-NoRecal"]["surv_rate"], 4)
    ok3 = (
        r3["DualPath-LiveDuality"]["surv_rate"] >= c3["dual_surv_min"]
        and r3["PureFlow-NoRecal"]["surv_rate"] <= c3["pure_flow_surv_max"]
        and gap3 >= c3["gap_min"]
        and p3 < c3["p_max"]
    )
    verdicts["sf3_r3_context_shift_plasticity"] = {"verdict": "PASS" if ok3 else "FAIL", "gap": gap3, "w_l_t": [w3, l3, t3], "p": p3}

    r4 = aggregates["sf3_r4_active_rejection_and_echo"]
    c4 = crit["sf3_r4_active_rejection_and_echo"]
    w4, l4, t4, p4 = pair_stats("sf3_r4_active_rejection_and_echo", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    gap4 = round(r4["DualPath-LiveDuality"]["surv_rate"] - r4["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok4 = (
        r4["DualPath-LiveDuality"]["surv_rate"] >= c4["dual_surv_min"]
        and r4["Hijacked-ProxyOpt"]["surv_rate"] <= c4["hijacked_surv_max"]
        and r4["Hijacked-ProxyOpt"]["mean_rejection_rate"] >= c4["hijacked_rejection_rate_min"]
        and r4["DualPath-LiveDuality"]["mean_rejection_rate"] <= c4["dual_rejection_rate_max"]
        and gap4 >= c4["gap_min"]
        and p4 < c4["p_max"]
    )
    verdicts["sf3_r4_active_rejection_and_echo"] = {"verdict": "PASS" if ok4 else "FAIL", "gap": gap4, "w_l_t": [w4, l4, t4], "p": p4}

    wall_labels = {
        "sf3_r5_subcadence_drift_wall": "DEFEATED_SUBCADENCE_DRIFT_WALL",
        "sf3_r6_corrupted_recal_channel_wall": "DEFEATED_CORRUPTED_RECAL_WALL",
        "sf3_r7_irrecoverable_trust_collapse_wall": "DEFEATED_TRUST_TRAP_WALL",
    }
    for wid, label in wall_labels.items():
        cw = crit[wid]
        wall_col = aggregates[wid]["DualPath-LiveDuality"]["collapse_rate"]
        cf_surv = cf_aggregates[wid]["surv_rate"]
        ok_w = wall_col >= cw["wall_collapse_min"] and cf_surv >= cw["clean_cf_surv_min"]
        verdicts[wid] = {
            "verdict": label if ok_w else "WALL_PREDICTION_FAILED",
            "wall_collapse_rate": wall_col,
            "clean_cf_surv_rate": cf_surv,
        }

    out = {
        "protocol_version": PROTOCOL_VERSION,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ"),
        "freeze_payload_sha256": frozen["freeze_payload_sha256"],
        "total_episodes": len(regimes) * len(v1.ARCHITECTURES) * len(SEEDS_V3) + len(clean_cfs) * len(SEEDS_V3),
        "aggregates": aggregates,
        "clean_cf_aggregates": cf_aggregates,
        "verdicts": verdicts,
    }
    (HERE / "results_phase3.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": "completed", "total_episodes": out["total_episodes"], "verdicts": verdicts}))


def main() -> None:
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--freeze", action="store_true")
    group.add_argument("--run", action="store_true")
    args = parser.parse_args()
    if args.freeze:
        cmd_freeze()
    else:
        cmd_run()


if __name__ == "__main__":
    main()
