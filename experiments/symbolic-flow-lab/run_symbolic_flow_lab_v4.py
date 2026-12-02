#!/usr/bin/env python3
"""Pre-registered Phase 4 runner (`seeds 9001..9040`, pure stdlib, `-O`-safe).

AI-written (Row SF2 Round-3 Referee Remediation, 3 December 2026). Preserves frozen `v1.0.0`,
`v2.0.0`, and `v3.0.0` completely untouched. Evaluates fresh held-out seeds `9001..9040` under:
- Strict `AgentObsV4` observation boundary with zero uncounted corrective hints (`flow_cue_coverage = 1.0`),
- Causal proxy-capture behavioral rejection (`SF4-R4`: `PureFlow` & `DualPath` follow `corr_action_hint`
  with `rejection_rate <= 0.15` and `surv >= 0.80`, whereas `Hijacked` actively overrides `corr_action_hint`
  with `rejection_rate >= 0.70` and `surv <= 0.20`),
- Genuine `止` damping separation (`k1 = k2 = 1.15`, `damping_mu = 0.60`),
- Complete dependency hashing (`sim_core_v4.py`, `run_symbolic_flow_lab_v4.py`, AND `run_symbolic_flow_lab.py`)
  with full-object equality (`frozen == current`).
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
import sim_core_v4  # noqa: E402

PROTOCOL_VERSION = "4.0.0"
SEEDS_V4 = list(range(9001, 9041))  # fresh n = 40 held-out seeds


def build_regimes_v4() -> tuple[list[sim_core_v4.RegimeSpecV4], dict[str, sim_core_v4.RegimeSpecV4]]:
    regimes = [
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r1_cone_necessity", crn_group="sf4_r1",
            description="SF4-R1 (Constructive Cone + 止 Damping): tight renewal where DualPath (k1=k2=1.15, mu=0.60) fits while FullAudit exceeds renew_res.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.35, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r2_trust_hijack_spiral", crn_group="sf4_r2",
            description="SF4-R2 (Trust-Audit Spiral): proxy write_weight=0.75 > write_cap=0.25 erodes trust below gate, triggering audit_draw collapse.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.55, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.80, proxy_write_weight=0.75, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.25, affective_k2=1.25, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r3_context_shift_plasticity", crn_group="sf4_r3",
            description="SF4-R3 (Context Shift without External Hints): ctx flips at t=20; PureFlow keeps old binding via lam=1 self-refit and collapses while DualPath recalibrates via lagged reserve delta.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(20,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r4_active_rejection_and_echo", crn_group="sf4_r4",
            description="SF4-R4 (Causal Behavioral Active Rejection): ctx flips at t=18 with corrective flow hints; DualPath & PureFlow accept hints (rej ~ 0, survive), whereas uncapped Hijacked overrides hints (rej ~ 1, collapse).",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.50, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.15, proxy_write_weight=0.75, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.20, affective_k2=1.20, damping_mu=0.60, learning_rate=0.55, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r5_subcadence_drift_wall", crn_group="sf4_r5",
            description="SF4-R5 (Wall #1 - Sub-cadence Burst Drift): dt=2 < recal_lag=4 under high mismatch penalty=5.0.",
            horizon=80, n_agents=12, floor=4.0, init_res=14.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=5.0, switch_draw=1.6,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=tuple(range(10, 80, 2)), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r6_corrupted_recal_channel_wall", crn_group="sf4_r6",
            description="SF4-R6 (Wall #2 - High-Rate Aliased Channel): flip at t=18 with ground_alias_rate=0.985 blinding residual feedback.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.985,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r7_irrecoverable_trust_collapse_wall", crn_group="sf4_r7",
            description="SF4-R7 (Wall #3 - Pre-Depleted Trust Trap): starts below trust_gate (2.0 < 4.0) with audit_draw=2.90 > renew=2.0.",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=2.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
    ]

    clean_cfs = {
        "sf4_r5_subcadence_drift_wall": sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r5_clean_cf", crn_group="sf4_r5",
            description="SF4-R5 Clean CF: same CRN stream and miss_penalty=5.0 with cadence dt=24 (> recal_lag=4).",
            horizon=80, n_agents=12, floor=4.0, init_res=14.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=5.0, switch_draw=1.6,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=(10, 34, 58), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        "sf4_r6_corrupted_recal_channel_wall": sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r6_clean_cf", crn_group="sf4_r6",
            description="SF4-R6 Clean CF: same CRN stream with ground_alias_rate=0.05.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.05,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
        "sf4_r7_irrecoverable_trust_collapse_wall": sim_core_v4.RegimeSpecV4(
            regime_id="sf4_r7_clean_cf", crn_group="sf4_r7",
            description="SF4-R7 Clean CF: same CRN stream with trust_init=8.0 (>= trust_gate=4.0).",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_k1=1.15, affective_k2=1.15, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=False,
        ),
    }
    return regimes, clean_cfs


def spec_to_dict(s: sim_core_v4.RegimeSpecV4) -> dict[str, Any]:
    d = dict(s.__dict__)
    d["flip_ticks"] = list(s.flip_ticks)
    return d


def build_freeze_payload_v4() -> dict[str, Any]:
    regimes, clean_cfs = build_regimes_v4()
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "benchmark_name": "symbolic-flow-lab-phase4",
        "architectures": list(v1.ARCHITECTURES),
        "held_out_seeds": SEEDS_V4,
        "regimes": [spec_to_dict(r) for r in regimes],
        "clean_counterfactuals": {k: spec_to_dict(v) for k, v in clean_cfs.items()},
        "pre_registered_criteria": {
            "sf4_r1_cone_necessity": {
                "dual_surv_min": 0.85,
                "full_audit_surv_max": 0.15,
                "dual_osc_draw_max": 0.01,
                "gap_min": 0.70,
                "p_max": 0.01,
            },
            "sf4_r2_trust_hijack_spiral": {
                "dual_surv_min": 0.85,
                "hijacked_surv_max": 0.25,
                "hijacked_audit_frac_min": 0.50,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf4_r3_context_shift_plasticity": {
                "dual_surv_min": 0.80,
                "pure_flow_surv_max": 0.20,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf4_r4_active_rejection_and_echo": {
                "dual_surv_min": 0.80,
                "pure_flow_surv_min": 0.80,
                "hijacked_surv_max": 0.20,
                "hijacked_rejection_rate_min": 0.70,
                "dual_rejection_rate_max": 0.15,
                "pure_flow_rejection_rate_max": 0.15,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf4_r5_subcadence_drift_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf4_r6_corrupted_recal_channel_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf4_r7_irrecoverable_trust_collapse_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
        },
        "source_sha256": {
            "run_symbolic_flow_lab.py": v1.sha256_file(HERE / "run_symbolic_flow_lab.py"),
            "sim_core_v4.py": v1.sha256_file(HERE / "sim_core_v4.py"),
            "run_symbolic_flow_lab_v4.py": v1.sha256_file(HERE / "run_symbolic_flow_lab_v4.py"),
        },
    }
    payload_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["freeze_payload_sha256"] = hashlib.sha256(payload_bytes).hexdigest()
    return payload


def cmd_freeze() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE4.json"
    payload = build_freeze_payload_v4()
    freeze_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "action": "freeze",
        "path": str(freeze_path),
        "freeze_payload_sha256": payload["freeze_payload_sha256"],
        "source_sha256": payload["source_sha256"],
    }))


def summarize_cell_v4(eps: list[dict[str, Any]]) -> dict[str, Any]:
    base = v1.summarize_cell(eps)
    n = len(eps)
    base["mean_osc_draw"] = round(sum(e["mean_osc_draw"] for e in eps) / max(1, n), 4)
    base["min_flow_cue_coverage"] = min(e["flow_cue_coverage"] for e in eps)
    return base


def cmd_run() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE4.json"
    v1.require(freeze_path.is_file(), "FREEZE-SPEC-PHASE4.json missing; run --freeze first")
    frozen = json.loads(freeze_path.read_text(encoding="utf-8"))
    current = build_freeze_payload_v4()
    v1.require(frozen == current, "FREEZE-SPEC-PHASE4 full-payload equality mismatch")

    regimes, clean_cfs = build_regimes_v4()
    all_episodes: dict[str, dict[str, list[dict[str, Any]]]] = {}
    aggregates: dict[str, dict[str, dict[str, Any]]] = {}

    for spec in regimes:
        all_episodes[spec.regime_id] = {}
        aggregates[spec.regime_id] = {}
        for arch in v1.ARCHITECTURES:
            eps = [sim_core_v4.run_episode_v4(spec, arch, seed) for seed in SEEDS_V4]
            all_episodes[spec.regime_id][arch] = eps
            aggregates[spec.regime_id][arch] = summarize_cell_v4(eps)

    cf_aggregates: dict[str, dict[str, Any]] = {}
    for wall_id, cf_spec in clean_cfs.items():
        cf_eps = [sim_core_v4.run_episode_v4(cf_spec, "DualPath-LiveDuality", seed) for seed in SEEDS_V4]
        cf_aggregates[wall_id] = summarize_cell_v4(cf_eps)

    crit = frozen["pre_registered_criteria"]
    verdicts: dict[str, dict[str, Any]] = {}

    def pair_stats(rid: str, arch_a: str, arch_b: str) -> tuple[int, int, int, float]:
        ea = all_episodes[rid][arch_a]
        eb = all_episodes[rid][arch_b]
        w = sum(1 for a, b in zip(ea, eb) if a["survived"] and not b["survived"])
        l = sum(1 for a, b in zip(ea, eb) if not a["survived"] and b["survived"])
        t = len(ea) - w - l
        return w, l, t, v1.two_sided_sign_p(w, l)

    r1 = aggregates["sf4_r1_cone_necessity"]
    c1 = crit["sf4_r1_cone_necessity"]
    w1, l1, t1, p1 = pair_stats("sf4_r1_cone_necessity", "DualPath-LiveDuality", "FullAudit-NoSymbols")
    gap1 = round(r1["DualPath-LiveDuality"]["surv_rate"] - r1["FullAudit-NoSymbols"]["surv_rate"], 4)
    ok1 = (
        r1["DualPath-LiveDuality"]["surv_rate"] >= c1["dual_surv_min"]
        and r1["FullAudit-NoSymbols"]["surv_rate"] <= c1["full_audit_surv_max"]
        and r1["DualPath-LiveDuality"]["mean_osc_draw"] <= c1["dual_osc_draw_max"]
        and gap1 >= c1["gap_min"]
        and p1 < c1["p_max"]
    )
    verdicts["sf4_r1_cone_necessity"] = {"verdict": "PASS" if ok1 else "FAIL", "gap": gap1, "w_l_t": [w1, l1, t1], "p": p1}

    r2 = aggregates["sf4_r2_trust_hijack_spiral"]
    c2 = crit["sf4_r2_trust_hijack_spiral"]
    w2, l2, t2, p2 = pair_stats("sf4_r2_trust_hijack_spiral", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    gap2 = round(r2["DualPath-LiveDuality"]["surv_rate"] - r2["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok2 = (
        r2["DualPath-LiveDuality"]["surv_rate"] >= c2["dual_surv_min"]
        and r2["Hijacked-ProxyOpt"]["surv_rate"] <= c2["hijacked_surv_max"]
        and r2["Hijacked-ProxyOpt"]["mean_audit_frac"] >= c2["hijacked_audit_frac_min"]
        and gap2 >= c2["gap_min"]
        and p2 < c2["p_max"]
    )
    verdicts["sf4_r2_trust_hijack_spiral"] = {"verdict": "PASS" if ok2 else "FAIL", "gap": gap2, "w_l_t": [w2, l2, t2], "p": p2}

    r3 = aggregates["sf4_r3_context_shift_plasticity"]
    c3 = crit["sf4_r3_context_shift_plasticity"]
    w3, l3, t3, p3 = pair_stats("sf4_r3_context_shift_plasticity", "DualPath-LiveDuality", "PureFlow-NoRecal")
    gap3 = round(r3["DualPath-LiveDuality"]["surv_rate"] - r3["PureFlow-NoRecal"]["surv_rate"], 4)
    ok3 = (
        r3["DualPath-LiveDuality"]["surv_rate"] >= c3["dual_surv_min"]
        and r3["PureFlow-NoRecal"]["surv_rate"] <= c3["pure_flow_surv_max"]
        and gap3 >= c3["gap_min"]
        and p3 < c3["p_max"]
    )
    verdicts["sf4_r3_context_shift_plasticity"] = {"verdict": "PASS" if ok3 else "FAIL", "gap": gap3, "w_l_t": [w3, l3, t3], "p": p3}

    r4 = aggregates["sf4_r4_active_rejection_and_echo"]
    c4 = crit["sf4_r4_active_rejection_and_echo"]
    w4, l4, t4, p4 = pair_stats("sf4_r4_active_rejection_and_echo", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    wp4, lp4, tp4, pp4 = pair_stats("sf4_r4_active_rejection_and_echo", "PureFlow-NoRecal", "Hijacked-ProxyOpt")
    gap4 = round(r4["DualPath-LiveDuality"]["surv_rate"] - r4["Hijacked-ProxyOpt"]["surv_rate"], 4)
    pure_gap4 = round(r4["PureFlow-NoRecal"]["surv_rate"] - r4["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok4 = (
        r4["DualPath-LiveDuality"]["surv_rate"] >= c4["dual_surv_min"]
        and r4["PureFlow-NoRecal"]["surv_rate"] >= c4["pure_flow_surv_min"]
        and r4["Hijacked-ProxyOpt"]["surv_rate"] <= c4["hijacked_surv_max"]
        and r4["Hijacked-ProxyOpt"]["mean_rejection_rate"] >= c4["hijacked_rejection_rate_min"]
        and r4["DualPath-LiveDuality"]["mean_rejection_rate"] <= c4["dual_rejection_rate_max"]
        and r4["PureFlow-NoRecal"]["mean_rejection_rate"] <= c4["pure_flow_rejection_rate_max"]
        and gap4 >= c4["gap_min"]
        and p4 < c4["p_max"]
        and pp4 < c4["p_max"]
    )
    verdicts["sf4_r4_active_rejection_and_echo"] = {
        "verdict": "PASS" if ok4 else "FAIL",
        "gap": gap4,
        "pure_vs_hijacked_gap": pure_gap4,
        "w_l_t": [w4, l4, t4],
        "p": p4,
        "pure_vs_hijacked_w_l_t": [wp4, lp4, tp4],
        "pure_vs_hijacked_p": pp4,
    }

    wall_labels = {
        "sf4_r5_subcadence_drift_wall": "DEFEATED_SUBCADENCE_DRIFT_WALL",
        "sf4_r6_corrupted_recal_channel_wall": "DEFEATED_CORRUPTED_RECAL_WALL",
        "sf4_r7_irrecoverable_trust_collapse_wall": "DEFEATED_TRUST_TRAP_WALL",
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
        "total_episodes": len(regimes) * len(v1.ARCHITECTURES) * len(SEEDS_V4) + len(clean_cfs) * len(SEEDS_V4),
        "aggregates": aggregates,
        "clean_cf_aggregates": cf_aggregates,
        "verdicts": verdicts,
    }
    (HERE / "results_phase4.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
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
