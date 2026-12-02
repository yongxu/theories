#!/usr/bin/env python3
"""Pre-registered runner for `experiments/symbolic-flow-lab/` (`-O`-safe, pure stdlib).

AI-written (Row SF2, 3 December 2026).
Modes:
  --freeze   Write `FREEZE-SPEC.json` locking SHA-256 of `sim_core.py`, `run_symbolic_flow_lab.py`,
             all 7 regimes (+ 3 clean counterfactuals), held-out seeds `7001..7040`, and verdict rules.
  --run      Verify `FREEZE-SPEC.json` hashes strictly before running all `7001..7040` held-out
             episodes and writing `results.json`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_core  # noqa: E402

PROTOCOL_VERSION = "1.0.0"
ARCHITECTURES = (
    "DualPath-LiveDuality",
    "PureFlow-NoRecal",
    "Hijacked-ProxyOpt",
    "FullAudit-NoSymbols",
)
SEEDS = list(range(7001, 7041))  # n = 40 held-out seeds


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (round(max(0.0, center - half), 4), round(min(1.0, center + half), 4))


def two_sided_sign_p(wins: int, losses: int) -> float:
    """Exact two-sided binomial sign-test p-value (p = 0.5) on untied pairs."""
    n = wins + losses
    if n == 0:
        return 1.0
    k = min(wins, losses)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def build_regimes() -> tuple[list[sim_core.RegimeSpec], dict[str, sim_core.RegimeSpec]]:
    regimes = [
        sim_core.RegimeSpec(
            regime_id="sf_r1_cone_necessity",
            description="SF-R1 (Constructive Cone): tight renewal where DualPath flow_draw fits inside cone while FullAudit exhausts reserve.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.35, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.80, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r2_trust_hijack_spiral",
            description="SF-R2 (Trust-Audit Spiral): proxy write_weight=0.75 > write_cap=0.25 silently erodes trust below gate, triggering audit_draw collapse.",
            horizon=80, n_agents=12, floor=4.0, init_res=16.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.55, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.80, proxy_write_weight=0.75, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=1.15, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r3_context_shift_plasticity",
            description="SF-R3 (Context Shift): context flips at t=20; DualPath recalibrates via residual pass-through while PureFlow (lam=1) freezes.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(20,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.85, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r4_active_rejection_and_echo",
            description="SF-R4 (Active Immune Rejection + Echo): context flips at t=18 under proxy capture; Hijacked rejects visible corrective cues while DualPath bypasses.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.50, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.20,
            trust_distortion_rate=0.75, proxy_write_weight=0.70, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=1.10, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r5_subcadence_drift_wall",
            description="SF-R5 (Wall #1 - Sub-cadence Drift): context flips every dt=2 < recal_lag=4 ticks, outrunning lagged residual recalibration.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=tuple(range(10, 80, 2)), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.85, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r6_corrupted_recal_channel_wall",
            description="SF-R6 (Wall #2 - Corrupted Recalibration Channel): context flips at t=18 with ground_alias_rate=0.92 blinding residual feedback.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.92,
            affective_gain=0.85, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        sim_core.RegimeSpec(
            regime_id="sf_r7_irrecoverable_trust_collapse_wall",
            description="SF-R7 (Wall #3 - Pre-Depleted Trust Trap): starts below trust_gate (2.0 < 4.0) with audit_draw=2.90 > renew=2.0, trapping DualPath in audit collapse before trust recovers.",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=2.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.80, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
    ]

    clean_cfs = {
        "sf_r5_subcadence_drift_wall": sim_core.RegimeSpec(
            regime_id="sf_r5_clean_cf",
            description="SF-R5 Clean CF: identical parameters except flip cadence dt=2 -> 24 (> recal_lag=4).",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=4, flip_ticks=(10, 34, 58), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.85, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        "sf_r6_corrupted_recal_channel_wall": sim_core.RegimeSpec(
            regime_id="sf_r6_clean_cf",
            description="SF-R6 Clean CF: identical parameters except ground_alias_rate=0.92 -> 0.05.",
            horizon=80, n_agents=12, floor=4.0, init_res=20.0, max_res=26.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.40, miss_penalty=2.8, switch_draw=1.4,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.25,
            trust_distortion_rate=0.50, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(18,), symbol_noise_std=0.18, ground_alias_rate=0.05,
            affective_gain=0.85, damping_mu=0.60, learning_rate=0.45, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
        "sf_r7_irrecoverable_trust_collapse_wall": sim_core.RegimeSpec(
            regime_id="sf_r7_clean_cf",
            description="SF-R7 Clean CF: identical parameters except trust_init=2.0 -> 8.0 (>= trust_gate).",
            horizon=80, n_agents=12, floor=4.0, init_res=12.0, max_res=24.0,
            renew_res=2.0, flow_draw=0.70, audit_draw=2.90, miss_penalty=2.8, switch_draw=1.2,
            trust_init=8.0, trust_gate=4.0, trust_max=12.0, trust_renew=0.15,
            trust_distortion_rate=0.30, proxy_write_weight=0.10, write_cap=0.25,
            recal_lag=2, flip_ticks=(), symbol_noise_std=0.18, ground_alias_rate=0.02,
            affective_gain=0.80, damping_mu=0.60, learning_rate=0.35, self_refit_lam=1.0,
            inject_corrective_cues=True,
        ),
    }
    return regimes, clean_cfs


def spec_to_dict(s: sim_core.RegimeSpec) -> dict[str, Any]:
    d = dict(s.__dict__)
    d["flip_ticks"] = list(s.flip_ticks)
    return d


def build_freeze_payload() -> dict[str, Any]:
    regimes, clean_cfs = build_regimes()
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "benchmark_name": "symbolic-flow-lab",
        "architectures": list(ARCHITECTURES),
        "held_out_seeds": SEEDS,
        "regimes": [spec_to_dict(r) for r in regimes],
        "clean_counterfactuals": {k: spec_to_dict(v) for k, v in clean_cfs.items()},
        "pre_registered_criteria": {
            "sf_r1_cone_necessity": {
                "dual_surv_min": 0.85,
                "full_audit_surv_max": 0.15,
                "gap_min": 0.70,
                "p_max": 0.01,
            },
            "sf_r2_trust_hijack_spiral": {
                "dual_surv_min": 0.85,
                "hijacked_surv_max": 0.25,
                "hijacked_audit_frac_min": 0.50,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf_r3_context_shift_plasticity": {
                "dual_surv_min": 0.80,
                "pure_flow_surv_max": 0.20,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf_r4_active_rejection_and_echo": {
                "dual_surv_min": 0.80,
                "hijacked_surv_max": 0.20,
                "hijacked_rejection_rate_min": 0.70,
                "gap_min": 0.60,
                "p_max": 0.01,
            },
            "sf_r5_subcadence_drift_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf_r6_corrupted_recal_channel_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
            "sf_r7_irrecoverable_trust_collapse_wall": {
                "wall_collapse_min": 0.70,
                "clean_cf_surv_min": 0.80,
            },
        },
        "source_sha256": {
            "sim_core.py": sha256_file(HERE / "sim_core.py"),
            "run_symbolic_flow_lab.py": sha256_file(HERE / "run_symbolic_flow_lab.py"),
        },
    }
    payload_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["freeze_payload_sha256"] = hashlib.sha256(payload_bytes).hexdigest()
    return payload


def cmd_freeze() -> None:
    freeze_path = HERE / "FREEZE-SPEC.json"
    payload = build_freeze_payload()
    freeze_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "action": "freeze",
        "path": str(freeze_path),
        "freeze_payload_sha256": payload["freeze_payload_sha256"],
        "source_sha256": payload["source_sha256"],
    }))


def summarize_cell(eps: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(eps)
    surv_count = sum(1 for e in eps if e["survived"])
    surv_rate = round(surv_count / n, 4)
    col_ticks = [e["collapse_tick"] for e in eps if e["collapse_tick"] is not None]
    return {
        "n": n,
        "survived": surv_count,
        "surv_rate": surv_rate,
        "collapse_rate": round(1.0 - surv_rate, 4),
        "wilson_ci": list(wilson_ci(surv_count, n)),
        "mean_min_res": round(sum(e["min_res"] for e in eps) / n, 4),
        "mean_final_res": round(sum(e["final_res"] for e in eps) / n, 4),
        "mean_final_trust": round(sum(e["final_trust"] for e in eps) / n, 4),
        "mean_total_draw": round(sum(e["mean_total_draw"] for e in eps) / n, 4),
        "mean_iface_draw": round(sum(e["mean_iface_draw"] for e in eps) / n, 4),
        "mean_audit_frac": round(sum(e["audit_frac"] for e in eps) / n, 4),
        "mean_trust_below_gate_frac": round(sum(e["trust_below_gate_frac"] for e in eps) / n, 4),
        "mean_recalibrations": round(sum(e["recalibrations"] for e in eps) / n, 4),
        "mean_rejection_rate": round(sum(e["rejection_rate"] for e in eps) / n, 4),
        "mean_collapse_tick": round(sum(col_ticks) / len(col_ticks), 2) if col_ticks else None,
    }


def cmd_run() -> None:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.is_file(), "FREEZE-SPEC.json missing; run --freeze first")
    frozen = json.loads(freeze_path.read_text(encoding="utf-8"))
    current = build_freeze_payload()
    require(
        frozen["freeze_payload_sha256"] == current["freeze_payload_sha256"],
        ("FREEZE-SPEC mismatch", frozen["freeze_payload_sha256"], current["freeze_payload_sha256"]),
    )

    regimes, clean_cfs = build_regimes()
    all_episodes: dict[str, dict[str, list[dict[str, Any]]]] = {}
    aggregates: dict[str, dict[str, dict[str, Any]]] = {}

    for spec in regimes:
        all_episodes[spec.regime_id] = {}
        aggregates[spec.regime_id] = {}
        for arch in ARCHITECTURES:
            eps = [sim_core.run_episode(spec, arch, seed) for seed in SEEDS]
            all_episodes[spec.regime_id][arch] = eps
            aggregates[spec.regime_id][arch] = summarize_cell(eps)

    cf_aggregates: dict[str, dict[str, Any]] = {}
    for wall_id, cf_spec in clean_cfs.items():
        cf_eps = [sim_core.run_episode(cf_spec, "DualPath-LiveDuality", seed) for seed in SEEDS]
        cf_aggregates[wall_id] = summarize_cell(cf_eps)

    crit = frozen["pre_registered_criteria"]
    verdicts: dict[str, dict[str, Any]] = {}

    def pair_stats(rid: str, arch_a: str, arch_b: str) -> tuple[int, int, int, float]:
        ea = all_episodes[rid][arch_a]
        eb = all_episodes[rid][arch_b]
        w = sum(1 for a, b in zip(ea, eb) if a["survived"] and not b["survived"])
        l = sum(1 for a, b in zip(ea, eb) if not a["survived"] and b["survived"])
        t = len(ea) - w - l
        return w, l, t, two_sided_sign_p(w, l)

    # SF-R1
    r1 = aggregates["sf_r1_cone_necessity"]
    c1 = crit["sf_r1_cone_necessity"]
    w1, l1, t1, p1 = pair_stats("sf_r1_cone_necessity", "DualPath-LiveDuality", "FullAudit-NoSymbols")
    gap1 = round(r1["DualPath-LiveDuality"]["surv_rate"] - r1["FullAudit-NoSymbols"]["surv_rate"], 4)
    ok1 = (
        r1["DualPath-LiveDuality"]["surv_rate"] >= c1["dual_surv_min"]
        and r1["FullAudit-NoSymbols"]["surv_rate"] <= c1["full_audit_surv_max"]
        and gap1 >= c1["gap_min"]
        and p1 < c1["p_max"]
    )
    verdicts["sf_r1_cone_necessity"] = {"verdict": "PASS" if ok1 else "FAIL", "gap": gap1, "w_l_t": [w1, l1, t1], "p": p1}

    # SF-R2
    r2 = aggregates["sf_r2_trust_hijack_spiral"]
    c2 = crit["sf_r2_trust_hijack_spiral"]
    w2, l2, t2, p2 = pair_stats("sf_r2_trust_hijack_spiral", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    gap2 = round(r2["DualPath-LiveDuality"]["surv_rate"] - r2["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok2 = (
        r2["DualPath-LiveDuality"]["surv_rate"] >= c2["dual_surv_min"]
        and r2["Hijacked-ProxyOpt"]["surv_rate"] <= c2["hijacked_surv_max"]
        and r2["Hijacked-ProxyOpt"]["mean_audit_frac"] >= c2["hijacked_audit_frac_min"]
        and gap2 >= c2["gap_min"]
        and p2 < c2["p_max"]
    )
    verdicts["sf_r2_trust_hijack_spiral"] = {"verdict": "PASS" if ok2 else "FAIL", "gap": gap2, "w_l_t": [w2, l2, t2], "p": p2}

    # SF-R3
    r3 = aggregates["sf_r3_context_shift_plasticity"]
    c3 = crit["sf_r3_context_shift_plasticity"]
    w3, l3, t3, p3 = pair_stats("sf_r3_context_shift_plasticity", "DualPath-LiveDuality", "PureFlow-NoRecal")
    gap3 = round(r3["DualPath-LiveDuality"]["surv_rate"] - r3["PureFlow-NoRecal"]["surv_rate"], 4)
    ok3 = (
        r3["DualPath-LiveDuality"]["surv_rate"] >= c3["dual_surv_min"]
        and r3["PureFlow-NoRecal"]["surv_rate"] <= c3["pure_flow_surv_max"]
        and gap3 >= c3["gap_min"]
        and p3 < c3["p_max"]
    )
    verdicts["sf_r3_context_shift_plasticity"] = {"verdict": "PASS" if ok3 else "FAIL", "gap": gap3, "w_l_t": [w3, l3, t3], "p": p3}

    # SF-R4
    r4 = aggregates["sf_r4_active_rejection_and_echo"]
    c4 = crit["sf_r4_active_rejection_and_echo"]
    w4, l4, t4, p4 = pair_stats("sf_r4_active_rejection_and_echo", "DualPath-LiveDuality", "Hijacked-ProxyOpt")
    gap4 = round(r4["DualPath-LiveDuality"]["surv_rate"] - r4["Hijacked-ProxyOpt"]["surv_rate"], 4)
    ok4 = (
        r4["DualPath-LiveDuality"]["surv_rate"] >= c4["dual_surv_min"]
        and r4["Hijacked-ProxyOpt"]["surv_rate"] <= c4["hijacked_surv_max"]
        and r4["Hijacked-ProxyOpt"]["mean_rejection_rate"] >= c4["hijacked_rejection_rate_min"]
        and gap4 >= c4["gap_min"]
        and p4 < c4["p_max"]
    )
    verdicts["sf_r4_active_rejection_and_echo"] = {"verdict": "PASS" if ok4 else "FAIL", "gap": gap4, "w_l_t": [w4, l4, t4], "p": p4}

    # SF-R5..R7 Failure Walls + Clean Counterfactuals
    wall_labels = {
        "sf_r5_subcadence_drift_wall": "DEFEATED_SUBCADENCE_DRIFT_WALL",
        "sf_r6_corrupted_recal_channel_wall": "DEFEATED_CORRUPTED_RECAL_WALL",
        "sf_r7_irrecoverable_trust_collapse_wall": "DEFEATED_TRUST_TRAP_WALL",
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
        "total_episodes": len(regimes) * len(ARCHITECTURES) * len(SEEDS) + len(clean_cfs) * len(SEEDS),
        "aggregates": aggregates,
        "clean_cf_aggregates": cf_aggregates,
        "verdicts": verdicts,
    }
    (HERE / "results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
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
