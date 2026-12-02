#!/usr/bin/env python3
"""Pre-registered Phase 2 runner for `experiments/symbolic-flow-lab/` (`-O`-safe, pure stdlib).

AI-written (Row SF2 Phase 2, 3 December 2026). Preserves frozen `v1.0.0` completely intact.
Modes:
  --freeze   Write `FREEZE-SPEC-PHASE2.json` BEFORE running `v2.0.0`.
  --run      Verify `FREEZE-SPEC-PHASE2.json` hashes strictly and write `results_phase2.json`.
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
import sim_core  # noqa: E402
import sim_core_v2  # noqa: E402

PROTOCOL_VERSION = "2.0.0"


def build_regimes_v2() -> tuple[list[sim_core.RegimeSpec], dict[str, sim_core.RegimeSpec]]:
    regimes, clean_cfs = v1.build_regimes()
    # Update SF-R5 (and its matched clean CF) to miss_penalty=3.6 so alternating dt=2 flips
    # create genuine net deficit (0.5*3.6 + 0.7 = 2.5 > renew=2.0), testing the sub-cadence wall.
    out_regimes = []
    for r in regimes:
        if r.regime_id == "sf_r5_subcadence_drift_wall":
            d = dict(r.__dict__)
            d["miss_penalty"] = 3.6
            d["description"] = "SF-R5 v2 (Wall #1 - Sub-cadence Drift): dt=2 < recal_lag=4 with miss_penalty=3.6 creating net burst deficit."
            out_regimes.append(sim_core.RegimeSpec(**d))
        else:
            out_regimes.append(r)

    d_cf5 = dict(clean_cfs["sf_r5_subcadence_drift_wall"].__dict__)
    d_cf5["miss_penalty"] = 3.6
    d_cf5["description"] = "SF-R5 v2 Clean CF: matched miss_penalty=3.6 with flip cadence dt=24 (> recal_lag=4)."
    clean_cfs["sf_r5_subcadence_drift_wall"] = sim_core.RegimeSpec(**d_cf5)
    return out_regimes, clean_cfs


def build_freeze_payload_v2() -> dict[str, Any]:
    base = v1.build_freeze_payload()
    regimes, clean_cfs = build_regimes_v2()
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "benchmark_name": "symbolic-flow-lab-phase2",
        "architectures": list(v1.ARCHITECTURES),
        "held_out_seeds": list(v1.SEEDS),
        "regimes": [v1.spec_to_dict(r) for r in regimes],
        "clean_counterfactuals": {k: v1.spec_to_dict(v) for k, v in clean_cfs.items()},
        "pre_registered_criteria": base["pre_registered_criteria"],
        "source_sha256": {
            "sim_core.py": v1.sha256_file(HERE / "sim_core.py"),
            "sim_core_v2.py": v1.sha256_file(HERE / "sim_core_v2.py"),
            "run_symbolic_flow_lab.py": v1.sha256_file(HERE / "run_symbolic_flow_lab.py"),
            "run_symbolic_flow_lab_v2.py": v1.sha256_file(HERE / "run_symbolic_flow_lab_v2.py"),
        },
    }
    payload_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["freeze_payload_sha256"] = hashlib.sha256(payload_bytes).hexdigest()
    return payload


def cmd_freeze() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE2.json"
    payload = build_freeze_payload_v2()
    freeze_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "action": "freeze",
        "path": str(freeze_path),
        "freeze_payload_sha256": payload["freeze_payload_sha256"],
        "source_sha256": payload["source_sha256"],
    }))


def cmd_run() -> None:
    freeze_path = HERE / "FREEZE-SPEC-PHASE2.json"
    v1.require(freeze_path.is_file(), "FREEZE-SPEC-PHASE2.json missing; run --freeze first")
    frozen = json.loads(freeze_path.read_text(encoding="utf-8"))
    current = build_freeze_payload_v2()
    v1.require(
        frozen["freeze_payload_sha256"] == current["freeze_payload_sha256"],
        ("FREEZE-SPEC-PHASE2 mismatch", frozen["freeze_payload_sha256"], current["freeze_payload_sha256"]),
    )

    regimes, clean_cfs = build_regimes_v2()
    all_episodes: dict[str, dict[str, list[dict[str, Any]]]] = {}
    aggregates: dict[str, dict[str, dict[str, Any]]] = {}

    for spec in regimes:
        all_episodes[spec.regime_id] = {}
        aggregates[spec.regime_id] = {}
        for arch in v1.ARCHITECTURES:
            eps = [sim_core_v2.run_episode_v2(spec, arch, seed) for seed in v1.SEEDS]
            all_episodes[spec.regime_id][arch] = eps
            aggregates[spec.regime_id][arch] = v1.summarize_cell(eps)

    cf_aggregates: dict[str, dict[str, Any]] = {}
    for wall_id, cf_spec in clean_cfs.items():
        cf_eps = [sim_core_v2.run_episode_v2(cf_spec, "DualPath-LiveDuality", seed) for seed in v1.SEEDS]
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
        "total_episodes": len(regimes) * len(v1.ARCHITECTURES) * len(v1.SEEDS) + len(clean_cfs) * len(v1.SEEDS),
        "aggregates": aggregates,
        "clean_cf_aggregates": cf_aggregates,
        "verdicts": verdicts,
    }
    (HERE / "results_phase2.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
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
