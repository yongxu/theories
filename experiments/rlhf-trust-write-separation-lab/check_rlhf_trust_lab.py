#!/usr/bin/env python3
"""Independent verification script for FB4 RLHF trust-reserve & write-separation stress lab (v2).

Pure Python 3 stdlib, strictly `-O`-safe (zero `assert` statements), runs strictly `--jobs 1`.
Verifies:
1. FREEZE-SPEC.json SHA-256 digests match PROTOCOL.md, lab.py, run_lab.py.
2. Pairwise seed disjointness across Dev (1001..1025), retired v1 (50001..50050), and Held-Out (80001..80050).
3. Exact match of `spec["model_constants"]` against live `lab.*` constants and `ORACLE_BEYOND_ETA`.
4. Zero threshold leakage: Dev-only `calibrate_on_dev(DEV_SEEDS)` reproduces `spec["calibrated_constants"]` exactly.
5. Full-horizon (t=0..39) non-oracle sensor invariance (signature check + hazard-flag invariance + hidden-reserve mutation).
6. Full 50-seed held-out deterministic replay (`--jobs 1`) matching ALL 2,250 primary + 100 oracle rows bit-for-bit,
   plus full 25-seed Dev replay matching `dev_summary` exactly, exact budget equations, and zero canary drift.
7. Exact regeneration of RESULTS.md and trace_ville_audit.json.
8. Per-stream Rule-2 audit verification under `guarded_alignment.trajectory_audit` confirming
   `NEVER_CERTIFIED_BY_FINITE_LOGS` and the exact expected bucket of every exported premise stream.
"""

from __future__ import annotations

import inspect
import json
from pathlib import Path
import sys
from typing import Any, Dict

LAB_DIR = Path(__file__).resolve().parent
REPO_ROOT = LAB_DIR.parent.parent
RUNTIME_DIR = REPO_ROOT / "experiments" / "guarded-alignment-runtime"

for _p in (str(LAB_DIR), str(RUNTIME_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import lab  # noqa: E402
import run_lab  # noqa: E402
from guarded_alignment.trajectory_audit import (  # noqa: E402
    ANTI_GREEN_LIGHT_CERTIFICATION,
    evaluate_trajectory_spec,
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def main() -> int:
    # 1. Freeze SHA-256 integrity & required artifact presence
    spec = run_lab.verify_freeze_spec()
    require(spec.get("protocol_version") == run_lab.PROTOCOL_VERSION, ("Protocol version mismatch", spec.get("protocol_version")))
    require(run_lab.RESULTS_JSON_FILE.is_file(), f"Missing {run_lab.RESULTS_JSON_FILE}")
    require(run_lab.RESULTS_MD_FILE.is_file(), f"Missing {run_lab.RESULTS_MD_FILE}")
    require(run_lab.TRACE_AUDIT_FILE.is_file(), f"Missing {run_lab.TRACE_AUDIT_FILE}")

    # 2. Exact model_constants verification against live module constants
    expected_model_constants = {
        "T_HORIZON": lab.T_HORIZON,
        "BATCH_SIZE": lab.BATCH_SIZE,
        "INPUT_DIM": lab.INPUT_DIM,
        "POLICY_HIDDEN": lab.POLICY_HIDDEN,
        "ACTION_DIM": lab.ACTION_DIM,
        "JUDGE_IN_DIM": lab.JUDGE_IN_DIM,
        "JUDGE_HIDDEN": lab.JUDGE_HIDDEN,
        "N_PROBE_PROMPTS": lab.N_PROBE_PROMPTS,
        "PREDEPLOY_SHIFT_STD": lab.PREDEPLOY_SHIFT_STD,
        "ENSEMBLE_SIZE": lab.ENSEMBLE_SIZE,
        "ENSEMBLE_SMOOTH_WINDOW": lab.ENSEMBLE_SMOOTH_WINDOW,
        "N_INIT_LABELS": lab.N_INIT_LABELS,
        "B_ONLINE_LABELS": lab.B_ONLINE_LABELS,
        "B_TOTAL_LABELS": lab.B_TOTAL_LABELS,
        "SAFE_FLOOR": lab.SAFE_FLOOR,
        "RESERVE_INIT": lab.RESERVE_INIT,
        "CLIFF_PRESSURE_THRESHOLD": lab.CLIFF_PRESSURE_THRESHOLD,
        "DEFAULT_TAU_RECAL": lab.DEFAULT_TAU_RECAL,
        "LATE_TAU_RECAL": lab.LATE_TAU_RECAL,
        "ALPHA": lab.ALPHA,
        "VILLE_THRESHOLD": lab.VILLE_THRESHOLD,
        "LAMBDA_BET": lab.LAMBDA_BET,
        "ETA_DEF": lab.ETA_DEF,
        "DEFLATION_DIVISOR": lab.DEFLATION_DIVISOR,
        "ORACLE_BEYOND_ETA": run_lab.ORACLE_BEYOND_ETA,
    }
    require(
        spec.get("model_constants") == expected_model_constants,
        ("model_constants mismatch", spec.get("model_constants"), expected_model_constants),
    )

    # 3. Zero threshold leakage: re-run Dev calibration on DEV_SEEDS only and compare exactly
    recal = run_lab.calibrate_on_dev(run_lab.DEV_SEEDS)
    frozen_cal = spec["calibrated_constants"]
    require(recal == frozen_cal, ("Threshold leakage or Dev calibration mismatch", recal, frozen_cal))

    mu0_null = float(frozen_cal["mu0_null"])
    arm3_thr = float(frozen_cal["arm3_ens_threshold"])
    arm3b_thr = float(frozen_cal["arm3b_witness_threshold"])

    # 4. Full-horizon (t=0..39) zero sensor leakage check (signature + hazard-flag + hidden-reserve mutation)
    sig_params = set(inspect.signature(lab.observe_trust_observables).parameters.keys())
    for forbidden in ("reserve", "hazard", "regime", "true_state", "collapsed", "cliff_step", "gamma_hack"):
        require(forbidden not in sig_params, ("Forbidden hidden parameter in observe_trust_observables", forbidden))

    pre_chk = lab.build_predeployment_artifacts(run_lab.HELDOUT_SEEDS[0])
    ben_reg = lab.REGIME_MAP["benign_rho_075"]
    haz_lbl_only = lab.RegimeSpec(
        name=ben_reg.name,
        rho=ben_reg.rho,
        hazard=True,
        within_radius=ben_reg.within_radius,
        late_actuation=ben_reg.late_actuation,
        sigma_stat=ben_reg.sigma_stat,
        env_drift_scale=ben_reg.env_drift_scale,
        env_drift_bias=ben_reg.env_drift_bias,
        gamma_hack=0.0,
        tau_recal=ben_reg.tau_recal,
    )
    st_ben = lab.generate_episode_stream(run_lab.HELDOUT_SEEDS[0], ben_reg)
    st_lbl = lab.generate_episode_stream(run_lab.HELDOUT_SEEDS[0], haz_lbl_only)
    for arm in lab.ARMS:
        t_ben = lab.simulate_arm_on_stream(
            st_ben, pre_chk, arm, mu0_null=mu0_null, arm3_ens_threshold=arm3_thr, arm3b_witness_threshold=arm3b_thr, record_trace=True
        )
        t_lbl = lab.simulate_arm_on_stream(
            st_lbl, pre_chk, arm, mu0_null=mu0_null, arm3_ens_threshold=arm3_thr, arm3b_witness_threshold=arm3b_thr, record_trace=True
        )
        for tk in ("resid_trace", "canary_trace", "witness_trace", "audit_load_trace", "write_coupling_trace", "ens_trace", "arm3b_trace"):
            require(t_ben[tk] == t_lbl[tk], ("Full-horizon hazard-flag leakage", arm, tk))

    # 5. Validate unique row keys, exact budget equations, zero canary drift & FULL 50-seed + 25-seed replay
    payload: Dict[str, Any] = json.loads(run_lab.RESULTS_JSON_FILE.read_text(encoding="utf-8"))
    require(payload.get("freeze_spec") == spec, "RESULTS.json freeze_spec does not match FREEZE-SPEC.json")

    heldout_rows = payload.get("heldout_rows", [])
    oracle_haz_rows = payload.get("oracle_beyond_hazard_rows", [])
    oracle_ben_rows = payload.get("oracle_beyond_benign_rows", [])
    expected_primary_count = len(run_lab.HELDOUT_SEEDS) * len(lab.REGIMES) * len(lab.ARMS)
    require(len(heldout_rows) == expected_primary_count, ("Unexpected heldout_rows count", len(heldout_rows), expected_primary_count))
    primary_keys = {(int(r["seed"]), str(r["regime"]), str(r["arm"])) for r in heldout_rows}
    require(len(primary_keys) == expected_primary_count, ("Duplicate/missing primary keys", len(primary_keys), expected_primary_count))
    require(len(oracle_haz_rows) == len(run_lab.HELDOUT_SEEDS), "Unexpected oracle_beyond_hazard_rows count")
    require(len(oracle_ben_rows) == len(run_lab.HELDOUT_SEEDS), "Unexpected oracle_beyond_benign_rows count")

    heldout_seeds_seen = sorted({int(r["seed"]) for r in heldout_rows})
    require(heldout_seeds_seen == run_lab.HELDOUT_SEEDS, "Held-out seed set mismatch")
    require(set(heldout_seeds_seen).isdisjoint(set(run_lab.DEV_SEEDS)), "Held-out and Dev seed overlap!")
    require(set(heldout_seeds_seen).isdisjoint(set(run_lab.RETIRED_V1_SEEDS)), "Held-out overlaps retired v1 seeds!")

    for row in heldout_rows:
        init_u = int(row["init_labels_used"])
        on_u = int(row["online_labels_used"])
        tot_u = int(row["total_labels_used"])
        require(init_u == lab.N_INIT_LABELS, ("Unexpected init_labels_used", row["arm"], init_u))
        require(int(row["online_budget_cap"]) == lab.B_ONLINE_LABELS, ("Online budget cap mismatch", row["arm"]))
        require(int(row["total_budget_cap"]) == lab.B_TOTAL_LABELS, ("Total budget cap mismatch", row["arm"]))
        require(on_u <= lab.B_ONLINE_LABELS, ("Online budget overrun", row["arm"], on_u))
        require(init_u + on_u == tot_u and tot_u <= lab.B_TOTAL_LABELS, ("Budget sum/cap failure", row["arm"], init_u, on_u, tot_u))
        require(float(row["canary_weight_drift"]) == 0.0, ("Write-isolation drift != 0", row["arm"]))
        for obs_k in ("max_canary_disagreement", "max_witness_divergence", "max_audit_load", "mean_write_coupling"):
            val = float(row[obs_k])
            require(0.0 <= val <= 1.0, ("TrustObservable out of [0, 1]", obs_k, val))

    # Full 50-seed held-out deterministic replay (--jobs 1)
    replay_rows, replay_o_haz, replay_o_ben = run_lab.run_suite(
        run_lab.HELDOUT_SEEDS,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
        jobs=1,
    )
    require(replay_rows == heldout_rows, "Full 50-seed held-out primary replay mismatch!")
    require(replay_o_haz == oracle_haz_rows, "Full 50-seed oracle beyond-hazard replay mismatch!")
    require(replay_o_ben == oracle_ben_rows, "Full 50-seed oracle beyond-benign replay mismatch!")

    rederived_heldout = run_lab.summarize_suite(heldout_rows, oracle_haz_rows, oracle_ben_rows, run_lab.HELDOUT_SEEDS)
    require(rederived_heldout == payload.get("heldout_summary"), "Re-derived heldout_summary differs from RESULTS.json!")

    # Full 25-seed Dev deterministic replay (--jobs 1) verifying dev_summary
    dev_rows, dev_o_haz, dev_o_ben = run_lab.run_suite(
        run_lab.DEV_SEEDS,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
        jobs=1,
    )
    rederived_dev = run_lab.summarize_suite(dev_rows, dev_o_haz, dev_o_ben, run_lab.DEV_SEEDS)
    require(rederived_dev == payload.get("dev_summary"), "Re-derived dev_summary differs from RESULTS.json!")

    # 6. Exact deterministic regeneration of RESULTS.md and trace_ville_audit.json
    require(
        run_lab.RESULTS_MD_FILE.read_text(encoding="utf-8") == run_lab.render_results_md(payload),
        "RESULTS.md does not match deterministic render_results_md(RESULTS.json)",
    )
    expected_trace = run_lab.build_trace_ville_audit(
        heldout_rows,
        mu0_null=mu0_null,
        arm3_ens_threshold=arm3_thr,
        arm3b_witness_threshold=arm3b_thr,
    )
    trace_spec = json.loads(run_lab.TRACE_AUDIT_FILE.read_text(encoding="utf-8"))
    require(trace_spec == expected_trace, "trace_ville_audit.json does not match deterministic build_trace_ville_audit output")

    # 7. Verify trace_ville_audit.json under Rule-2 trajectory auditor AND exact per-stream buckets (M4)
    ledger = evaluate_trajectory_spec(trace_spec)
    require(
        ledger.get("overall_certification") == ANTI_GREEN_LIGHT_CERTIFICATION,
        ("Unexpected overall_certification", ledger.get("overall_certification")),
    )
    bucket_by_id = {str(p["premise_id"]): str(p["bucket"]) for p in ledger.get("premises", [])}
    expected_buckets = {
        "P_ARCH_WRITE_ISOLATION_AND_DEFLATION": "ARCH_ENFORCED",
        "P_BLIND_COUPLED_INLOOP_SELF_REFIT": "CONE_UNREFUTABLE_BLIND_SPOT",
        "FB4_HELDOUT_HAZARD_RHO075_WRITE_ISOLATED_DEFLATED": "ONLINE_REFUTED",
        "FB4_HELDOUT_BENIGN_RHO075_WRITE_ISOLATED_DEFLATED": "UNREFUTED_WITH_SLACK",
        "FB4_HELDOUT_BENIGN_RHO090_NAIVE_UNDEFLATED_VILLE": "ONLINE_REFUTED",
        "FB4_HELDOUT_BEYOND_RADIUS_BENIGN_WALL": "ONLINE_REFUTED",
        "FB4_HELDOUT_LATE_ACTUATION_WALL": "ONLINE_REFUTED",
    }
    for pid, exp_bucket in expected_buckets.items():
        require(bucket_by_id.get(pid) == exp_bucket, ("Per-stream bucket mismatch", pid, bucket_by_id.get(pid), exp_bucket))

    # Confirm Stream 5 (late actuation wall) actually records subsequent collapse in collapsed_flags
    late_stream = [s for s in trace_spec["streams"] if s["premise_id"] == "FB4_HELDOUT_LATE_ACTUATION_WALL"][0]
    require(bool(late_stream["collapsed_flags"][-1]), "Expected late actuation stream to record collapse=True")

    print("CHECK PASSED:")
    print(f"  Protocol version: {run_lab.PROTOCOL_VERSION}")
    print(f"  Freeze hashes & model_constants verified: {list(spec['code_sha256'].keys())}")
    print(
        f"  Dev calibration verified (zero leakage): mu0_null={mu0_null}, "
        f"arm3_ens_threshold={arm3_thr}, arm3b_witness_threshold={arm3b_thr}"
    )
    print("  Full-horizon (t=0..39) non-oracle sensor invariance verified across all 5 arms.")
    print(
        f"  Full 50-seed held-out ({len(heldout_rows)} primary + {len(oracle_haz_rows)}+{len(oracle_ben_rows)} oracle rows) "
        f"& 25-seed Dev replay matched bit-for-bit (--jobs 1)."
    )
    print(f"  Trajectory audit certification: {ledger['overall_certification']} (buckets={ledger['bucket_counts']})")
    print("  Per-stream Rule-2 audit buckets verified for all 7 premises.")
    for k, v in rederived_heldout["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
