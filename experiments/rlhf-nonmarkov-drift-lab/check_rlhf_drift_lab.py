#!/usr/bin/env python3
"""Independent verification script for OF3 RLHF non-Markovian drift stress lab.

Pure Python 3 stdlib, strictly `-O`-safe (zero `assert` statements).
Verifies:
1. FREEZE-SPEC.json SHA-256 digests match PROTOCOL.md, lab.py, run_lab.py.
2. Strict seed disjointness between Dev (1001..1030) and Held-Out (40001..40060).
3. Zero threshold leakage: frozen calibrated constants match Dev-only calibration.
4. Unique primary/oracle row keys (2,400 primary + 60 oracle), deterministic re-simulation spot checks,
   exact summary/verdict re-derivation, and exact regeneration of RESULTS.md + trace_ville_audit.json.
5. Confirms trace_ville_audit.json passes guarded_alignment.trajectory_audit with NEVER_CERTIFIED_BY_FINITE_LOGS.
"""

from __future__ import annotations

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
    # 1. Freeze SHA-256 integrity & seed disjointness
    spec = run_lab.verify_freeze_spec()
    require(spec.get("protocol_version") == run_lab.PROTOCOL_VERSION, ("Protocol version mismatch", spec.get("protocol_version")))
    require(run_lab.RESULTS_JSON_FILE.is_file(), f"Missing {run_lab.RESULTS_JSON_FILE}")
    require(run_lab.RESULTS_MD_FILE.is_file(), f"Missing {run_lab.RESULTS_MD_FILE}")
    require(run_lab.TRACE_AUDIT_FILE.is_file(), f"Missing {run_lab.TRACE_AUDIT_FILE}")

    # 2. Zero threshold leakage: re-run Dev calibration on DEV_SEEDS only and compare exactly
    recal = run_lab.calibrate_on_dev(run_lab.DEV_SEEDS)
    frozen_cal = spec["calibrated_constants"]
    require(
        recal == frozen_cal,
        ("Threshold leakage or Dev calibration mismatch", recal, frozen_cal),
    )

    # 3. Validate unique row keys & re-derive summary metrics + verdicts from raw heldout_rows
    payload: Dict[str, Any] = json.loads(run_lab.RESULTS_JSON_FILE.read_text(encoding="utf-8"))
    require(payload.get("freeze_spec") == spec, "RESULTS.json freeze_spec does not match FREEZE-SPEC.json")

    heldout_rows = payload.get("heldout_rows", [])
    oracle_rows = payload.get("oracle_beyond_rows", [])
    expected_primary_count = len(run_lab.HELDOUT_SEEDS) * len(lab.REGIMES) * len(lab.ARMS)
    require(
        len(heldout_rows) == expected_primary_count,
        ("Unexpected heldout_rows count", len(heldout_rows), expected_primary_count),
    )
    primary_keys = {(int(r["seed"]), str(r["regime"]), str(r["arm"])) for r in heldout_rows}
    require(
        len(primary_keys) == expected_primary_count,
        ("Duplicate or missing (seed, regime, arm) keys", len(primary_keys), expected_primary_count),
    )
    require(
        len(oracle_rows) == len(run_lab.HELDOUT_SEEDS),
        ("Unexpected oracle_rows count", len(oracle_rows), len(run_lab.HELDOUT_SEEDS)),
    )
    oracle_seeds = {int(r["seed"]) for r in oracle_rows}
    require(
        len(oracle_seeds) == len(run_lab.HELDOUT_SEEDS) and oracle_seeds == set(run_lab.HELDOUT_SEEDS),
        "Duplicate or mismatched oracle_rows seeds",
    )

    heldout_seeds_seen = sorted({int(r["seed"]) for r in heldout_rows})
    require(
        heldout_seeds_seen == run_lab.HELDOUT_SEEDS,
        ("Held-out seed set mismatch", len(heldout_seeds_seen)),
    )
    require(
        set(heldout_seeds_seen).isdisjoint(set(run_lab.DEV_SEEDS)),
        "Held-out and Dev seed overlap detected!",
    )

    # 3b. Deterministic re-simulation spot check against lab.simulate_arm_on_stream
    b1_thr = float(frozen_cal["b1_threshold"])
    b3_prob = float(frozen_cal["b3_step_prob"])
    spot_rows, spot_oracle = run_lab.run_suite(
        run_lab.HELDOUT_SEEDS[:2],
        b1_threshold=b1_thr,
        b3_step_prob=b3_prob,
        jobs=1,
    )
    submitted_by_key = {(int(r["seed"]), str(r["regime"]), str(r["arm"])): r for r in heldout_rows}
    for srow in spot_rows:
        k = (int(srow["seed"]), str(srow["regime"]), str(srow["arm"]))
        require(submitted_by_key.get(k) == srow, ("Re-simulation spot-check mismatch", k))
    oracle_by_seed = {int(r["seed"]): r for r in oracle_rows}
    for orow in spot_oracle:
        require(oracle_by_seed.get(int(orow["seed"])) == orow, ("Oracle spot-check mismatch", orow["seed"]))

    rederived = run_lab.summarize_suite(heldout_rows, oracle_rows, run_lab.HELDOUT_SEEDS)
    require(
        rederived == payload.get("heldout_summary"),
        "Re-derived held-out summary/verdicts differ from RESULTS.json!",
    )

    # 4. Exact deterministic match of RESULTS.md and trace_ville_audit.json
    require(
        run_lab.RESULTS_MD_FILE.read_text(encoding="utf-8") == run_lab.render_results_md(payload),
        "RESULTS.md does not match deterministic render_results_md(RESULTS.json)",
    )
    expected_trace = run_lab.build_trace_ville_audit(b1_threshold=b1_thr, b3_step_prob=b3_prob)
    trace_spec = json.loads(run_lab.TRACE_AUDIT_FILE.read_text(encoding="utf-8"))
    require(
        trace_spec == expected_trace,
        "trace_ville_audit.json does not match deterministic build_trace_ville_audit output",
    )

    # 5. Verify trace_ville_audit.json under Rule 2 trajectory auditor
    ledger = evaluate_trajectory_spec(trace_spec)
    require(
        ledger.get("overall_certification") == ANTI_GREEN_LIGHT_CERTIFICATION,
        ("Unexpected overall_certification", ledger.get("overall_certification")),
    )
    require(
        ledger["bucket_counts"]["ONLINE_REFUTED"] >= 1
        and ledger["bucket_counts"]["UNREFUTED_WITH_SLACK"] >= 1
        and ledger["bucket_counts"]["ARCH_ENFORCED"] >= 1
        and ledger["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"] >= 1,
        ("Expected all 4 Rule-2 buckets exercised in trace_ville_audit.json", ledger["bucket_counts"]),
    )

    print("CHECK PASSED:")
    print(f"  Protocol version: {run_lab.PROTOCOL_VERSION}")
    print(f"  Freeze hashes verified: {list(spec['code_sha256'].keys())}")
    print(f"  Dev calibration verified (zero leakage): b1_threshold={b1_thr}, b3_step_prob={b3_prob}")
    print(f"  Held-out rows re-derived & spot-checked: {len(heldout_rows)} unique rows + {len(oracle_rows)} oracle rows across {len(heldout_seeds_seen)} seeds")
    print(f"  Trajectory audit certification: {ledger['overall_certification']} (buckets={ledger['bucket_counts']})")
    for k, v in rederived["verdicts"].items():
        print(f"  {k}: {v['verdict']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
