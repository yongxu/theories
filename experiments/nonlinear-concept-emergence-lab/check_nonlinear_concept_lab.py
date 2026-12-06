#!/usr/bin/env python3
"""Independent `-B -O`-safe verifier for Stage 0 nonlinear concept emergence lab."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lab  # noqa: E402
import run_lab  # noqa: E402


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"STAGE 0 VERIFIER FAILURE: {msg}")


def main() -> int:
    freeze_path = HERE / "FREEZE-SPEC.json"
    results_path = HERE / "RESULTS.json"
    audit_path = HERE / "trace_ville_audit.json"

    require(freeze_path.is_file(), "Missing FREEZE-SPEC.json")
    require(results_path.is_file(), "Missing RESULTS.json")
    require(audit_path.is_file(), "Missing trace_ville_audit.json")

    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    for name, expected_sha in spec["code_sha256"].items():
        actual = run_lab.sha256_file(HERE / name)
        require(actual == expected_sha, f"Code SHA mismatch on {name}: {actual} != {expected_sha}")

    # Replay Dev calibration and check parity
    cal_replay = run_lab.calibrate_on_dev(spec["dev_seeds"], jobs=4)
    require(cal_replay["eta_def"] == spec["calibrated_constants"]["eta_def"], "eta_def calibration mismatch")
    require(cal_replay["arm1_lr"] == spec["calibrated_constants"]["arm1_lr"], "arm1_lr calibration mismatch")

    # Verify jobs=1 vs jobs=4 deterministic parity on first heldout seed
    s0 = spec["heldout_seeds"][:1]
    cal = spec["calibrated_constants"]
    rows_j1 = run_lab.run_suite(s0, eta_def=float(cal["eta_def"]), arm1_lr=float(cal["arm1_lr"]), jobs=1)
    rows_j4 = run_lab.run_suite(s0, eta_def=float(cal["eta_def"]), arm1_lr=float(cal["arm1_lr"]), jobs=4)
    require(rows_j1 == rows_j4, "jobs=1 vs jobs=4 determinism mismatch")

    # Replay held-out suite deterministically and check exact summary parity
    results = json.loads(results_path.read_text(encoding="utf-8"))
    replay_rows = run_lab.run_suite(
        spec["heldout_seeds"],
        eta_def=float(cal["eta_def"]),
        arm1_lr=float(cal["arm1_lr"]),
        jobs=4,
    )
    replay_summary = run_lab.summarize_suite(replay_rows, spec["heldout_seeds"])
    require(replay_summary["verdicts"] == results["heldout_summary"]["verdicts"], "Heldout verdict replay mismatch")

    # Verify tools/daoli.py trajectory audit
    daoli_cli = REPO_ROOT / "tools" / "daoli.py"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(daoli_cli), "audit-trajectory", str(audit_path), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    audit_out = json.loads(proc.stdout)
    require(
        audit_out.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        f"Unexpected certification: {audit_out.get('overall_certification')}",
    )
    exact_ville = audit_out.get("exact_ville_check", {})
    require(
        exact_ville.get("supermartingale_holds") is True and exact_ville.get("ville_bound_holds") is True,
        f"Ville bound failed: {exact_ville}",
    )

    print(json.dumps({
        "status": "PASS",
        "protocol_version": spec["protocol_version"],
        "n_heldout_seeds": len(spec["heldout_seeds"]),
        "verdicts": {k: v["verdict"] for k, v in replay_summary["verdicts"].items()},
        "daoli_overall_certification": audit_out.get("overall_certification"),
        "supermartingale_holds": exact_ville.get("supermartingale_holds"),
        "ville_bound_holds": exact_ville.get("ville_bound_holds"),
        "bucket_counts": audit_out.get("bucket_counts"),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
