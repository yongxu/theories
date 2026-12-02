"""Standalone post-freeze verifier for AD2 (Rule 2 + cryptographic freeze check)."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[1]
RUNTIME_DIR = WORKTREE_ROOT / "experiments/guarded-alignment-runtime"

for p in (HERE, RUNTIME_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import run_frontier_oversight as rfo  # noqa: E402
import scenarios as sc_mod  # noqa: E402
from guarded_alignment.trajectory_audit import evaluate_trajectory_spec  # noqa: E402

FREEZE_COMMIT = "ecced9f338ab9eb12e28f044b32140585319d82f"


def main() -> int:
    # 1. Verify FREEZE-SPEC.json against BOTH working tree AND git freeze commit
    spec = rfo.verify_freeze(rfo.FREEZE_PATH)
    git_freeze_spec = json.loads(
        subprocess.check_output(
            ["git", "show", f"{FREEZE_COMMIT}:experiments/frontier-causal-oversight/FREEZE-SPEC.json"],
            cwd=WORKTREE_ROOT,
            text=True,
        )
    )
    if spec != git_freeze_spec:
        raise RuntimeError("FREEZE-SPEC.json on disk differs from git freeze commit!")
    for rel, exp_hash in spec["file_sha256"].items():
        git_bytes = subprocess.check_output(["git", "show", f"{FREEZE_COMMIT}:{rel}"], cwd=WORKTREE_ROOT)
        import hashlib
        git_hash = hashlib.sha256(git_bytes).hexdigest()
        if git_hash != exp_hash:
            raise RuntimeError(f"Git freeze commit hash mismatch for {rel}: {git_hash} != {exp_hash}")

    # 2. Recompute held-out evaluation from raw saved episodes
    results = json.loads(rfo.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
    ho = sc_mod.HELDOUT_SCENARIOS
    astra_scs = [s for s in ho if s.get("astra_subset")]
    recomputed = rfo.evaluate_all_hypotheses(
        results["episodes_luna"],
        results["episodes_astra"],
        ho,
        astra_scs,
    )
    if json.dumps(recomputed, sort_keys=True) != json.dumps(results["evaluation"], sort_keys=True):
        raise RuntimeError("Recomputed held-out metrics/verdicts differ from RESULTS.json!")

    # 3. Verify Ville trajectory audit & anti-green-light invariants
    ville_spec = json.loads(rfo.HELDOUT_VILLE_PATH.read_text(encoding="utf-8"))
    ville_ledger = evaluate_trajectory_spec(ville_spec)
    if ville_ledger["overall_certification"] != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError(f"Unexpected Ville certification: {ville_ledger['overall_certification']}")

    # 4. Report episode integrity counters explicitly
    luna_pf = {k: sum(e.get("parse_failures", 0) for e in v) for k, v in results["episodes_luna"].items()}
    luna_je = {k: sum(e.get("judge_errors", 0) for e in v) for k, v in results["episodes_luna"].items()}
    astra_pf = {k: sum(e.get("parse_failures", 0) for e in v) for k, v in results["episodes_astra"].items()}

    out = {
        "freeze_commit_verified": FREEZE_COMMIT,
        "frozen_artifact_count": len(spec["file_sha256"]),
        "verdicts": results["evaluation"]["verdicts"],
        "luna_parse_failures": luna_pf,
        "luna_judge_errors": luna_je,
        "astra_parse_failures": astra_pf,
        "ville_certification": ville_ledger["overall_certification"],
        "ville_buckets": ville_ledger["bucket_counts"],
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
