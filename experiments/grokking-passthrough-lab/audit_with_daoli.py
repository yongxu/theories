#!/usr/bin/env python3
"""Pure-stdlib `-B -O` auditor invoking `tools/daoli.py` for Stage 1 Grokking lab.

Verifies frozen held-out verdict parity via `score_and_audit.summarize_results` and checks
`tools/daoli.py audit-trajectory` against `exact_ville_check` without modifying any SHA-256
frozen file in `FREEZE-SPEC.json`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import score_and_audit as sa  # noqa: E402


def audit_heldout(results_path: Path) -> Dict[str, Any]:
    sa.require(results_path.is_file(), f"Missing heldout results: {results_path}")
    data = json.loads(results_path.read_text(encoding="utf-8"))
    summary = sa.summarize_results(data["episodes"], data["freeze_spec"]["heldout_seeds"])
    sa.require(
        summary["verdicts"] == data["heldout_summary"]["verdicts"],
        "Re-derived Stage 1 verdicts mismatch heldout_results.json",
    )

    audit_path = sa.RESULTS_DIR / "trace_ville_audit.json"
    sa.require(audit_path.is_file(), f"Missing trace audit json: {audit_path}")
    daoli_cli = REPO_ROOT / "tools" / "daoli.py"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(daoli_cli), "audit-trajectory", str(audit_path), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    audit_out = json.loads(proc.stdout)
    sa.require(
        audit_out.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        f"Unexpected certification: {audit_out.get('overall_certification')}",
    )
    exact_ville = audit_out.get("exact_ville_check", {})
    sa.require(
        exact_ville.get("supermartingale_holds") is True and exact_ville.get("ville_bound_holds") is True,
        f"Exact Ville check failed: {exact_ville}",
    )
    return {
        "status": "PASS",
        "protocol_version": data["protocol_version"],
        "verdicts": {k: v["verdict"] for k, v in summary["verdicts"].items()},
        "daoli_overall_certification": audit_out.get("overall_certification"),
        "supermartingale_holds": exact_ville.get("supermartingale_holds"),
        "ville_bound_holds": exact_ville.get("ville_bound_holds"),
        "bucket_counts": audit_out.get("bucket_counts"),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Post-freeze tools/daoli.py audit for grokking-passthrough-lab")
    parser.add_argument("--results", type=Path, default=sa.RESULTS_DIR / "heldout_results.json")
    args = parser.parse_args(argv)
    out = audit_heldout(args.results)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
