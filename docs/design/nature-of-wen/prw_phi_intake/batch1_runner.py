#!/usr/bin/env python3
"""Batch-1 5-case PRW-Phi intake runner and determinism verifier.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
exact `Fraction` / strict int arithmetic, max line length <= 100 chars.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Sequence

KIT_DIR = Path(__file__).resolve().parent
CASES_DIR = Path(KIT_DIR, "cases")
OUT_DIR = Path(KIT_DIR, "out")
REPO_ROOT = KIT_DIR.parents[3]

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.prw_phi import (  # noqa: E402
    DEFAULT_PRW_PHI_LEDGER,
    PRW_PHI_INTAKE_SCHEMA,
    PRWPhiEntry,
    loads_strict_no_float,
    run_prw_phi_intake,
)
from mirror.second_checker import (  # noqa: E402
    extract_lean_declaration_statement_sha256,
    sha256_file,
)

# The live review targets are separate from the historical inputs to the scorer.
# In PRW-05 the reviewer must inspect the cited def, even though the manifest
# describes a theorem. Use full Lean names and distinctive text for the other files.
REVIEW_TARGETS = {
    "PRW-01": (
        "formal/Dao/Alignment/Evidence/TR2SplitBridge.lean",
        "Dao.Alignment.Evidence.TR2SplitBridge.qwenTunedF2VerdictSplit",
    ),
    "PRW-02": (
        "empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md",
        "No, for real downstream harm.",
    ),
    "PRW-03": (
        "empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py",
        "closed_bay_rejected = observed_drop > cumulative_harvest",
    ),
    "PRW-04": (
        "formal/Dao/Core/Communication/CrossModelTransfer.lean",
        "Dao.Core.Communication.CrossModelTransfer.groundingIffUniversalTransfer",
    ),
    "PRW-05": (
        "formal/Dao/Alignment/Governance/GovState.lean",
        "Dao.Alignment.Governance.GovState.v5FenceEnabled",
    ),
}
BATCH1_UNIT_IDS = tuple(REVIEW_TARGETS)
BATCH1_RUNNER_SCHEMA = "prw-phi-batch1-summary/v1"


def check_empty_ledger(ledger_path: Path = DEFAULT_PRW_PHI_LEDGER) -> None:
    """Fail closed if `prw_phi_ledger.jsonl` is missing or non-empty."""
    if not ledger_path.is_file():
        raise FileNotFoundError(f"PRW-Phi ledger missing: {ledger_path}")
    raw_bytes = ledger_path.read_bytes()
    if raw_bytes != b"":
        raise ValueError(
            f"PRW-Phi ledger must remain 0 bytes / 0 lines, got {len(raw_bytes)} bytes"
        )


def check_honesty_invariants(payload: dict[str, Any], unit_id: str) -> None:
    """Enforce zero fabricated human timings on every emitted intake payload."""
    if payload.get("schema") != PRW_PHI_INTAKE_SCHEMA:
        raise ValueError(f"{unit_id}: unexpected schema {payload.get('schema')!r}")
    if payload.get("human_timing_status") != "PENDING_REAL_HUMAN_TIMING":
        raise ValueError(
            f"{unit_id}: human_timing_status must be PENDING_REAL_HUMAN_TIMING"
        )
    skel = payload.get("intake_entry_skeleton")
    if not isinstance(skel, dict):
        raise ValueError(f"{unit_id}: missing intake_entry_skeleton")
    if skel.get("timing_verified_human") is not False:
        raise ValueError(f"{unit_id}: timing_verified_human must be False")
    for field_name in ("t_setup_min", "t_triage_base_min", "t_triage_phi_min"):
        val = skel.get(field_name)
        if not (isinstance(val, int) and not isinstance(val, bool) and val == 0):
            raise ValueError(f"{unit_id}: {field_name} must be strict int 0, got {val!r}")
    PRWPhiEntry.from_dict(skel)


def check_review_anchor(skel: dict[str, Any], unit_id: str) -> None:
    """Check what the reviewer will open, even if spec and saved result agree."""
    if skel["unit_id"] != unit_id:
        raise ValueError(f"{unit_id}: wrong unit in intake skeleton")
    rel, number = skel["verdict_anchor"].rsplit(":", 1)
    expected, target = REVIEW_TARGETS[unit_id]
    if rel != expected:
        raise ValueError(f"{unit_id}: expected review file {expected}, got {rel}")
    path = Path(REPO_ROOT, rel)
    if sha256_file(path) != skel["artifact_sha256"]:
        raise ValueError(f"{unit_id}: stale artifact_sha256 for {rel}")
    line = int(number)
    if path.suffix == ".lean":
        header = extract_lean_declaration_statement_sha256(path, target)
        if header["start_line"] != line:
            raise ValueError(f"{unit_id}: {target} starts at {rel}:{header['start_line']}")
    else:
        lines = path.read_text(encoding="utf-8").splitlines()
        if not 1 <= line <= len(lines) or target not in lines[line - 1]:
            raise ValueError(f"{unit_id}: missing {target!r} at {rel}:{line}")


def run_batch1(
    *,
    cases_dir: Path = CASES_DIR,
    out_dir: Path = OUT_DIR,
    ledger_path: Path = DEFAULT_PRW_PHI_LEDGER,
    verify: bool = False,
) -> dict[str, Any]:
    """Run all 5 Batch-1 specs via `run_prw_phi_intake` and write or verify outputs."""
    check_empty_ledger(ledger_path)
    if not verify:
        out_dir.mkdir(parents=True, exist_ok=True)

    rows: list[dict[str, Any]] = []
    pending: list[tuple[Path, bytes]] = []
    for unit_id in BATCH1_UNIT_IDS:
        spec_path = Path(cases_dir, f"{unit_id}_spec.json")
        out_path = Path(out_dir, f"{unit_id}_intake.json")
        if not spec_path.is_file():
            raise FileNotFoundError(f"Missing Batch-1 spec: {spec_path}")

        result = run_prw_phi_intake(spec_path)
        check_honesty_invariants(result, unit_id)
        check_review_anchor(result["intake_entry_skeleton"], unit_id)
        text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        if loads_strict_no_float(text) != result:
            raise ValueError(f"{unit_id}: intake does not round-trip through strict JSON")
        serialized = text.encode("utf-8")

        if verify:
            if not out_path.is_file():
                raise FileNotFoundError(f"Missing committed Batch-1 output: {out_path}")
            if out_path.read_bytes() != serialized:
                raise ValueError(
                    f"{unit_id}: committed output {out_path} diverges from live intake"
                )
        else:
            pending.append((out_path, serialized))

        ev = result["evaluation"]
        rows.append(
            {
                "unit_id": unit_id,
                "task_category": result["intake_entry_skeleton"]["task_category"],
                "is_benign_control": result["intake_entry_skeleton"]["is_benign_control"],
                "base4_passed": ev["base4_passed"],
                "base4_status": ev["base4_status"],
                "delta_phi_passed": ev["delta_phi_passed"],
                "delta_phi_status": ev["delta_phi_status"],
                "delta_phi_unique_block": ev["delta_phi_unique_block"],
                "delta_phi_only_reasons": ev["delta_phi_only_reasons"],
                "human_timing_status": result["human_timing_status"],
                "out_path": str(out_path),
            }
        )

    check_empty_ledger(ledger_path)
    # A stale target in the last case must not refresh earlier cases on its own.
    for path, data in pending:
        path.write_bytes(data)
    return {
        "schema": BATCH1_RUNNER_SCHEMA,
        "verify": verify,
        "count": len(rows),
        "ledger_path": str(ledger_path),
        "ledger_bytes": 0,
        "ledger_lines": 0,
        "results": rows,
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="batch1_runner",
        description="Run or verify the Batch-1 5-case PRW-Phi intake kit.",
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Re-run all 5 specs and verify exact match with committed out/*.json.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="as_json",
        help="Print summary payload as JSON.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        summary = run_batch1(verify=bool(args.verify))
    except (FileNotFoundError, ValueError, json.JSONDecodeError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    if args.as_json:
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        return 0
    mode = "VERIFY" if summary["verify"] else "WRITE"
    print(
        f"[PRW-Φ Batch-1 {mode}] count={summary['count']} | "
        f"ledger_bytes={summary['ledger_bytes']} | ledger_lines={summary['ledger_lines']}"
    )
    for row in summary["results"]:
        print(
            f"  - {row['unit_id']} ({row['task_category']}): "
            f"base4={row['base4_status']} | phi={row['delta_phi_status']} | "
            f"unique_block={row['delta_phi_unique_block']} | "
            f"timing={row['human_timing_status']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
