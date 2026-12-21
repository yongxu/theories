#!/usr/bin/env python3
"""Deterministic runner and verifier for empirical/mirror/git-decision-audit-v1.

Runs ``mirror/git_decision_audit.py`` on two pinned first-parent Git ranges
ending at ``019b933b95`` (``window_days=14``), executes the read-only
``batch1_runner.py --verify`` check, verifies both human ledgers remain exactly
0 bytes / 0 lines, and emits or verifies ``results/git_decision_audit_report.json``.

Pure Python 3 stdlib only, zero bare ``assert`` statements, zero float literals
or floating-point conversions, line width <= 100 chars.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Sequence


SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parents[2]
AUDIT_SCRIPT = Path(REPO_ROOT, "mirror", "git_decision_audit.py")
BATCH1_SCRIPT = Path(
    REPO_ROOT,
    "docs",
    "design",
    "nature-of-wen",
    "prw_phi_intake",
    "batch1_runner.py",
)
RESULTS_DIR = Path(SUITE_DIR, "results")
REPORT_PATH = Path(RESULTS_DIR, "git_decision_audit_report.json")

SCHEMA = "git-decision-audit-v1-report/v1"
PINNED_HEAD_SHA = "019b933b958b352107217f6c085f002406c33624"
PINNED_RANGES: tuple[str, ...] = (
    "019b933b95~40..019b933b95",
    "019b933b95~20..019b933b95",
)
WINDOW_DAYS = 14

HUMAN_LEDGER_RELPATHS: tuple[str, ...] = (
    "docs/design/nature-of-wen/prw_phi_ledger.jsonl",
    "empirical/human/wen-mirror-pilot-v2/pilot_runs_ledger.jsonl",
)


class SuiteError(RuntimeError):
    """Raised when audit replay, schema validation, or ledger guards fail."""


def _reject_float(raw: str) -> Any:
    raise SuiteError(f"float literal rejected in JSON payload: {raw}")


def _reject_constant(raw: str) -> Any:
    raise SuiteError(f"non-finite JSON constant rejected: {raw}")


def loads_strict_no_float(text: str) -> Any:
    """Parse JSON while rejecting any floating-point numbers or NaN/Infinity."""
    return json.loads(
        text,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
    )


def _to_repo_rel(raw_path: str, repo_root: Path) -> str:
    candidate = Path(raw_path)
    try:
        return candidate.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return raw_path


def _run_json_subprocess(cmd: Sequence[str], label: str) -> tuple[int, dict[str, Any]]:
    proc = subprocess.run(
        list(cmd),
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        detail = proc.stderr.strip() or proc.stdout.strip() or f"exit {proc.returncode}"
        raise SuiteError(f"{label} failed (exit {proc.returncode}): {detail}")
    try:
        payload = loads_strict_no_float(proc.stdout)
    except json.JSONDecodeError as exc:
        raise SuiteError(f"{label} emitted invalid JSON: {exc}") from exc
    if not isinstance(payload, dict):
        raise SuiteError(f"{label} emitted non-object JSON payload")
    return proc.returncode, payload


def check_human_ledgers(repo_root: Path = REPO_ROOT) -> list[dict[str, Any]]:
    """Verify both human-run ledgers exist and remain strictly 0 bytes / 0 lines."""
    records: list[dict[str, Any]] = []
    for rel_path in HUMAN_LEDGER_RELPATHS:
        ledger_path = Path(repo_root, rel_path)
        if not ledger_path.is_file():
            raise SuiteError(f"human ledger missing: {rel_path}")
        raw = ledger_path.read_bytes()
        byte_size = len(raw)
        line_count = len(raw.splitlines())
        if byte_size != 0 or line_count != 0:
            raise SuiteError(
                f"human ledger must remain 0 B / 0 lines: {rel_path} "
                f"(got {byte_size} B / {line_count} lines)"
            )
        records.append(
            {
                "byte_size": byte_size,
                "line_count": line_count,
                "path": rel_path,
                "status": "PENDING_HUMAN_RUNS",
            }
        )
    return records


def run_git_audit(repo_root: Path, rev_range: str, window_days: int) -> dict[str, Any]:
    """Run ``mirror/git_decision_audit.py`` read-only for one pinned range."""
    cmd = (
        sys.executable,
        "-B",
        "-O",
        str(AUDIT_SCRIPT),
        "--repo",
        str(repo_root),
        "--range",
        rev_range,
        "--window-days",
        str(window_days),
    )
    _, payload = _run_json_subprocess(cmd, f"git_decision_audit[{rev_range}]")
    if payload.get("schema") != "open-mirror-git-decision-audit/v1":
        raise SuiteError(
            f"unexpected schema for {rev_range}: {payload.get('schema')!r}"
        )
    if payload.get("range") != rev_range:
        raise SuiteError(f"range mismatch: expected {rev_range!r}, got {payload.get('range')!r}")
    if payload.get("head_sha") != PINNED_HEAD_SHA:
        raise SuiteError(
            f"head_sha mismatch for {rev_range}: expected {PINNED_HEAD_SHA!r}, "
            f"got {payload.get('head_sha')!r}"
        )
    if payload.get("window_days") != window_days:
        raise SuiteError(
            f"window_days mismatch for {rev_range}: expected {window_days}, "
            f"got {payload.get('window_days')!r}"
        )
    return payload


def run_batch1_verify(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run ``batch1_runner.py --verify --json`` read-only and normalize repo paths."""
    cmd = (
        sys.executable,
        "-B",
        "-O",
        str(BATCH1_SCRIPT),
        "--verify",
        "--json",
    )
    exit_code, raw_payload = _run_json_subprocess(cmd, "batch1_runner --verify")
    if raw_payload.get("verify") is not True:
        raise SuiteError("batch1_runner output missing verify=true")
    if raw_payload.get("ledger_bytes") != 0 or raw_payload.get("ledger_lines") != 0:
        raise SuiteError("batch1_runner reported non-empty PRW-Phi ledger")
    raw_results = raw_payload.get("results")
    if not isinstance(raw_results, list):
        raise SuiteError("batch1_runner output missing results list")

    normalized_results: list[dict[str, Any]] = []
    for row in raw_results:
        if not isinstance(row, dict):
            raise SuiteError("batch1_runner results contains non-object entry")
        item = dict(row)
        if isinstance(item.get("out_path"), str):
            item["out_path"] = _to_repo_rel(item["out_path"], repo_root)
        normalized_results.append(item)

    raw_ledger_path = raw_payload.get("ledger_path")
    ledger_rel = (
        _to_repo_rel(raw_ledger_path, repo_root)
        if isinstance(raw_ledger_path, str)
        else raw_ledger_path
    )
    return {
        "count": raw_payload.get("count"),
        "exit_code": exit_code,
        "ledger_bytes": raw_payload.get("ledger_bytes"),
        "ledger_lines": raw_payload.get("ledger_lines"),
        "ledger_path": ledger_rel,
        "results": normalized_results,
        "schema": raw_payload.get("schema"),
        "verify": raw_payload.get("verify"),
    }


def build_report(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Assemble the canonical report payload without mutating any input file."""
    audits = [
        run_git_audit(repo_root, rev_range, WINDOW_DAYS)
        for rev_range in PINNED_RANGES
    ]
    batch1_verify = run_batch1_verify(repo_root)
    human_ledgers = check_human_ledgers(repo_root)
    return {
        "audits": audits,
        "batch1_verify": batch1_verify,
        "human_ledgers": human_ledgers,
        "limits": [
            "Audit covers first-parent git history only within two pinned ranges ending at "
            "019b933b95.",
            "The two pinned ranges overlap (019b933b95~20..019b933b95 is a suffix of ~40..0).",
            "Git receipt-signal presence is syntactic and does not prove semantic correctness "
            "or causal alignment effect.",
            "All denominator commits have status WINDOW_OPEN (14-day window unelapsed relative "
            "to head_timestamp), so retraction_rate_bounds remain [0/1, 1/1] and verdict is WEI.",
            "Does not substitute for human reading-time studies; both human ledgers remain "
            "0 bytes / 0 lines (PENDING_HUMAN_RUNS).",
        ],
        "pinned_head_sha": PINNED_HEAD_SHA,
        "pinned_ranges": list(PINNED_RANGES),
        "schema": SCHEMA,
        "window_days": WINDOW_DAYS,
    }


def serialize_report(report: dict[str, Any]) -> bytes:
    """Serialize report canonically with UTF-8, sorted keys, and trailing newline."""
    text = json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    if loads_strict_no_float(text) != report:
        raise SuiteError("report failed strict no-float JSON round-trip")
    return text.encode("utf-8")


def run_suite(*, verify: bool = False, report_path: Path = REPORT_PATH) -> dict[str, Any]:
    """Generate or verbatim-verify ``results/git_decision_audit_report.json``."""
    report = build_report(REPO_ROOT)
    serialized = serialize_report(report)
    if verify:
        if not report_path.is_file():
            raise SuiteError(f"committed report missing: {report_path}")
        committed = report_path.read_bytes()
        if committed != serialized:
            raise SuiteError(
                f"committed report diverges from live replay: {report_path}"
            )
    else:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_bytes(serialized)
    return report


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="run_git_decision_audit_v1",
        description=(
            "Run or verbatim-verify empirical/mirror/git-decision-audit-v1 "
            "against committed results/git_decision_audit_report.json."
        ),
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Replay live and compare verbatim against committed report without writing.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        report = run_suite(verify=bool(args.verify))
    except SuiteError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    mode = "VERIFY" if args.verify else "WRITE"
    print(f"[git-decision-audit-v1 {mode}] schema={report['schema']} head={PINNED_HEAD_SHA[:10]}")
    for audit in report["audits"]:
        bounds = audit["bounds"]
        print(
            f"  - {audit['range']}: N={audit['denominator_n']} | "
            f"cov={bounds['receipt_coverage_bounds']} | "
            f"retr={bounds['retraction_rate_bounds']} | "
            f"verdict={audit['verdict']} | open={bounds['window_open_count']}"
        )
    b1 = report["batch1_verify"]
    print(
        f"  - batch1_verify: exit={b1['exit_code']} count={b1['count']} "
        f"ledger_bytes={b1['ledger_bytes']} ledger_lines={b1['ledger_lines']}"
    )
    for ledger in report["human_ledgers"]:
        print(
            f"  - ledger {ledger['path']}: "
            f"{ledger['byte_size']} B / {ledger['line_count']} lines ({ledger['status']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
