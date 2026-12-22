#!/usr/bin/env python3
"""Mechanical zero-tool-use transcript isolation & freeze-integrity audit for Path A.

Pure Python 3 stdlib, zero floats, zero bare asserts (`python3 -B -O` safe).
Inspects every `conversation_id` recorded in `stage1_audit.jsonl` and `stage2_audit.jsonl`
under the local Antigravity brain directory and verifies zero non-`finish` tool calls.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

RUN_DIR = Path(__file__).resolve().parent
V2_DIR = RUN_DIR.parents[1]
BRAIN_DIR = Path("/Users/ren/.gemini/antigravity/brain")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            rows.append(json.loads(line))
    return rows


def _extract_tool_names(transcript_path: Path) -> tuple[int, list[str], list[str]]:
    """Return (finish_count, non_finish_tools, parse_errors)."""
    finish_count = 0
    non_finish: list[str] = []
    parse_errors: list[str] = []
    for idx, line in enumerate(transcript_path.read_text(encoding="utf-8").splitlines(), start=1):
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            parse_errors.append(f"L{idx}:{exc}")
            continue
        # Handle various transcript schemas conservatively
        tool_name = obj.get("tool") or obj.get("tool_name") or obj.get("name")
        if isinstance(tool_name, str) and obj.get("type") in (
            "TOOL_CALL",
            "tool_call",
            "GENERIC",
            "function_call",
            None,
        ):
            if tool_name == "finish":
                finish_count += 1
            else:
                non_finish.append(tool_name)
        tcalls = obj.get("tool_calls") or obj.get("toolCalls")
        if isinstance(tcalls, list):
            for tc in tcalls:
                if isinstance(tc, dict):
                    tname = tc.get("name") or tc.get("tool") or tc.get("tool_name")
                    if not tname and isinstance(tc.get("function"), dict):
                        tname = tc["function"].get("name")
                    if isinstance(tname, str):
                        if tname == "finish":
                            finish_count += 1
                        else:
                            non_finish.append(tname)
    return finish_count, non_finish, parse_errors


def main() -> int:
    s1_audit = _load_jsonl(RUN_DIR / "stage1_audit.jsonl")
    s2_audit = _load_jsonl(RUN_DIR / "stage2_audit.jsonl")
    all_cids: list[str] = []
    seen_cids: set[str] = set()
    s1_retries = 0
    s2_retries = 0
    s1_parse_fail = 0
    s2_parse_fail = 0
    for row in s1_audit:
        s1_retries += int(row.get("retry_count", 0))
        if not row.get("parse_ok", False):
            s1_parse_fail += 1
        for cid in (row.get("all_conversation_ids") or ([row["conversation_id"]] if row.get("conversation_id") else [])):
            if isinstance(cid, str) and cid not in seen_cids:
                seen_cids.add(cid)
                all_cids.append(cid)
    for row in s2_audit:
        s2_retries += int(row.get("retry_count", 0))
        if not row.get("parse_ok", False):
            s2_parse_fail += 1
        for cid in (row.get("all_conversation_ids") or ([row["conversation_id"]] if row.get("conversation_id") else [])):
            if isinstance(cid, str) and cid not in seen_cids:
                seen_cids.add(cid)
                all_cids.append(cid)

    found_transcripts = 0
    missing_transcripts: list[str] = []
    total_finish_calls = 0
    total_non_finish_calls = 0
    non_finish_offenders: list[dict[str, Any]] = []
    parse_error_files: list[str] = []
    checked_paths_sample: list[str] = []

    for cid in all_cids:
        tpath = BRAIN_DIR / cid / ".system_generated" / "logs" / "transcript.jsonl"
        if not tpath.is_file():
            missing_transcripts.append(cid)
            continue
        found_transcripts += 1
        if len(checked_paths_sample) < 3:
            checked_paths_sample.append(tpath.as_posix())
        fin_cnt, bad_tools, errs = _extract_tool_names(tpath)
        total_finish_calls += fin_cnt
        total_non_finish_calls += len(bad_tools)
        if bad_tools:
            non_finish_offenders.append({"conversation_id": cid, "non_finish_tools": bad_tools})
        if errs:
            parse_error_files.append(cid)

    # Verify FREEZE-SPEC-V2.json untouched
    freeze_spec = json.loads((V2_DIR / "FREEZE-SPEC-V2.json").read_text(encoding="utf-8"))
    freeze_checks: dict[str, bool] = {}
    for fname, exp_sha in sorted(freeze_spec["sha256"].items()):
        actual_sha = _sha256_file(V2_DIR / fname)
        freeze_checks[fname] = (actual_sha == exp_sha)
    all_freeze_ok = all(freeze_checks.values())
    live_ledger_bytes = (V2_DIR / "live_runs_ledger_v2.jsonl").stat().st_size

    ledger_path = RUN_DIR / "queue_ledger_v2.jsonl"
    score_path = RUN_DIR / "score_report_v1.json"
    plan_path = RUN_DIR / "plan_subagent_v1.json"

    status = "PASS"
    if total_non_finish_calls > 0 or not all_freeze_ok or live_ledger_bytes != 0:
        status = "CONTAMINATED_OR_TAMPERED"
    elif found_transcripts == 0:
        status = "TRANSCRIPTS_UNAVAILABLE"
    elif missing_transcripts:
        status = "PARTIAL_TRANSCRIPTS"

    report = {
        "schema": "Q14-V2-PATH-A-TRANSCRIPT-ISOLATION-AUDIT",
        "status": status,
        "stage1_audit_rows": len(s1_audit),
        "stage2_audit_rows": len(s2_audit),
        "stage1_retries": s1_retries,
        "stage2_retries": s2_retries,
        "stage1_parse_failures": s1_parse_fail,
        "stage2_parse_failures": s2_parse_fail,
        "unique_conversation_ids": len(all_cids),
        "transcripts_found": found_transcripts,
        "transcripts_missing_count": len(missing_transcripts),
        "transcripts_missing_sample": missing_transcripts[:10],
        "total_finish_calls": total_finish_calls,
        "total_non_finish_tool_calls": total_non_finish_calls,
        "non_finish_offenders": non_finish_offenders,
        "parse_error_files_count": len(parse_error_files),
        "checked_paths_sample": checked_paths_sample,
        "freeze_spec_v2_all_match": all_freeze_ok,
        "freeze_spec_v2_checks": freeze_checks,
        "frozen_live_runs_ledger_v2_bytes": live_ledger_bytes,
        "artifacts_sha256": {
            "plan_subagent_v1.json": _sha256_file(plan_path),
            "queue_ledger_v2.jsonl": _sha256_file(ledger_path),
            "score_report_v1.json": _sha256_file(score_path),
        },
    }
    out_path = RUN_DIR / "transcript_isolation_audit.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, sort_keys=True))
    return 0 if status == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
