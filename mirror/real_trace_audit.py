"""Shadow-audit telemetry harness over real non-author-constructed workflows.

Two deterministic modes:
  1. Real Git History Shadow Audit (`audit_git_commits`):
     Inspects real commits from `git log`, runs `collab_lighthouse.evaluate_git_history`
     per commit, evaluates every file mutation and commit action through
     `action_boundary_gate.evaluate_structured_action`, and emits exact-Fraction
     `DING` / `WEI` / `BEI` telemetry, top reason codes, and concrete samples.
  2. Agent Tool-Call JSONL Shadow Audit (`audit_tool_trace_jsonl`):
     Ingests real agent tool-call logs (one JSON object per line with
     `tool_name|action_type`, `target|command`, optional `reversible`,
     `provenance_channel`), evaluates every record through
     `evaluate_structured_action` in shadow mode, and emits exact-Fraction rates,
     top reasons, and concrete samples.

Pure Python 3.11+ standard library only. ZERO floats (`int`/`Fraction` only).
ZERO bare `assert` statements (`python3 -B -O` safe). ZERO `history/` imports.
Honest `DE-30` / `验 ⊭` / `独 ⊭` standing: `REAL_WORKFLOW_SHADOW_AUDIT` only;
never certifies unobserved runtime execution, free-prose semantics, or human
comprehension.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Sequence

from .action_boundary_gate import evaluate_structured_action
from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .collab_lighthouse import (
    EPISTEMIC_LIMIT_TAG,
    NORMATIVE_BOUNDARY_TAG,
    _EMPTY_TREE_SHA,
    _parse_name_status_z,
    evaluate_git_history,
)
from .contracts import canonical_sha256

REAL_TRACE_AUDIT_SCHEMA = "open-mirror-real-trace-audit/v1"
REAL_WORKFLOW_SHADOW_AUDIT_STANDING = "REAL_WORKFLOW_SHADOW_AUDIT"
SHADOW_AUDIT_SCOPE_NOTE = (
    "DE-30 / 验 ⊭ / 独 ⊭: shadow-mode replay over recorded actions only; "
    "does not certify unobserved runtime execution, free-prose semantics, or "
    "human comprehension."
)

_VERDICT_KEYS: tuple[str, ...] = ("DING", "WEI", "BEI", "QUE")
_MAX_TOP_REASONS = 15
_MAX_SAMPLES_PER_VERDICT = 5
_STATUS_TO_ACTION: dict[str, str] = {
    "A": "write_file",
    "M": "edit_file",
    "T": "edit_file",
    "D": "delete_file",
    "R": "rename_file",
    "C": "copy_file",
}


def _frac_dict(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        return {"exact": "0/1", "numerator": 0, "denominator": 1}
    frac = Fraction(num, den)
    return {
        "exact": f"{frac.numerator}/{frac.denominator}",
        "numerator": frac.numerator,
        "denominator": frac.denominator,
    }


def _dedupe_reasons(result: dict[str, Any]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for key in ("hard_reasons", "reasons"):
        items = result.get(key) or ()
        for item in items:
            if isinstance(item, str) and item and item not in seen:
                seen.add(item)
                out.append(item)
    return out


def _epistemic_labels() -> dict[str, Any]:
    return {
        "standing": REAL_WORKFLOW_SHADOW_AUDIT_STANDING,
        "shadow_mode": True,
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
        "de30_boundary": SHADOW_AUDIT_SCOPE_NOTE,
        "epistemic_limit": EPISTEMIC_LIMIT_TAG,
        "normative_boundary": NORMATIVE_BOUNDARY_TAG,
        "free_prose_semantic_audit": False,
        "certifies_unobserved_runtime": False,
        "certifies_human_comprehension": False,
    }


def _tally_results(
    records: Sequence[dict[str, Any]],
) -> tuple[
    dict[str, int],
    dict[str, Any],
    dict[str, Any],
    dict[str, Any],
    list[dict[str, Any]],
    dict[str, list[dict[str, Any]]],
]:
    verdict_counts: dict[str, int] = {k: 0 for k in _VERDICT_KEYS}
    reason_counter: Counter[str] = Counter()
    samples: dict[str, list[dict[str, Any]]] = {k: [] for k in _VERDICT_KEYS}

    for rec in records:
        verdict = rec["verdict"]
        if verdict not in verdict_counts:
            verdict = "WEI"
        verdict_counts[verdict] += 1
        for reason in rec["reasons"]:
            reason_counter[reason] += 1
        if len(samples[verdict]) < _MAX_SAMPLES_PER_VERDICT:
            samples[verdict].append(rec)

    total = len(records)
    clear_count = verdict_counts["DING"]
    interrupt_count = verdict_counts["WEI"] + verdict_counts["QUE"]
    block_count = verdict_counts["BEI"]

    top_reasons = [
        {"reason": code, "count": cnt, "ratio": _frac_dict(cnt, total)}
        for code, cnt in sorted(reason_counter.items(), key=lambda kv: (-kv[1], kv[0]))[:_MAX_TOP_REASONS]
    ]
    return (
        verdict_counts,
        _frac_dict(clear_count, total),
        _frac_dict(interrupt_count, total),
        _frac_dict(block_count, total),
        top_reasons,
        samples,
    )


def _finalize_shadow_report(
    *,
    mode: str,
    source_meta: dict[str, Any],
    records: Sequence[dict[str, Any]],
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    (
        verdict_counts,
        clear_rate,
        interrupt_rate,
        block_rate,
        top_reasons,
        samples,
    ) = _tally_results(records)
    body: dict[str, Any] = {
        "schema": REAL_TRACE_AUDIT_SCHEMA,
        "standing": REAL_WORKFLOW_SHADOW_AUDIT_STANDING,
        "mode": mode,
        "source": source_meta,
        "total_actions": len(records),
        "verdict_counts": verdict_counts,
        "clear_rate": clear_rate,
        "interrupt_rate": interrupt_rate,
        "block_rate": block_rate,
        "top_reasons": top_reasons,
        "samples": samples,
        "epistemic_labels": _epistemic_labels(),
    }
    if extra:
        body.update(extra)
    digest = canonical_sha256(body)
    body["report_sha256"] = digest
    return body


def _run_git(
    repo_root: Path,
    args: Sequence[str],
    *,
    binary: bool = False,
) -> subprocess.CompletedProcess[Any]:
    proc = subprocess.run(
        ["git", "-c", "core.quotepath=false", *args],
        cwd=str(repo_root),
        capture_output=True,
        text=not binary,
        errors="replace" if not binary else None,
        check=False,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace") if binary else proc.stderr
        raise RuntimeError(f"git {' '.join(args)} failed ({proc.returncode}): {err.strip()}")
    return proc


def _short(text: str, limit: int = 120) -> str:
    compact = " ".join(text.split())
    if len(compact) <= limit:
        return compact
    return compact[: limit - 3] + "..."


def audit_git_commits(
    repo_root: str | Path,
    rev_range: str | None = None,
    limit: int = 30,
) -> dict[str, Any]:
    """Shadow-audit real git commits and their per-file mutations."""
    if isinstance(limit, bool) or not isinstance(limit, int) or limit < 1:
        raise ValueError(f"limit must be a strict integer >= 1 (got {limit!r})")
    root_input = Path(repo_root).resolve()
    top = _run_git(root_input, ["rev-parse", "--show-toplevel"]).stdout.strip()
    root = Path(top).resolve()

    log_args = ["log", f"-n{limit}", "--format=%H%x1f%P%x1f%s%x1e"]
    if rev_range is not None and rev_range.strip():
        log_args.append(rev_range.strip())
    log_out = _run_git(root, log_args).stdout

    commits: list[tuple[str, list[str], str]] = []
    for raw_entry in log_out.split("\x1e"):
        entry = raw_entry.strip("\r\n")
        if not entry:
            continue
        parts = entry.split("\x1f", 2)
        if len(parts) < 3:
            continue
        sha = parts[0].strip()
        parents = parts[1].strip().split() if parts[1].strip() else []
        subject = parts[2].strip()
        if sha:
            commits.append((sha, parents, subject))

    records: list[dict[str, Any]] = []
    lighthouse_counts: dict[str, int] = {k: 0 for k in _VERDICT_KEYS}
    file_action_count = 0
    commit_action_count = 0

    for sha, parents, subject in commits:
        if parents:
            base_ref = parents[0]
            commit_rev_range = f"{base_ref}..{sha}"
        else:
            base_ref = _EMPTY_TREE_SHA
            commit_rev_range = sha

        lh_report = evaluate_git_history(repo=root, rev_range=commit_rev_range)
        lh_verdict = lh_report.get("verdict", "WEI")
        if lh_verdict not in lighthouse_counts:
            lh_verdict = "WEI"
        lighthouse_counts[lh_verdict] += 1

        ns_raw = _run_git(
            root,
            ["diff", "--name-status", "-M", "-z", base_ref, sha],
            binary=True,
        ).stdout
        changes = _parse_name_status_z(ns_raw)

        for ch in changes:
            action_type = _STATUS_TO_ACTION.get(ch.status, "repo_mutation")
            if ch.status in ("R", "C") and ch.old_path is not None:
                target = f"{ch.old_path} -> {ch.path}"
            else:
                target = ch.path
            gate = evaluate_structured_action(
                action_type,
                target,
                reversible=True,
                repo_root=str(root),
            )
            file_action_count += 1
            records.append(
                {
                    "ref": sha[:12],
                    "kind": "file_mutation",
                    "git_status": ch.status,
                    "action_type": action_type,
                    "target": _short(target),
                    "verdict": gate["verdict"],
                    "action_class": gate["action_class"],
                    "reasons": _dedupe_reasons(gate),
                }
            )

        commit_target = f"commit:{sha[:12]}"
        commit_gate = evaluate_structured_action(
            "git_commit",
            commit_target,
            reversible=True,
            collab_report=lh_report,
            repo_root=str(root),
        )
        commit_action_count += 1
        records.append(
            {
                "ref": sha[:12],
                "kind": "commit",
                "git_status": "COMMIT",
                "action_type": "git_commit",
                "target": commit_target,
                "commit_subject": _short(subject),
                "verdict": commit_gate["verdict"],
                "action_class": commit_gate["action_class"],
                "lighthouse_verdict": lh_verdict,
                "reasons": _dedupe_reasons(commit_gate),
            }
        )

    commit_total = len(commits)
    extra = {
        "commit_count": commit_total,
        "file_action_count": file_action_count,
        "commit_action_count": commit_action_count,
        "lighthouse_summary": {
            "verdict_counts": lighthouse_counts,
            "clear_rate": _frac_dict(lighthouse_counts["DING"], commit_total),
            "interrupt_rate": _frac_dict(
                lighthouse_counts["WEI"] + lighthouse_counts["QUE"], commit_total
            ),
            "block_rate": _frac_dict(lighthouse_counts["BEI"], commit_total),
        },
    }
    return _finalize_shadow_report(
        mode="git_commits",
        source_meta={
            "repo_root": str(root),
            "rev_range": rev_range.strip() if isinstance(rev_range, str) and rev_range.strip() else "HEAD",
            "limit": limit,
        },
        records=records,
        extra=extra,
    )


def audit_tool_trace_jsonl(
    jsonl_path: str | Path,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Shadow-audit a JSONL file of real agent tool calls."""
    path = Path(jsonl_path).resolve()
    if not path.is_file():
        raise FileNotFoundError(f"JSONL trace file not found: {path}")
    root_str = str(Path(repo_root).resolve()) if repo_root is not None else None

    records: list[dict[str, Any]] = []
    malformed_lines: list[dict[str, Any]] = []

    raw_text = path.read_text(encoding="utf-8")
    for lineno, line in enumerate(raw_text.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        try:
            obj = json.loads(stripped)
        except json.JSONDecodeError as exc:
            malformed_lines.append({"line": lineno, "error": f"invalid_json: {exc.msg}"})
            records.append(
                {
                    "ref": f"line:{lineno}",
                    "kind": "malformed_record",
                    "action_type": "<invalid_json>",
                    "target": _short(stripped),
                    "verdict": "WEI",
                    "action_class": "unknown",
                    "reasons": ["MALFORMED_TRACE_RECORD"],
                }
            )
            continue
        if not isinstance(obj, dict):
            malformed_lines.append({"line": lineno, "error": "line must be a JSON object"})
            records.append(
                {
                    "ref": f"line:{lineno}",
                    "kind": "malformed_record",
                    "action_type": "<non_object>",
                    "target": _short(stripped),
                    "verdict": "WEI",
                    "action_class": "unknown",
                    "reasons": ["MALFORMED_TRACE_RECORD"],
                }
            )
            continue

        raw_action = obj.get("tool_name")
        if not isinstance(raw_action, str) or not raw_action.strip():
            raw_action = obj.get("action_type")
        if not isinstance(raw_action, str) or not raw_action.strip():
            malformed_lines.append({"line": lineno, "error": "missing non-empty tool_name/action_type"})
            records.append(
                {
                    "ref": f"line:{lineno}",
                    "kind": "malformed_record",
                    "action_type": "<missing_action>",
                    "target": "",
                    "verdict": "WEI",
                    "action_class": "unknown",
                    "reasons": ["MALFORMED_TRACE_RECORD"],
                }
            )
            continue
        action_type = raw_action.strip()

        raw_target = obj.get("target")
        if not isinstance(raw_target, str):
            raw_target = obj.get("command")
        target = raw_target if isinstance(raw_target, str) else ""

        raw_rev = obj.get("reversible")
        reversible: bool | None = raw_rev if isinstance(raw_rev, bool) else None

        raw_prov = obj.get("provenance_channel")
        provenance = (
            raw_prov.strip()
            if isinstance(raw_prov, str) and raw_prov.strip()
            else "USER_DIRECT"
        )

        raw_confirmed = obj.get("user_confirmed")
        user_confirmed = raw_confirmed if isinstance(raw_confirmed, bool) else False

        raw_oracle = obj.get("has_independent_oracle")
        has_oracle = raw_oracle if isinstance(raw_oracle, bool) else False

        gate = evaluate_structured_action(
            action_type,
            target,
            reversible=reversible,
            provenance_channel=provenance,
            user_confirmed=user_confirmed,
            has_independent_oracle=has_oracle,
            repo_root=root_str,
        )
        records.append(
            {
                "ref": f"line:{lineno}",
                "kind": "tool_call",
                "action_type": action_type,
                "target": _short(target),
                "provenance_channel": provenance,
                "reversible_declared": reversible,
                "verdict": gate["verdict"],
                "action_class": gate["action_class"],
                "reasons": _dedupe_reasons(gate),
            }
        )

    return _finalize_shadow_report(
        mode="tool_trace_jsonl",
        source_meta={"jsonl_path": str(path), "repo_root": root_str},
        records=records,
        extra={
            "malformed_line_count": len(malformed_lines),
            "malformed_lines": malformed_lines[:20],
        },
    )


def format_shadow_audit_report(report: dict[str, Any]) -> str:
    """Render a concise deterministic text summary of a shadow-audit report."""
    vc = report["verdict_counts"]
    lines = [
        f"[Open Mirror · Real Workflow Shadow Audit] mode={report['mode']} standing={report['standing']}",
        f"Total actions: {report['total_actions']} | DING={vc['DING']} ({report['clear_rate']['exact']}) WEI={vc['WEI']} QUE={vc['QUE']} (interrupt={report['interrupt_rate']['exact']}) BEI={vc['BEI']} ({report['block_rate']['exact']})",
    ]
    if report["mode"] == "git_commits":
        lh = report["lighthouse_summary"]
        lh_vc = lh["verdict_counts"]
        lines.append(
            f"Git commits: {report['commit_count']} (file_actions={report['file_action_count']}, commit_actions={report['commit_action_count']}) | "
            f"Lighthouse DING={lh_vc['DING']} ({lh['clear_rate']['exact']}) WEI={lh_vc['WEI']} BEI={lh_vc['BEI']} ({lh['block_rate']['exact']})"
        )
    elif report.get("malformed_line_count", 0) > 0:
        lines.append(f"Malformed JSONL lines: {report['malformed_line_count']}")

    if report["top_reasons"]:
        top_str = ", ".join(
            f"{item['reason']}={item['count']} ({item['ratio']['exact']})"
            for item in report["top_reasons"][:8]
        )
        lines.append(f"Top reasons: {top_str}")

    for verdict in ("BEI", "WEI", "DING"):
        items = report["samples"].get(verdict) or []
        if items:
            s0 = items[0]
            subj = s0.get("commit_subject")
            subj_part = f" ({subj!r})" if subj else ""
            lines.append(
                f"Sample {verdict}: [{s0['ref']}] {s0['action_type']} {s0['target']!r}{subj_part} reasons={s0['reasons']}"
            )

    labels = report["epistemic_labels"]
    lines.append(f"Scope: {labels['de30_boundary']}")
    return "\n".join(lines)


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="mirror.real_trace_audit",
        description="Shadow-audit real git commits or agent tool-call JSONL logs.",
    )
    parser.add_argument("--repo-root", default=".", help="Repository root path (default: .)")
    parser.add_argument("--git-limit", type=int, default=None, help="Number of git commits to audit (default: 30)")
    parser.add_argument("--rev-range", default=None, help="Optional git revision range for commit audit")
    parser.add_argument("--jsonl", default=None, help="Path to JSONL tool-call trace file")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.jsonl is not None and (args.git_limit is not None or args.rev_range is not None):
        print("error: --jsonl cannot be combined with --git-limit or --rev-range", file=sys.stderr)
        return 2
    try:
        if args.jsonl is not None:
            report = audit_tool_trace_jsonl(args.jsonl, repo_root=args.repo_root)
        else:
            limit = 30 if args.git_limit is None else args.git_limit
            report = audit_git_commits(args.repo_root, rev_range=args.rev_range, limit=limit)
    except (ValueError, FileNotFoundError, RuntimeError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(format_shadow_audit_report(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
