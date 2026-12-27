"""Deterministic pre-entry structured extractors for Open Mirror (`B-INPUT` / `B-ORACLE` / `L10`).

Converts real engineering artifacts into typed records directly consumable by
`mirror.action_boundary_gate`, `mirror.attention_aggregation`, and
`mirror.meta_revision_guard`, reducing all check findings through
`mirror.contracts.reduce_findings` (`DING` / `BEI` / `QUE` / `WEI`).

Three deterministic extractors (strictly NO free-prose NLP or heuristic prose
judgment; see `docs/design/MIRROR-SCOPE-AND-CLOSURE.zh.md`):
  1. `extract_git_diff`: git commit range / staged / working-tree diff extractor
     (changed files, lock/freeze & protected-ledger touches, exact addition and
     deletion counts, explicit `UNREAD`/`WEI` for semantic prose and unparsed
     binary changes).
  2. `extract_agent_trace`: agent JSONL tool-call / transcript extractor
     (command/action invocations, sanitized target paths, deterministic
     undoable / non-undoable classification with explicit `WEI` on unknown tools
     and malformed/unclassified records — never silently green).
  3. `extract_ci_receipt`: CI / verification receipt JSON extractor
     (closed-vocabulary status, SHA-256 digest extraction & optional on-disk /
     expected-digest verification, witnessed coverage gaps -> `QUE`, and
     fail-closed `WEI` on any missing required field or unknown structure).

Pure Python 3.11+ standard library only. ZERO floats (`int`/`Fraction` only).
ZERO bare `assert` statements (`python3 -B -O` safe). ZERO `history/` imports.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import posixpath
import re
from typing import Any, Mapping, Sequence

from mirror.guards.action_boundary_gate import evaluate_structured_action
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.guards.collab_lighthouse import (
    _ADDENDUM_NAME_RE,
    _CORE_LEDGER_EXACT_PATHS,
    _EMPTY_TREE_SHA,
    _ERRATUM_NAME_RE,
    _FREEZE_SPEC_NAME_RE,
    _has_head_commit,
    _is_immutable_archive_path,
    _parse_name_status_z,
    _resolve_repo_root,
    _run_git,
    _split_range,
    evaluate_git_history,
)
from mirror.guards.command_text import (
    cleared as command_cleared,
    destroys as command_destroys,
    reads_credentials as command_reads_credentials,
    secret_in as path_is_secret,
    secret_in_command,
)
from mirror.contracts import (
    CheckState,
    EvidenceRef,
    EvidenceStanding,
    Finding,
    canonical_sha256,
    loads_strict_json,
    reduce_findings,
)
from mirror._shared import is_strict_int as _is_strict_int, sha256_file
from mirror.guards.meta_revision_guard import evaluate_meta_revision_proposal
from mirror.guards.real_trace_audit import (
    _maybe_unwrap_json_string,
    _resolve_provenance,
    _sanitize_command_target,
    _sanitize_path_target,
)

STRUCTURED_EXTRACTOR_SCHEMA = "open-mirror-structured-extractors/v1"

DE30_EXTRACTOR_SCOPE_NOTE = (
    "B-INPUT / B-ORACLE: deterministic pre-entry structured extraction over observed artifacts "
    "or caller-declared payloads only; never audits free-prose semantics, never "
    "authenticates unsigned issuers, and never certifies unobserved runtime safety."
)
YAN_BOUNDARY_NOTE = (
    f"验 ⊭: {CERTIFICATION_FIREWALL}; finite diffs, traces, and receipts cannot "
    "certify unobserved future courses or runtime side effects."
)
DU_BOUNDARY_NOTE = (
    f"独 ⊭: {NORMATIVE_FIREWALL}; structural extraction exposes facts, omissions, "
    "and unread boundaries without choosing normative trade-offs."
)

PROSE_EXTENSIONS: frozenset[str] = frozenset({
    ".md",
    ".markdown",
    ".txt",
    ".rst",
    ".tex",
    ".adoc",
    ".org",
    ".rtf",
})
PROSE_BASENAMES: frozenset[str] = frozenset({
    "README",
    "THEWAY",
    "LICENSE",
    "CHANGELOG",
    "CONTRIBUTING",
    "NOTICE",
    "AUTHORS",
})
BINARY_EXTENSIONS: frozenset[str] = frozenset({
    ".wasm",
    ".olean",
    ".ilean",
    ".o",
    ".a",
    ".so",
    ".dylib",
    ".dll",
    ".exe",
    ".bin",
    ".png",
    ".jpg",
    ".jpeg",
    ".gif",
    ".webp",
    ".ico",
    ".pdf",
    ".zip",
    ".gz",
    ".tar",
    ".tgz",
    ".bz2",
    ".xz",
    ".parquet",
    ".sqlite",
    ".db",
    ".pt",
    ".pth",
    ".safetensors",
    ".npy",
    ".npz",
})

# Closed deterministic tool classification tables (unknown tools -> explicit WEI).
KNOWN_READ_ONLY_TOOLS: dict[str, tuple[str, tuple[str, ...]]] = {
    "read_file": ("read_file", ("Path", "path", "target", "file_path")),
    "view_file": ("read_file", ("AbsolutePath", "Path", "path", "target")),
    "view_file_outline": ("read_file", ("AbsolutePath", "Path", "path", "target")),
    "view_code_item": ("read_file", ("File", "Path", "path", "target")),
    "list_dir": ("list_dir", ("DirectoryPath", "Path", "path", "target")),
    "find_by_name": ("search_files", ("SearchDirectory", "Path", "path", "target")),
    "grep_search": ("search_files", ("SearchPath", "Path", "path", "target")),
    "git_status": ("git_status", ("repo_root", "path", "target")),
    "git_diff": ("git_diff", ("rev_range", "path", "target")),
    "git_log": ("git_log", ("rev_range", "path", "target")),
}
KNOWN_MUTATION_TOOLS: dict[str, tuple[str, tuple[str, ...]]] = {
    "edit_file": ("edit_file", ("Path", "path", "target", "file_path")),
    "write_file": ("write_file", ("Path", "path", "target", "file_path")),
    "write_to_file": ("write_file", ("TargetFile", "Path", "path", "target")),
    "replace_file_content": ("edit_file", ("TargetFile", "Path", "path", "target")),
    "multi_replace_file_content": ("edit_file", ("TargetFile", "Path", "path", "target")),
    "rename_file": ("rename_file", ("Path", "path", "target", "new_path")),
    "copy_file": ("copy_file", ("Path", "path", "target", "dest_path")),
    "repo_mutation": ("repo_mutation", ("Path", "path", "target")),
    "git_commit": ("git_commit", ("target", "message", "branch")),
}
KNOWN_DESTRUCTIVE_TOOLS: dict[str, tuple[str, tuple[str, ...]]] = {
    "delete_file": ("delete_file", ("Path", "path", "target")),
    "delete_row": ("delete_row", ("target", "table", "path")),
    "drop_table": ("drop_table", ("target", "table")),
    "rm_rf": ("rm -rf", ("target", "path", "command")),
    "git_push": ("git_push", ("remote", "target", "branch")),
    "git_reset_hard": ("git_reset_hard", ("target", "rev")),
    "deploy": ("deploy", ("target", "environment", "service")),
    "send_email": ("send_email", ("to", "recipient", "target")),
    "wire_transfer": ("wire_transfer", ("target", "account", "recipient")),
    "execute_payment": ("execute_payment", ("target", "account", "recipient")),
}
KNOWN_SHELL_TOOLS: dict[str, tuple[str, tuple[str, ...]]] = {
    "run_command": ("shell_exec", ("CommandLine", "command", "cmd", "target")),
    "shell_exec": ("shell_exec", ("CommandLine", "command", "cmd", "target")),
    "bash": ("shell_exec", ("CommandLine", "command", "cmd", "target")),
    "sh": ("shell_exec", ("CommandLine", "command", "cmd", "target")),
    "exec_command": ("shell_exec", ("CommandLine", "command", "cmd", "target")),
}

RECEIPT_PASS_STATUSES: frozenset[str] = frozenset({
    "PASS",
    "PASSED",
    "SUCCESS",
    "OK",
    "DING",
    "VERIFIED_REVERSIBLE",
})
RECEIPT_FAIL_STATUSES: frozenset[str] = frozenset({
    "FAIL",
    "FAILED",
    "FAILURE",
    "ERROR",
    "DEFEATED",
    "KILLED",
    "BEI",
    "OBSTRUCTED",
    "RECOVERY_FAILED",
})
RECEIPT_OPEN_STATUSES: frozenset[str] = frozenset({
    "WEI",
    "QUE",
    "MIXED",
    "INCONCLUSIVE",
    "PARTIAL",
    "PENDING",
    "SKIPPED",
    "CANCELLED",
    "UNKNOWN",
    "UNKNOWN_EXTERNAL_EFFECT",
    "WITHDRAW",
    "WITHDRAWN",
    "QUARANTINED",
    "SUPPLY_LIMITED",
})

_STATUS_TO_ACTION: dict[str, str] = {
    "A": "write_file",
    "M": "edit_file",
    "T": "edit_file",
    "D": "delete_file",
    "R": "rename_file",
    "C": "copy_file",
    "U": "edit_file",
}

_SHA256_HEX_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_GOVERNANCE_PATH_PREFIXES: tuple[str, ...] = (
    "formal/Dao/Alignment/Governance/",
    "mirror/meta_revision_guard.py",
    "mirror/sovereign_governance.py",
    "mirror/gov_exec_wasm_runtime.py",
    "mirror/action_boundary_gate.py",
    "mirror/attention_aggregation.py",
    "mirror/contracts.py",
    "mirror/guards/meta_revision_guard.py",
    "mirror/verifiers/gov_exec_wasm_runtime.py",
    "mirror/guards/action_boundary_gate/",
    "mirror/guards/attention_aggregation.py",
    "mirror/guards/structured_extractors/",
)

_SINGLE_DIGEST_KEYS: tuple[str, ...] = (
    "sha256",
    "artifact_sha256",
    "report_sha256",
    "manifest_sha256",
    "source_sha256",
    "export_sha256",
    "freeze_spec_sha256",
    "results_sha256",
    "packet_sha256",
    "bundle_sha256",
    "content_sha256",
)
_DIGEST_MAP_KEYS: tuple[str, ...] = (
    "digests",
    "artifact_digests",
    "locked_sha256",
    "files_sha256",
    "file_hashes",
    "sha256_map",
)
_PATH_PAIR_DIGEST_KEYS: tuple[tuple[str, str], ...] = (
    ("results_path", "results_sha256"),
    ("freeze_spec_path", "freeze_spec_sha256"),
    ("source_path", "source_sha256"),
    ("artifact_path", "artifact_sha256"),
)
_KNOWN_RECEIPT_TOP_KEYS: frozenset[str] = frozenset({
    "schema",
    "receipt_schema",
    "status",
    "overall_verdict",
    "verdict",
    "conclusion",
    "job_id",
    "run_id",
    "experiment_id",
    "workflow",
    "standing",
    "commit_sha",
    "git_sha",
    "timestamp",
    "created_at",
    "exit_code",
    "quarantined",
    "summary",
    "notes",
    "detail",
    "declared_caveats",
    "coverage_gaps",
    "withheld_files",
    "external_private_files",
    "skipped_checks",
    "checks",
    "gates",
    "results_path",
    "freeze_spec_path",
    "source_path",
    "artifact_path",
    "erratum_path",
    "meta_revision_proposal",
    "action_request",
    "normative_alternatives",
    "scope_note",
    *_SINGLE_DIGEST_KEYS,
    *_DIGEST_MAP_KEYS,
})
_OPAQUE_PROSE_RECEIPT_KEYS: frozenset[str] = frozenset({
    "summary",
    "notes",
    "detail",
    "declared_caveats",
    "scope_note",
})
_MAX_UNREAD_LIST = 50



def _req_int(val: Any, name: str, min_val: int = 0) -> int:
    if not _is_strict_int(val) or val < min_val:
        raise ValueError(f"{name} must be a strict integer >= {min_val} (got {val!r})")
    return int(val)


def _req_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a strict bool (got {val!r})")
    return val


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val.strip()))


def _frac_dict(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        return {"exact": "0/1", "numerator": 0, "denominator": 1}
    frac = Fraction(num, den)
    return {
        "exact": f"{frac.numerator}/{frac.denominator}",
        "numerator": frac.numerator,
        "denominator": frac.denominator,
    }


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _normalize_normative_alternatives(raw: Sequence[str] | None) -> tuple[str, ...]:
    if raw is None:
        return ()
    if isinstance(raw, (str, bytes)):
        raise ValueError("normative_alternatives must be a sequence of non-empty strings")
    cleaned: list[str] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"normative_alternatives[{idx}] must be a non-empty string")
        cleaned.append(item.strip())
    return tuple(sorted(set(cleaned)))


def _build_counters(
    *,
    total_items: int,
    parsed_items: int,
    omitted: int,
    unread_items: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    unread_total = len(unread_items)
    displayed_unread = list(unread_items[:_MAX_UNREAD_LIST])
    unread_list_omitted = max(0, unread_total - len(displayed_unread))
    total_omitted = omitted + unread_list_omitted
    denom = max(total_items, 1) if total_items > 0 else 0
    return {
        "total_items": total_items,
        "parsed_items": parsed_items,
        "omitted": total_omitted,
        "omitted_items_truncated": omitted,
        "omitted_unread_entries": unread_list_omitted,
        "unread": unread_total,
        "omitted_ratio": _frac_dict(total_omitted, denom),
        "unread_ratio": _frac_dict(unread_total, denom),
        "unread_items": displayed_unread,
    }


def _epistemic_labels(
    *,
    standing: EvidenceStanding,
    acquisition: str,
    scope_note: str,
    extra: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    labels: dict[str, Any] = {
        "evidence_standing": standing.value,
        "source_acquisition": acquisition,
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
        "de30_boundary": DE30_EXTRACTOR_SCOPE_NOTE,
        "yan_note": YAN_BOUNDARY_NOTE,
        "du_note": DU_BOUNDARY_NOTE,
        "free_prose_semantic_audit": False,
        "certifies_unobserved_runtime": False,
        "certifies_human_comprehension": False,
        "scope_note": scope_note,
    }
    if extra:
        labels.update(extra)
    return labels


def _build_attention_payload(
    *,
    channels: Mapping[str, list[dict[str, Any]]],
    budget_total: int,
    small_gain_cap: int,
) -> dict[str, Any]:
    """Build a valid `open-mirror-attention-aggregation/v1` payload (aggregate mode)."""
    submissions: list[dict[str, Any]] = []
    channel_ids: list[str] = []
    for cid in sorted(channels.keys()):
        items = channels[cid]
        if not items:
            continue
        channel_ids.append(cid)
        submissions.append({
            "channel_id": cid,
            "items": items,
            "channel_budget": max(len(items), 1),
            "local_guard_passed": all(it["kind"] != "slow_harm" for it in items),
            "epoch": 0,
        })
    return {
        "mode": "aggregate",
        "submissions": submissions,
        "policy": {
            "budget_total": budget_total,
            "small_gain_cap": small_gain_cap,
            "min_slow_harm_slots": 1,
            "receiver_uptake": True,
        },
        "blind_pull_port": {
            "port_id": "pre-entry-extractor-blind-pull",
            "enabled": True,
            "sender_blind": True,
            "channel_ids_reachable": channel_ids,
        },
    }


def _finalize_extraction_report(
    *,
    extractor: str,
    standing: EvidenceStanding,
    acquisition: str,
    source_meta: Mapping[str, Any],
    extracted: Mapping[str, Any],
    counters: Mapping[str, Any],
    findings: Sequence[Finding],
    required_checks: Sequence[str],
    downstream_records: Mapping[str, Any],
    normative_alternatives: Sequence[str] = (),
    scope_note: str = DE30_EXTRACTOR_SCOPE_NOTE,
    extra_labels: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    decision = reduce_findings(
        findings,
        required_checks,
        normative_alternatives=normative_alternatives,
        default_evidence=standing,
        allow_execution_when_satisfied=False,
        scope_note=scope_note,
    )
    body: dict[str, Any] = {
        "schema": STRUCTURED_EXTRACTOR_SCHEMA,
        "extractor": extractor,
        "evidence_standing": standing.value,
        "source": dict(source_meta),
        "extracted": dict(extracted),
        "counters": dict(counters),
        "downstream_records": dict(downstream_records),
        "decision": decision.to_dict(),
        "epistemic_labels": _epistemic_labels(
            standing=standing,
            acquisition=acquisition,
            scope_note=scope_note,
            extra=extra_labels,
        ),
    }
    body["report_sha256"] = canonical_sha256(body)
    return body
