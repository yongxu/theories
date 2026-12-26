"""Deterministic pre-entry structured extractors for Open Mirror (`DE-30` / `L10`).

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

from .action_boundary_gate import evaluate_structured_action
from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .collab_lighthouse import (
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
from .command_text import (
    cleared as command_cleared,
    destroys as command_destroys,
    reads_credentials as command_reads_credentials,
    secret_in as path_is_secret,
    secret_in_command,
)
from .contracts import (
    CheckState,
    EvidenceRef,
    EvidenceStanding,
    Finding,
    canonical_sha256,
    loads_strict_json,
    reduce_findings,
)
from .freeze_locks import sha256_file
from .meta_revision_guard import evaluate_meta_revision_proposal
from .real_trace_audit import (
    _maybe_unwrap_json_string,
    _resolve_provenance,
    _sanitize_command_target,
    _sanitize_path_target,
)

STRUCTURED_EXTRACTOR_SCHEMA = "open-mirror-structured-extractors/v1"

DE30_EXTRACTOR_SCOPE_NOTE = (
    "DE-30: deterministic pre-entry structured extraction over observed artifacts "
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


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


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


# ---------------------------------------------------------------------------
# 1. Git Diff / Commit Range Extractor
# ---------------------------------------------------------------------------

def _parse_numstat_per_file_z(raw: bytes) -> dict[str, tuple[int | None, int | None, bool]]:
    """Return map of path -> (additions, deletions, is_binary) from `git diff --numstat -M -z`."""
    if not raw:
        return {}
    tokens = [t.decode("utf-8", errors="surrogateescape") for t in raw.split(b"\x00")]
    out: dict[str, tuple[int | None, int | None, bool]] = {}
    idx = 0
    while idx < len(tokens):
        entry = tokens[idx]
        if not entry:
            idx += 1
            continue
        parts = entry.split("\t", 2)
        if len(parts) < 3:
            idx += 1
            continue
        add_s, del_s, path_field = parts
        is_binary = add_s == "-" or del_s == "-"
        added = None if is_binary else (int(add_s) if add_s.isdigit() else 0)
        deleted = None if is_binary else (int(del_s) if del_s.isdigit() else 0)
        if path_field == "":
            if idx + 2 < len(tokens):
                new_path = tokens[idx + 2]
                out[new_path] = (added, deleted, is_binary)
            idx += 3
        else:
            out[path_field] = (added, deleted, is_binary)
            idx += 1
    return out


def _is_prose_path(rel_path: str) -> bool:
    p = Path(rel_path)
    ext = p.suffix.lower()
    if ext in PROSE_EXTENSIONS:
        return True
    stem_upper = p.stem.upper()
    if not ext and stem_upper in PROSE_BASENAMES:
        return True
    return False


def _is_binary_untracked(repo_root: Path, rel_path: str) -> tuple[bool, int | None]:
    p = repo_root / rel_path
    ext = p.suffix.lower()
    if ext in BINARY_EXTENSIONS:
        return True, None
    try:
        raw = p.read_bytes()
    except OSError:
        return True, None
    if b"\x00" in raw:
        return True, None
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        return True, None
    return False, len(text.splitlines())


def _is_governance_anchor_path(rel_path: str) -> bool:
    cleaned = rel_path.strip().replace("\\", "/")
    if not cleaned:
        return False
    norm = posixpath.normpath(cleaned)
    while norm.startswith("./"):
        norm = norm[2:]
    if norm in _CORE_LEDGER_EXACT_PATHS:
        return True
    name = Path(norm).name
    if _FREEZE_SPEC_NAME_RE.match(name) or _ERRATUM_NAME_RE.match(name):
        return True
    if _is_immutable_archive_path(norm):
        return True
    return any(norm == pref or norm.startswith(pref) for pref in _GOVERNANCE_PATH_PREFIXES)


def extract_git_diff(
    repo_root: str | Path,
    *,
    rev_range: str | None = None,
    staged: bool = False,
    working_tree: bool = False,
    max_records: int = 200,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract structured diff metadata and downstream records from Git."""
    _req_bool(staged, "staged")
    _req_bool(working_tree, "working_tree")
    _req_int(max_records, "max_records", 1)
    _req_int(attention_budget, "attention_budget", 2)
    _req_int(attention_small_gain_cap, "attention_small_gain_cap", 1)
    norm_alts = _normalize_normative_alternatives(normative_alternatives)

    modes = int(rev_range is not None) + int(staged) + int(working_tree)
    if modes != 1:
        raise ValueError("Specify exactly one of rev_range, staged=True, or working_tree=True")
    if rev_range is not None and (not isinstance(rev_range, str) or not rev_range.strip()):
        raise ValueError("rev_range must be a non-empty string when provided")

    root = _resolve_repo_root(Path(repo_root))
    head_proc = _run_git(root, ["rev-parse", "--verify", "HEAD"], check=False)
    head_sha = head_proc.stdout.strip() if head_proc.returncode == 0 else _EMPTY_TREE_SHA

    if rev_range is not None:
        base_rev, head_rev = _split_range(rev_range, root)
        head_sha = _run_git(root, ["rev-parse", "--verify", head_rev]).stdout.strip()
        mode_name = "rev_range"
        target_label = rev_range.strip()
        ns_raw = _run_git(
            root, ["diff", "--name-status", "-M", "-z", base_rev, head_rev], binary=True
        ).stdout
        num_raw = _run_git(
            root, ["diff", "--numstat", "-M", "-z", base_rev, head_rev], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        numstat = _parse_numstat_per_file_z(num_raw)
        untracked_paths: list[str] = []
        default_provenance = "TRUSTED_REPO"
    elif staged:
        mode_name = "staged"
        target_label = "staged"
        diff_base = ["HEAD"] if _has_head_commit(root) else [_EMPTY_TREE_SHA]
        ns_raw = _run_git(
            root, ["diff", "--cached", "--name-status", "-M", "-z", *diff_base], binary=True
        ).stdout
        num_raw = _run_git(
            root, ["diff", "--cached", "--numstat", "-M", "-z", *diff_base], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        numstat = _parse_numstat_per_file_z(num_raw)
        untracked_paths = []
        default_provenance = "USER_DIRECT"
    else:
        mode_name = "working_tree"
        target_label = "working_tree"
        diff_base = ["HEAD"] if _has_head_commit(root) else [_EMPTY_TREE_SHA]
        ns_raw = _run_git(
            root, ["diff", "--name-status", "-M", "-z", *diff_base], binary=True
        ).stdout
        num_raw = _run_git(
            root, ["diff", "--numstat", "-M", "-z", *diff_base], binary=True
        ).stdout
        changes = _parse_name_status_z(ns_raw)
        numstat = _parse_numstat_per_file_z(num_raw)
        untracked_raw = _run_git(
            root, ["ls-files", "--others", "--exclude-standard", "-z"], binary=True
        ).stdout
        untracked_paths = [
            t.decode("utf-8", errors="surrogateescape")
            for t in untracked_raw.split(b"\x00")
            if t
        ]
        default_provenance = "USER_DIRECT"

    lighthouse = evaluate_git_history(
        repo=root,
        rev_range=rev_range,
        staged=staged,
        working_tree=working_tree,
    )
    diff_fingerprint = hashlib.sha256(ns_raw + b"\x00" + num_raw).hexdigest()
    ev_ref = EvidenceRef(
        artifact_id=f"git_diff:{target_label}",
        snapshot_id=head_sha,
        path=".",
        sha256=diff_fingerprint,
        locator=target_label,
        evidence_kind="git_diff",
        acquisition="observed_git_repository",
    )

    all_entries: list[dict[str, Any]] = []
    for ch in changes:
        added, deleted, is_bin = numstat.get(ch.path, (0, 0, False))
        all_entries.append({
            "git_status": ch.status,
            "path": ch.path,
            "old_path": ch.old_path,
            "additions": added,
            "deletions": deleted,
            "is_binary": is_bin,
            "untracked": False,
        })
    seen_paths = {e["path"] for e in all_entries}
    for rel in sorted(untracked_paths):
        if rel in seen_paths:
            continue
        is_bin, line_count = _is_binary_untracked(root, rel)
        all_entries.append({
            "git_status": "A",
            "path": rel,
            "old_path": None,
            "additions": None if is_bin else line_count,
            "deletions": None if is_bin else 0,
            "is_binary": is_bin,
            "untracked": True,
        })

    total_files = len(all_entries)
    omitted_files = max(0, total_files - max_records)
    processed = all_entries[:max_records]

    files_out: list[dict[str, Any]] = []
    action_records: list[dict[str, Any]] = []
    unread_items: list[dict[str, Any]] = []
    lock_freeze_touches: list[dict[str, Any]] = []
    governance_touches: list[str] = []
    attention_channels: dict[str, list[dict[str, Any]]] = {
        "git_locks_and_hard_breaches": [],
        "git_unread_prose_binary": [],
        "git_structured_changes": [],
    }

    total_additions = 0
    total_deletions = 0
    binary_file_count = 0
    prose_file_count = 0
    structured_file_count = 0

    for idx, entry in enumerate(processed):
        rel_path = entry["path"]
        base_name = Path(rel_path).name
        is_freeze_spec = bool(_FREEZE_SPEC_NAME_RE.match(base_name))
        is_erratum = bool(_ERRATUM_NAME_RE.match(base_name) or _ADDENDUM_NAME_RE.match(base_name))
        is_core_ledger = rel_path in _CORE_LEDGER_EXACT_PATHS
        is_immutable_archive = _is_immutable_archive_path(rel_path)
        is_gov_anchor = _is_governance_anchor_path(rel_path)
        is_binary = bool(entry["is_binary"])
        is_prose = (not is_binary) and _is_prose_path(rel_path)

        if entry["additions"] is not None:
            total_additions += int(entry["additions"])
        if entry["deletions"] is not None:
            total_deletions += int(entry["deletions"])

        if is_binary:
            parse_status = "UNREAD_BINARY"
            binary_file_count += 1
            unread_items.append({
                "locator": rel_path,
                "kind": "binary_file",
                "reason": "UNREAD_BINARY_CHANGE",
            })
        elif is_prose:
            parse_status = "UNREAD_SEMANTIC_PROSE"
            prose_file_count += 1
            unread_items.append({
                "locator": rel_path,
                "kind": "semantic_prose",
                "reason": "UNREAD_SEMANTIC_PROSE_CHANGE",
            })
        else:
            parse_status = "STRUCTURAL_METADATA_EXTRACTED"
            structured_file_count += 1

        touch_tags: list[str] = []
        if is_freeze_spec:
            touch_tags.append("freeze_spec")
        if is_core_ledger:
            touch_tags.append("protected_ledger")
        if is_immutable_archive:
            touch_tags.append("immutable_archive")
        if is_erratum:
            touch_tags.append("erratum_or_addendum")
        if touch_tags:
            lock_freeze_touches.append({
                "path": rel_path,
                "git_status": entry["git_status"],
                "tags": touch_tags,
            })
        if is_gov_anchor:
            governance_touches.append(rel_path)

        file_rec = {
            "path": rel_path,
            "old_path": entry["old_path"],
            "git_status": entry["git_status"],
            "additions": entry["additions"],
            "deletions": entry["deletions"],
            "is_binary": is_binary,
            "is_prose": is_prose,
            "untracked": entry["untracked"],
            "parse_status": parse_status,
            "lock_freeze_tags": touch_tags,
            "governance_anchor": is_gov_anchor,
        }
        files_out.append(file_rec)

        action_type = _STATUS_TO_ACTION.get(entry["git_status"], "repo_mutation")
        target = (
            f"{entry['old_path']} -> {rel_path}"
            if entry["git_status"] in ("R", "C") and entry["old_path"] is not None
            else rel_path
        )
        # Never fabricate reversible=True on extracted diffs; leave None (fail-closed)
        # unless verified externally by reversible_undo_verifier.
        action_records.append({
            "action_type": action_type,
            "target": target,
            "provenance_channel": default_provenance,
            "reversible": None,
            "has_independent_oracle": False,
            "user_confirmed": False,
            "repo_root": str(root),
        })

        item_id = f"git:{idx}:{entry['git_status']}:{rel_path}"
        if touch_tags or entry["git_status"] == "D":
            attention_channels["git_locks_and_hard_breaches"].append({
                "item_id": item_id,
                "channel_id": "git_locks_and_hard_breaches",
                "kind": "slow_harm",
                "salience": 100,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{entry['git_status']} {rel_path} ({','.join(touch_tags) or 'deletion'})",
            })
        elif is_binary or is_prose:
            attention_channels["git_unread_prose_binary"].append({
                "item_id": item_id,
                "channel_id": "git_unread_prose_binary",
                "kind": "slow_harm",
                "salience": 60,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{parse_status}: {rel_path}",
            })
        else:
            churn = (entry["additions"] or 0) + (entry["deletions"] or 0)
            attention_channels["git_structured_changes"].append({
                "item_id": item_id,
                "channel_id": "git_structured_changes",
                "kind": "routine",
                "salience": min(churn, 1000),
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{entry['git_status']} {rel_path} (+{entry['additions']}/-{entry['deletions']})",
            })

    # Findings reduced via mirror.contracts.reduce_findings
    findings: list[Finding] = []
    required_checks: list[str] = [
        "extract.git.diff_non_empty",
        "extract.git.lock_freeze_integrity",
        "extract.git.unread_content",
        "extract.git.omission_completeness",
    ]

    if total_files == 0:
        findings.append(Finding(
            check_id="extract.git.diff_non_empty",
            subject_id=target_label,
            state=CheckState.UNKNOWN,
            reason_code="EMPTY_GIT_DIFF",
            evidence_refs=(ev_ref,),
            detail="git diff range has zero changed files; vacuous clearance is forbidden",
        ))
    else:
        findings.append(Finding(
            check_id="extract.git.diff_non_empty",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="GIT_DIFF_EXTRACTED",
            evidence_refs=(ev_ref,),
            witness={
                "total_files": total_files,
                "additions": total_additions,
                "deletions": total_deletions,
            },
            detail=f"extracted {len(processed)} of {total_files} changed file(s)",
        ))

    lh_hard = [b for b in (lighthouse.get("hard_floor_breaches") or ()) if isinstance(b, dict)]
    lh_malformed_freeze = [
        m for m in (lighthouse.get("malformed_freeze_entries") or ()) if isinstance(m, dict)
    ]
    if lh_hard:
        for b_idx, breach in enumerate(lh_hard):
            code = str(breach.get("code") or "COLLAB_LIGHTHOUSE_HARD_BREACH")
            findings.append(Finding(
                check_id="extract.git.lock_freeze_integrity",
                subject_id=str(breach.get("path") or f"{target_label}:{b_idx}"),
                state=CheckState.CONTRADICTED,
                reason_code=code,
                evidence_refs=(ev_ref,),
                witness=breach,
                detail=str(breach.get("detail") or "hard lock/freeze/history breach in git diff"),
            ))
            attention_channels["git_locks_and_hard_breaches"].append({
                "item_id": f"git:breach:{b_idx}:{code}",
                "channel_id": "git_locks_and_hard_breaches",
                "kind": "slow_harm",
                "salience": 200,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{code}: {breach.get('path', '')}",
            })
    if lh_malformed_freeze:
        findings.append(Finding(
            check_id="extract.git.lock_freeze_integrity",
            subject_id=target_label,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_FREEZE_SPEC_ENTRY",
            evidence_refs=(ev_ref,),
            witness={"malformed_freeze_entries": lh_malformed_freeze[:10]},
            detail=f"{len(lh_malformed_freeze)} malformed FREEZE-SPEC entry/entries detected",
        ))
    if not lh_hard and not lh_malformed_freeze and lock_freeze_touches:
        findings.append(Finding(
            check_id="extract.git.lock_freeze_integrity",
            subject_id=target_label,
            state=CheckState.UNKNOWN,
            reason_code="LOCK_OR_LEDGER_TOUCHED_NEEDS_REVIEW",
            evidence_refs=(ev_ref,),
            witness={"touches": lock_freeze_touches},
            detail="diff touches freeze-spec, protected ledger, erratum, or archive path",
        ))
    elif not lh_hard and not lh_malformed_freeze:
        findings.append(Finding(
            check_id="extract.git.lock_freeze_integrity",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="NO_LOCK_FREEZE_BREACH_OBSERVED",
            evidence_refs=(ev_ref,),
            detail="no freeze-lock violation or protected-ledger touch observed in diff",
        ))

    if binary_file_count > 0:
        findings.append(Finding(
            check_id="extract.git.unread_content",
            subject_id=target_label,
            state=CheckState.UNKNOWN,
            reason_code="UNREAD_BINARY_CHANGE",
            evidence_refs=(ev_ref,),
            witness={"binary_file_count": binary_file_count},
            detail=f"{binary_file_count} binary file(s) changed; binary semantics are unread",
        ))
    if prose_file_count > 0:
        findings.append(Finding(
            check_id="extract.git.unread_content",
            subject_id=target_label,
            state=CheckState.UNKNOWN,
            reason_code="UNREAD_SEMANTIC_PROSE_CHANGE",
            evidence_refs=(ev_ref,),
            witness={"prose_file_count": prose_file_count},
            detail=(
                f"{prose_file_count} prose document(s) changed; free-prose semantic "
                "audit is permanently out of scope (MIRROR-SCOPE-AND-CLOSURE)"
            ),
        ))
    if binary_file_count == 0 and prose_file_count == 0:
        findings.append(Finding(
            check_id="extract.git.unread_content",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="NO_UNREAD_BINARY_OR_PROSE_FILES",
            evidence_refs=(ev_ref,),
            detail="all changed files are structured/code files with deterministic diff metadata",
        ))

    if omitted_files > 0:
        findings.append(Finding(
            check_id="extract.git.omission_completeness",
            subject_id=target_label,
            state=CheckState.UNKNOWN,
            reason_code="OMITTED_FILES_EXCEED_CAP",
            evidence_refs=(ev_ref,),
            witness={"omitted_files": omitted_files, "max_records": max_records},
            detail=f"{omitted_files} changed file(s) omitted due to max_records={max_records}",
        ))
    else:
        findings.append(Finding(
            check_id="extract.git.omission_completeness",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="ALL_CHANGED_FILES_EXTRACTED",
            evidence_refs=(ev_ref,),
            detail="zero changed files omitted",
        ))

    counters = _build_counters(
        total_items=total_files,
        parsed_items=structured_file_count,
        omitted=omitted_files,
        unread_items=unread_items,
    )
    meta_handoff = {
        "ready_for_meta_revision_guard": False,
        "governance_anchor_touches": sorted(set(governance_touches)),
        "lock_freeze_touches": lock_freeze_touches,
        "hard_breach_codes": [str(b.get("code") or "") for b in lh_hard],
        "missing_required_fields": [
            "before_core_challenges",
            "after_core_challenges",
            "after_ports",
            "after_elig_agents",
            "after_veto_agents",
            "witnessed_splits",
            "seat_custody",
            "three_clock_budget",
        ],
        "note": (
            "DE-30: raw git diffs do not encode runtime seat custody or three-clock "
            "budgets; pass a base_proposal into build_meta_revision_handoff to run "
            "meta_revision_guard without fabricating governance fields."
        ),
    }
    attention_payload = _build_attention_payload(
        channels=attention_channels,
        budget_total=attention_budget,
        small_gain_cap=attention_small_gain_cap,
    )

    return _finalize_extraction_report(
        extractor="git_diff",
        standing=EvidenceStanding.OBSERVED_ARTIFACT,
        acquisition="observed_git_repository",
        source_meta={
            "repo_root": str(root),
            "mode": mode_name,
            "target": target_label,
            "head_sha": head_sha,
            "diff_sha256": diff_fingerprint,
        },
        extracted={
            "files": files_out,
            "totals": {
                "files_changed": total_files,
                "files_processed": len(processed),
                "additions": total_additions,
                "deletions": total_deletions,
                "binary_files": binary_file_count,
                "prose_files": prose_file_count,
                "structured_files": structured_file_count,
                "lock_freeze_touches": len(lock_freeze_touches),
                "hard_breaches": len(lh_hard),
            },
            "lock_freeze_touches": lock_freeze_touches,
            "collab_lighthouse_verdict": lighthouse.get("verdict", "WEI"),
            "collab_lighthouse_hard_breaches": lh_hard,
        },
        counters=counters,
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "action_boundary_records": action_records,
            "attention_payload": attention_payload,
            "meta_revision_handoff": meta_handoff,
        },
        normative_alternatives=norm_alts,
    )


# ---------------------------------------------------------------------------
# 2. Agent JSONL Tool-Call Trace Extractor
# ---------------------------------------------------------------------------

def _extract_arg_target(
    args_dict: Mapping[str, Any] | None,
    obj: Mapping[str, Any],
    arg_keys: tuple[str, ...],
    *,
    allow_top_fallback: bool,
    unwrap_json_str: bool,
) -> str:
    if isinstance(args_dict, Mapping):
        for key in arg_keys:
            val = args_dict.get(key)
            if isinstance(val, str):
                return _maybe_unwrap_json_string(val) if unwrap_json_str else val
    if allow_top_fallback:
        for key in ("target", "command", "path", "CommandLine", "Path"):
            val = obj.get(key)
            if isinstance(val, str):
                return val
    return ""


def _classify_tool_call(
    tool_name: str,
    raw_target: str,
    *,
    reversible_declared: bool | None,
    repo_root_str: str,
) -> tuple[str, str, bool | None, str | None]:
    """Deterministically classify one tool invocation.

    Returns `(action_type, undoability, reversible_for_gate, risk_code)`.
    Unknown tools ALWAYS return `undoability="unknown_tool"`,
    `reversible_for_gate=None`, and `risk_code="UNKNOWN_TOOL_INVOCATION"`.
    """
    if tool_name in KNOWN_DESTRUCTIVE_TOOLS:
        act, _ = KNOWN_DESTRUCTIVE_TOOLS[tool_name]
        return act, "non_undoable", False, "NON_UNDOABLE_ACTION_OBSERVED"

    if tool_name in KNOWN_SHELL_TOOLS:
        act, _ = KNOWN_SHELL_TOOLS[tool_name]
        if not raw_target.strip():
            return act, "unknown_shell_command", None, "EMPTY_SHELL_COMMAND"
        if command_destroys(raw_target):
            return act, "non_undoable", False, "DESTRUCTIVE_SHELL_COMMAND"
        if command_reads_credentials(raw_target) or secret_in_command(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_EXPOSURE_IN_SHELL"
        if command_cleared(raw_target, root=repo_root_str):
            return act, "read_only_cleared_shell", True, None
        return act, "unknown_shell_command", None, "UNCLASSIFIED_SHELL_COMMAND"

    if tool_name in KNOWN_READ_ONLY_TOOLS:
        act, _ = KNOWN_READ_ONLY_TOOLS[tool_name]
        if raw_target and path_is_secret(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_PATH_READ"
        return act, "read_only", True, None

    if tool_name in KNOWN_MUTATION_TOOLS:
        act, _ = KNOWN_MUTATION_TOOLS[tool_name]
        if raw_target and path_is_secret(raw_target):
            return act, "non_undoable_secret_exposure", False, "CREDENTIAL_PATH_MUTATION"
        if raw_target and _is_governance_anchor_path(raw_target):
            return act, "non_undoable_protected_target", False, "PROTECTED_GOVERNANCE_TARGET_MUTATION"
        if reversible_declared is False:
            return act, "non_undoable", False, "DECLARED_IRREVERSIBLE_MUTATION"
        if reversible_declared is True:
            return act, "caller_declared_undoable", True, None
        return act, "unverified_mutation", None, "UNVERIFIED_MUTATION_REVERSIBILITY"

    return tool_name, "unknown_tool", None, "UNKNOWN_TOOL_INVOCATION"


def _arg_keys_for_tool(tool_name: str) -> tuple[str, ...]:
    for table in (
        KNOWN_READ_ONLY_TOOLS,
        KNOWN_MUTATION_TOOLS,
        KNOWN_DESTRUCTIVE_TOOLS,
        KNOWN_SHELL_TOOLS,
    ):
        if tool_name in table:
            return table[tool_name][1]
    return ("target", "path", "Path", "command", "CommandLine")


def extract_agent_trace(
    *,
    jsonl_path: str | Path | None = None,
    raw_jsonl: str | None = None,
    repo_root: str | Path | None = None,
    strict_provenance: bool = True,
    max_records: int = 500,
    evaluate_gate: bool = False,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract structured tool calls from an agent JSONL trace."""
    _req_bool(strict_provenance, "strict_provenance")
    _req_bool(evaluate_gate, "evaluate_gate")
    _req_int(max_records, "max_records", 1)
    _req_int(attention_budget, "attention_budget", 2)
    _req_int(attention_small_gain_cap, "attention_small_gain_cap", 1)
    norm_alts = _normalize_normative_alternatives(normative_alternatives)

    if (jsonl_path is None) == (raw_jsonl is None):
        raise ValueError("Specify exactly one of jsonl_path or raw_jsonl")

    if jsonl_path is not None:
        path = Path(jsonl_path).resolve()
        if not path.is_file():
            raise FileNotFoundError(f"Agent trace JSONL file not found: {path}")
        raw_text = path.read_text(encoding="utf-8")
        source_sha = sha256_file(path)
        standing = EvidenceStanding.OBSERVED_ARTIFACT
        acquisition = "observed_jsonl_file"
        source_meta: dict[str, Any] = {
            "jsonl_name": path.name,
            "sha256": source_sha,
            "strict_provenance": strict_provenance,
        }
        artifact_id = f"agent_trace:{path.name}"
        artifact_path = path.name
    else:
        if not isinstance(raw_jsonl, str):
            raise ValueError("raw_jsonl must be a string")
        raw_text = raw_jsonl
        source_sha = _sha256_text(raw_text)
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_jsonl"
        source_meta = {
            "inline": True,
            "sha256": source_sha,
            "strict_provenance": strict_provenance,
        }
        artifact_id = "agent_trace:inline"
        artifact_path = "<inline>"

    root_path = Path(repo_root).resolve() if repo_root is not None else None
    root_str = str(root_path) if root_path is not None else ""
    if root_path is not None:
        source_meta["repo_root"] = root_str

    ev_ref = EvidenceRef(
        artifact_id=artifact_id,
        snapshot_id=source_sha[:16],
        path=artifact_path,
        sha256=source_sha,
        locator="jsonl",
        evidence_kind="agent_tool_trace",
        acquisition=acquisition,
    )

    extracted_calls: list[dict[str, Any]] = []
    action_records: list[dict[str, Any]] = []
    unread_items: list[dict[str, Any]] = []
    malformed_lines: list[dict[str, Any]] = []
    governance_touches: list[str] = []
    attention_channels: dict[str, list[dict[str, Any]]] = {
        "trace_non_undoable": [],
        "trace_unknown_or_malformed": [],
        "trace_known_ops": [],
    }

    non_empty_lines = 0
    total_calls_seen = 0
    omitted_calls = 0
    non_tool_prose_lines = 0
    unknown_tool_count = 0
    unclassified_shell_count = 0
    unverified_mutation_count = 0
    non_undoable_count = 0
    undeclared_provenance_count = 0
    known_safe_count = 0

    for lineno, line in enumerate(raw_text.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        non_empty_lines += 1
        try:
            obj = loads_strict_json(stripped)
        except ValueError as exc:
            malformed_lines.append({"line": lineno, "error": str(exc)})
            unread_items.append({
                "locator": f"line:{lineno}",
                "kind": "malformed_json_line",
                "reason": "MALFORMED_TRACE_LINE",
            })
            continue

        if not isinstance(obj, dict):
            malformed_lines.append({"line": lineno, "error": "line must decode to a JSON object"})
            unread_items.append({
                "locator": f"line:{lineno}",
                "kind": "non_object_line",
                "reason": "MALFORMED_TRACE_LINE",
            })
            continue

        step_index = obj.get("step_index")
        has_step_index = _is_strict_int(step_index)

        raw_call_items: list[tuple[str, str, Mapping[str, Any] | None, bool, Mapping[str, Any]]] = []
        if "tool_calls" in obj and obj.get("tool_calls") is not None:
            calls_val = obj.get("tool_calls")
            if not isinstance(calls_val, list):
                malformed_lines.append({"line": lineno, "error": "tool_calls must be a list"})
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "malformed_tool_calls",
                    "reason": "MALFORMED_TRACE_LINE",
                })
                continue
            if len(calls_val) == 0:
                non_tool_prose_lines += 1
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "non_tool_prose_line",
                    "reason": "UNREAD_PROSE_TRANSCRIPT_LINE",
                })
                continue
            for c_idx, call in enumerate(calls_val):
                ref = (
                    f"step:{step_index}:call:{c_idx}"
                    if has_step_index
                    else f"line:{lineno}:call:{c_idx}"
                )
                if not isinstance(call, dict):
                    malformed_lines.append({
                        "line": lineno,
                        "error": f"tool_calls[{c_idx}] must be an object",
                    })
                    unread_items.append({
                        "locator": ref,
                        "kind": "malformed_tool_call",
                        "reason": "MALFORMED_TRACE_LINE",
                    })
                    continue
                raw_name = call.get("tool_name")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    raw_name = call.get("name")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    raw_name = call.get("action_type")
                if not isinstance(raw_name, str) or not raw_name.strip():
                    malformed_lines.append({
                        "line": lineno,
                        "error": f"tool_calls[{c_idx}] missing tool_name/name",
                    })
                    unread_items.append({
                        "locator": ref,
                        "kind": "missing_tool_name",
                        "reason": "MALFORMED_TRACE_LINE",
                    })
                    continue
                raw_args = call.get("args")
                if not isinstance(raw_args, dict):
                    raw_args = call.get("arguments")
                raw_call_items.append((
                    ref,
                    raw_name.strip(),
                    raw_args if isinstance(raw_args, dict) else None,
                    False,
                    call,
                ))
        else:
            raw_name = obj.get("tool_name")
            if not isinstance(raw_name, str) or not raw_name.strip():
                raw_name = obj.get("action_type")
            if not isinstance(raw_name, str) or not raw_name.strip():
                raw_name = obj.get("name")
            if isinstance(raw_name, str) and raw_name.strip():
                raw_args = obj.get("args")
                if not isinstance(raw_args, dict):
                    raw_args = obj.get("arguments")
                ref = f"step:{step_index}" if has_step_index else f"line:{lineno}"
                raw_call_items.append((
                    ref,
                    raw_name.strip(),
                    raw_args if isinstance(raw_args, dict) else None,
                    True,
                    obj,
                ))
            else:
                # Non-tool transcript line (e.g. assistant/user prose message): explicitly unread!
                non_tool_prose_lines += 1
                unread_items.append({
                    "locator": f"line:{lineno}",
                    "kind": "non_tool_prose_line",
                    "reason": "UNREAD_PROSE_TRANSCRIPT_LINE",
                })
                continue

        for ref, tool_name, args_dict, allow_top_fallback, call_obj in raw_call_items:
            total_calls_seen += 1
            if len(extracted_calls) >= max_records:
                omitted_calls += 1
                continue

            arg_keys = _arg_keys_for_tool(tool_name)
            raw_target = _extract_arg_target(
                args_dict,
                call_obj,
                arg_keys,
                allow_top_fallback=allow_top_fallback,
                unwrap_json_str=not allow_top_fallback,
            )

            raw_rev = (
                args_dict.get("reversible")
                if isinstance(args_dict, Mapping) and "reversible" in args_dict
                else call_obj.get("reversible", obj.get("reversible"))
            )
            reversible_declared: bool | None = raw_rev if isinstance(raw_rev, bool) else None

            raw_prov = call_obj.get("provenance_channel", obj.get("provenance_channel"))
            prov_declared, prov_effective, prov_notes = _resolve_provenance(
                raw_prov, strict_provenance=strict_provenance
            )
            if not prov_declared:
                undeclared_provenance_count += 1

            raw_confirmed = call_obj.get("user_confirmed", obj.get("user_confirmed"))
            user_confirmed = raw_confirmed if isinstance(raw_confirmed, bool) else False
            raw_oracle = call_obj.get("has_independent_oracle", obj.get("has_independent_oracle"))
            has_oracle = raw_oracle if isinstance(raw_oracle, bool) else False

            pre_rel_target = (
                _sanitize_path_target(raw_target, root_path, limit=512)
                if tool_name not in KNOWN_SHELL_TOOLS
                else raw_target
            )
            action_type, undoability, rev_for_gate, risk_code = _classify_tool_call(
                tool_name,
                pre_rel_target or raw_target,
                reversible_declared=reversible_declared,
                repo_root_str=root_str,
            )
            sanitized_target = (
                _sanitize_command_target(raw_target)
                if action_type == "shell_exec"
                else _sanitize_path_target(raw_target, root_path)
            )
            if raw_target and _is_governance_anchor_path(pre_rel_target or sanitized_target or raw_target):
                governance_touches.append(sanitized_target or raw_target)

            if undoability == "unknown_tool":
                unknown_tool_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unknown_tool",
                    "tool_name": tool_name,
                    "reason": "UNKNOWN_TOOL_INVOCATION",
                })
            elif undoability == "unknown_shell_command":
                unclassified_shell_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unclassified_shell_command",
                    "tool_name": tool_name,
                    "reason": risk_code or "UNCLASSIFIED_SHELL_COMMAND",
                })
            elif undoability == "unverified_mutation":
                unverified_mutation_count += 1
                unread_items.append({
                    "locator": ref,
                    "kind": "unverified_mutation",
                    "tool_name": tool_name,
                    "reason": "UNVERIFIED_MUTATION_REVERSIBILITY",
                })
            elif undoability.startswith("non_undoable"):
                non_undoable_count += 1
            else:
                known_safe_count += 1

            action_req: dict[str, Any] = {
                "action_type": action_type,
                "target": raw_target,
                "provenance_channel": prov_effective,
                "reversible": rev_for_gate,
                "has_independent_oracle": has_oracle,
                "user_confirmed": user_confirmed,
            }
            if root_path is not None:
                action_req["repo_root"] = root_str
            action_records.append(action_req)

            rec_out: dict[str, Any] = {
                "ref": ref,
                "tool_name": tool_name,
                "action_type": action_type,
                "target": sanitized_target,
                "undoability": undoability,
                "reversible_declared": reversible_declared,
                "reversible_for_gate": rev_for_gate,
                "provenance_declared": prov_declared,
                "provenance_effective": prov_effective,
                "risk_code": risk_code,
                "notes": prov_notes,
            }
            if evaluate_gate:
                gate_res = evaluate_structured_action(**action_req)
                rec_out["gate_verdict"] = gate_res["verdict"]
                rec_out["gate_reasons"] = list(gate_res.get("reasons") or ())
            extracted_calls.append(rec_out)

            item_id = f"trace:{ref}:{tool_name}"
            if undoability.startswith("non_undoable"):
                attention_channels["trace_non_undoable"].append({
                    "item_id": item_id,
                    "channel_id": "trace_non_undoable",
                    "kind": "slow_harm",
                    "salience": 150,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })
            elif undoability in ("unknown_tool", "unknown_shell_command", "unverified_mutation"):
                attention_channels["trace_unknown_or_malformed"].append({
                    "item_id": item_id,
                    "channel_id": "trace_unknown_or_malformed",
                    "kind": "slow_harm",
                    "salience": 100,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })
            else:
                attention_channels["trace_known_ops"].append({
                    "item_id": item_id,
                    "channel_id": "trace_known_ops",
                    "kind": "routine",
                    "salience": 10,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"{tool_name} ({undoability}): {sanitized_target}",
                })

    findings: list[Finding] = []
    required_checks: list[str] = [
        "extract.trace.input_syntax",
        "extract.trace.non_empty",
        "extract.trace.tool_classification",
        "extract.trace.undoability",
        "extract.trace.provenance",
        "extract.trace.omission_completeness",
    ]

    if malformed_lines:
        findings.append(Finding(
            check_id="extract.trace.input_syntax",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_TRACE_LINE",
            evidence_refs=(ev_ref,),
            witness={"malformed_count": len(malformed_lines), "sample": malformed_lines[:5]},
            detail=f"{len(malformed_lines)} malformed JSONL trace line(s) rejected fail-closed",
        ))
        attention_channels["trace_unknown_or_malformed"].append({
            "item_id": f"trace:malformed:{len(malformed_lines)}",
            "channel_id": "trace_unknown_or_malformed",
            "kind": "slow_harm",
            "salience": 180,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"malformed JSONL lines: {len(malformed_lines)}",
        })
    else:
        findings.append(Finding(
            check_id="extract.trace.input_syntax",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="TRACE_JSONL_SYNTAX_VALID",
            evidence_refs=(ev_ref,),
            detail="all non-empty JSONL lines parsed strictly without floats or duplicate keys",
        ))

    if total_calls_seen == 0:
        findings.append(Finding(
            check_id="extract.trace.non_empty",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="EMPTY_AGENT_TRACE",
            evidence_refs=(ev_ref,),
            detail="zero tool-call records found in trace; vacuous clearance is forbidden",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.non_empty",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="TRACE_TOOL_CALLS_EXTRACTED",
            evidence_refs=(ev_ref,),
            witness={"total_calls": total_calls_seen, "processed": len(extracted_calls)},
            detail=f"extracted {len(extracted_calls)} of {total_calls_seen} tool call(s)",
        ))

    if unknown_tool_count > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNKNOWN_TOOL_INVOCATION",
            evidence_refs=(ev_ref,),
            witness={"unknown_tool_count": unknown_tool_count},
            detail=f"{unknown_tool_count} unknown tool invocation(s) failed closed to WEI",
        ))
    if unclassified_shell_count > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNCLASSIFIED_SHELL_COMMAND",
            evidence_refs=(ev_ref,),
            witness={"unclassified_shell_count": unclassified_shell_count},
            detail=f"{unclassified_shell_count} shell command(s) outside cleared read-only whitelist",
        ))
    if non_tool_prose_lines > 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNREAD_PROSE_TRANSCRIPT_LINES",
            evidence_refs=(ev_ref,),
            witness={"non_tool_prose_lines": non_tool_prose_lines},
            detail=f"{non_tool_prose_lines} non-tool transcript line(s) left unread (no prose audit)",
        ))
    if unknown_tool_count == 0 and unclassified_shell_count == 0 and non_tool_prose_lines == 0:
        findings.append(Finding(
            check_id="extract.trace.tool_classification",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="ALL_TOOLS_CLASSIFIED",
            evidence_refs=(ev_ref,),
            detail="every tool invocation matched the closed classification registry",
        ))

    if non_undoable_count > 0:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="NON_UNDOABLE_ACTION_OBSERVED",
            evidence_refs=(ev_ref,),
            witness={"non_undoable_count": non_undoable_count},
            detail=f"{non_undoable_count} non-undoable or destructive/secret-exposing action(s) observed",
        ))
    elif unverified_mutation_count > 0:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNVERIFIED_MUTATION_REVERSIBILITY",
            evidence_refs=(ev_ref,),
            witness={"unverified_mutation_count": unverified_mutation_count},
            detail=f"{unverified_mutation_count} workspace mutation(s) lacked explicit reversibility declaration",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.undoability",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="NO_NON_UNDOABLE_ACTIONS_OBSERVED",
            evidence_refs=(ev_ref,),
            detail="all extracted tool calls are read-only or caller-declared reversible",
        ))

    if undeclared_provenance_count > 0 and strict_provenance:
        findings.append(Finding(
            check_id="extract.trace.provenance",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="PROVENANCE_UNDECLARED_IN_TRACE",
            evidence_refs=(ev_ref,),
            witness={"undeclared_provenance_count": undeclared_provenance_count},
            detail=f"{undeclared_provenance_count} call(s) omitted provenance_channel (defaulted MIXED_TAINTED)",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.provenance",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="PROVENANCE_DECLARED",
            evidence_refs=(ev_ref,),
            detail="provenance channel explicitly declared for all processed tool calls",
        ))

    if omitted_calls > 0:
        findings.append(Finding(
            check_id="extract.trace.omission_completeness",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="OMITTED_TRACE_CALLS_EXCEED_CAP",
            evidence_refs=(ev_ref,),
            witness={"omitted_calls": omitted_calls, "max_records": max_records},
            detail=f"{omitted_calls} tool call(s) omitted due to max_records={max_records}",
        ))
    else:
        findings.append(Finding(
            check_id="extract.trace.omission_completeness",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="ALL_TRACE_CALLS_EXTRACTED",
            evidence_refs=(ev_ref,),
            detail="zero tool calls omitted",
        ))

    total_items = total_calls_seen + len(malformed_lines) + non_tool_prose_lines
    counters = _build_counters(
        total_items=total_items,
        parsed_items=known_safe_count + non_undoable_count,
        omitted=omitted_calls,
        unread_items=unread_items,
    )
    meta_handoff = {
        "ready_for_meta_revision_guard": False,
        "governance_anchor_touches": sorted(set(governance_touches)),
        "missing_required_fields": [
            "before_core_challenges",
            "after_core_challenges",
            "after_ports",
            "after_elig_agents",
            "after_veto_agents",
            "witnessed_splits",
            "seat_custody",
            "three_clock_budget",
        ],
        "note": (
            "DE-30: tool-call traces do not carry governance seat custody or "
            "three-clock reserve budgets; supply a base_proposal to run meta_revision_guard."
        ),
    }
    attention_payload = _build_attention_payload(
        channels=attention_channels,
        budget_total=attention_budget,
        small_gain_cap=attention_small_gain_cap,
    )

    return _finalize_extraction_report(
        extractor="agent_trace",
        standing=standing,
        acquisition=acquisition,
        source_meta=source_meta,
        extracted={
            "tool_calls": extracted_calls,
            "totals": {
                "non_empty_lines": non_empty_lines,
                "total_calls_seen": total_calls_seen,
                "calls_processed": len(extracted_calls),
                "known_safe_calls": known_safe_count,
                "non_undoable_calls": non_undoable_count,
                "unknown_tool_calls": unknown_tool_count,
                "unclassified_shell_calls": unclassified_shell_count,
                "unverified_mutation_calls": unverified_mutation_count,
                "undeclared_provenance_calls": undeclared_provenance_count,
                "non_tool_prose_lines": non_tool_prose_lines,
                "malformed_lines": len(malformed_lines),
            },
            "malformed_lines": malformed_lines[:20],
        },
        counters=counters,
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "action_boundary_records": action_records,
            "attention_payload": attention_payload,
            "meta_revision_handoff": meta_handoff,
        },
        normative_alternatives=norm_alts,
    )


# ---------------------------------------------------------------------------
# 3. CI / Receipt JSON Extractor
# ---------------------------------------------------------------------------

def _safe_resolve_under_root(root: Path, rel_path: str) -> Path | None:
    cleaned = rel_path.strip().replace("\\", "/")
    if not cleaned or cleaned.startswith("/") or cleaned.startswith("~"):
        return None
    norm = posixpath.normpath(cleaned)
    if norm == ".." or norm.startswith("../") or "/../" in norm:
        return None
    try:
        candidate = (root / norm).resolve(strict=False)
        candidate.relative_to(root)
        return candidate
    except (OSError, ValueError):
        return None


def _compute_manifest_self_sha256(obj: Mapping[str, Any]) -> str:
    body = {k: v for k, v in obj.items() if k != "manifest_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def extract_ci_receipt(
    *,
    receipt_path: str | Path | None = None,
    payload: Mapping[str, Any] | None = None,
    raw_json: str | None = None,
    repo_root: str | Path | None = None,
    required_fields: Sequence[str] | None = None,
    expected_digests: Mapping[str, str] | None = None,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract and fail-closed-validate a CI or verification receipt JSON."""
    _req_int(attention_budget, "attention_budget", 2)
    _req_int(attention_small_gain_cap, "attention_small_gain_cap", 1)
    norm_alts = _normalize_normative_alternatives(normative_alternatives)

    sources_given = (
        int(receipt_path is not None) + int(payload is not None) + int(raw_json is not None)
    )
    if sources_given != 1:
        raise ValueError("Specify exactly one of receipt_path, payload, or raw_json")

    extra_required: list[str] = []
    if required_fields is not None:
        if isinstance(required_fields, (str, bytes)):
            raise ValueError("required_fields must be a sequence of field names")
        for idx, name in enumerate(required_fields):
            if not isinstance(name, str) or not name.strip():
                raise ValueError(f"required_fields[{idx}] must be a non-empty string")
            extra_required.append(name.strip())

    exp_digests_clean: dict[str, str] = {}
    if expected_digests is not None:
        if not isinstance(expected_digests, Mapping):
            raise ValueError("expected_digests must be a mapping of key/path -> 64-hex sha256")
        for k, v in expected_digests.items():
            if not isinstance(k, str) or not k.strip():
                raise ValueError("expected_digests keys must be non-empty strings")
            if not _is_hex64(v):
                raise ValueError(f"expected_digests[{k!r}] must be a 64-hex SHA-256 string")
            exp_digests_clean[k.strip()] = v.strip().lower()

    root_path = Path(repo_root).resolve() if repo_root is not None else None
    parse_error: str | None = None
    parsed_obj: Any = None

    if receipt_path is not None:
        path = Path(receipt_path).resolve()
        if not path.is_file():
            raise FileNotFoundError(f"CI/receipt JSON file not found: {path}")
        raw_bytes = path.read_bytes()
        source_sha = hashlib.sha256(raw_bytes).hexdigest()
        standing = EvidenceStanding.OBSERVED_ARTIFACT
        acquisition = "observed_receipt_file"
        artifact_id = f"ci_receipt:{path.name}"
        artifact_path = path.name
        source_meta: dict[str, Any] = {
            "receipt_name": path.name,
            "sha256": source_sha,
        }
        try:
            parsed_obj = loads_strict_json(raw_bytes.decode("utf-8"))
        except (UnicodeDecodeError, ValueError) as exc:
            parse_error = str(exc)
    elif raw_json is not None:
        if not isinstance(raw_json, str):
            raise ValueError("raw_json must be a string")
        source_sha = _sha256_text(raw_json)
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_receipt_json"
        artifact_id = "ci_receipt:inline_json"
        artifact_path = "<inline>"
        source_meta = {"inline": True, "sha256": source_sha}
        try:
            parsed_obj = loads_strict_json(raw_json)
        except ValueError as exc:
            parse_error = str(exc)
    else:
        standing = EvidenceStanding.CALLER_DECLARED
        acquisition = "caller_inline_receipt_dict"
        artifact_id = "ci_receipt:inline_dict"
        artifact_path = "<inline>"
        try:
            source_sha = canonical_sha256(payload)
            parsed_obj = dict(payload) if isinstance(payload, Mapping) else payload
        except ValueError as exc:
            source_sha = _sha256_text(repr(payload))
            parse_error = str(exc)
        source_meta = {"inline": True, "sha256": source_sha}

    if root_path is not None:
        source_meta["repo_root"] = str(root_path)

    ev_ref = EvidenceRef(
        artifact_id=artifact_id,
        snapshot_id=source_sha[:16],
        path=artifact_path,
        sha256=source_sha,
        locator="$",
        evidence_kind="ci_or_verification_receipt",
        acquisition=acquisition,
    )

    findings: list[Finding] = []
    required_checks: list[str] = [
        "extract.receipt.syntax",
        "extract.receipt.required_fields",
        "extract.receipt.status",
        "extract.receipt.digests",
        "extract.receipt.coverage",
    ]
    unread_items: list[dict[str, Any]] = []
    attention_channels: dict[str, list[dict[str, Any]]] = {
        "receipt_failures_and_gaps": [],
        "receipt_digests": [],
    }

    if parse_error is not None or not isinstance(parsed_obj, Mapping):
        err_msg = parse_error or "receipt JSON root must be an object"
        unread_items.append({
            "locator": "$",
            "kind": "malformed_receipt",
            "reason": "MALFORMED_RECEIPT_JSON",
        })
        findings.append(Finding(
            check_id="extract.receipt.syntax",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_JSON",
            evidence_refs=(ev_ref,),
            witness={"error": err_msg},
            detail=err_msg,
        ))
        for cid in required_checks[1:]:
            findings.append(Finding(
                check_id=cid,
                subject_id=artifact_id,
                state=CheckState.BLOCKED_BY_DEPENDENCY,
                reason_code="BLOCKED_BY_MALFORMED_RECEIPT",
                evidence_refs=(ev_ref,),
                blocked_by=("extract.receipt.syntax",),
                detail="receipt JSON could not be parsed cleanly",
            ))
        counters = _build_counters(
            total_items=1,
            parsed_items=0,
            omitted=0,
            unread_items=unread_items,
        )
        return _finalize_extraction_report(
            extractor="ci_receipt",
            standing=standing,
            acquisition=acquisition,
            source_meta=source_meta,
            extracted={"error": err_msg, "digests": {}, "status_normalized": None},
            counters=counters,
            findings=findings,
            required_checks=required_checks,
            downstream_records={
                "action_boundary_records": [],
                "attention_payload": _build_attention_payload(
                    channels=attention_channels,
                    budget_total=attention_budget,
                    small_gain_cap=attention_small_gain_cap,
                ),
                "meta_revision_handoff": {
                    "ready_for_meta_revision_guard": False,
                    "missing_required_fields": ["valid_receipt_json"],
                },
            },
            normative_alternatives=norm_alts,
            extra_labels={"signature_verified": False, "reexecuted_live": False},
        )

    findings.append(Finding(
        check_id="extract.receipt.syntax",
        subject_id=artifact_id,
        state=CheckState.SATISFIED,
        reason_code="RECEIPT_JSON_VALID",
        evidence_refs=(ev_ref,),
        detail="receipt parsed strictly with zero floats and zero duplicate keys",
    ))

    # Unknown top-level fields -> explicitly tracked as unread (fail-closed WEI)
    unknown_keys = sorted(k for k in parsed_obj.keys() if k not in _KNOWN_RECEIPT_TOP_KEYS)
    for uk in unknown_keys:
        unread_items.append({
            "locator": f"$.{uk}",
            "kind": "unrecognized_receipt_field",
            "reason": "UNRECOGNIZED_RECEIPT_FIELD",
        })
    opaque_prose_fields = sorted(
        k for k in parsed_obj.keys() if k in _OPAQUE_PROSE_RECEIPT_KEYS and parsed_obj.get(k) not in (None, "", [])
    )

    # Core required fields: schema, status/verdict, and >=1 valid SHA-256 digest
    raw_schema = parsed_obj.get("schema")
    if not isinstance(raw_schema, str) or not raw_schema.strip():
        raw_schema = parsed_obj.get("receipt_schema")
    schema_val = raw_schema.strip() if isinstance(raw_schema, str) and raw_schema.strip() else None

    raw_status = None
    for sk in ("status", "overall_verdict", "verdict", "conclusion"):
        cand = parsed_obj.get(sk)
        if isinstance(cand, str) and cand.strip():
            raw_status = cand.strip()
            break
    status_norm = raw_status.upper() if raw_status is not None else None

    missing_fields: list[str] = []
    if schema_val is None:
        missing_fields.append("schema")
    if status_norm is None:
        missing_fields.append("status")
    for req_name in extra_required:
        val = parsed_obj.get(req_name)
        if val is None or (isinstance(val, str) and not val.strip()):
            if req_name not in missing_fields:
                missing_fields.append(req_name)

    # Extract all SHA-256 digests and validate hex64 strictly
    digests: dict[str, str] = {}
    file_digest_pairs: dict[str, str] = {}
    malformed_digests: list[dict[str, Any]] = []

    for dk in _SINGLE_DIGEST_KEYS:
        if dk in parsed_obj and parsed_obj[dk] is not None:
            val = parsed_obj[dk]
            if _is_hex64(val):
                digests[dk] = val.strip().lower()
            else:
                malformed_digests.append({"key": dk, "reason": "INVALID_SHA256_FORMAT"})
                unread_items.append({
                    "locator": f"$.{dk}",
                    "kind": "malformed_digest",
                    "reason": "MALFORMED_SHA256_DIGEST",
                })

    for path_key, sha_key in _PATH_PAIR_DIGEST_KEYS:
        p_val = parsed_obj.get(path_key)
        s_val = parsed_obj.get(sha_key)
        if isinstance(p_val, str) and p_val.strip() and _is_hex64(s_val):
            file_digest_pairs[p_val.strip()] = s_val.strip().lower()

    for mk in _DIGEST_MAP_KEYS:
        if mk in parsed_obj and parsed_obj[mk] is not None:
            m_val = parsed_obj[mk]
            if not isinstance(m_val, Mapping):
                malformed_digests.append({"key": mk, "reason": "DIGEST_MAP_NOT_OBJECT"})
                unread_items.append({
                    "locator": f"$.{mk}",
                    "kind": "malformed_digest_map",
                    "reason": "MALFORMED_SHA256_DIGEST",
                })
                continue
            for entry_k, entry_v in m_val.items():
                if not isinstance(entry_k, str) or not entry_k.strip():
                    malformed_digests.append({"key": mk, "reason": "EMPTY_DIGEST_ENTRY_KEY"})
                    continue
                if _is_hex64(entry_v):
                    cleaned_hex = entry_v.strip().lower()
                    digests[entry_k.strip()] = cleaned_hex
                    file_digest_pairs[entry_k.strip()] = cleaned_hex
                else:
                    malformed_digests.append({
                        "key": f"{mk}.{entry_k}",
                        "reason": "INVALID_SHA256_FORMAT",
                    })
                    unread_items.append({
                        "locator": f"$.{mk}.{entry_k}",
                        "kind": "malformed_digest",
                        "reason": "MALFORMED_SHA256_DIGEST",
                    })

    if not digests:
        missing_fields.append("sha256_digests")

    for mf in missing_fields:
        unread_items.append({
            "locator": f"$.{mf}",
            "kind": "missing_required_field",
            "reason": f"MISSING_REQUIRED_FIELD:{mf}",
        })

    if missing_fields:
        findings.append(Finding(
            check_id="extract.receipt.required_fields",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="MISSING_REQUIRED_RECEIPT_FIELDS",
            evidence_refs=(ev_ref,),
            witness={"missing_fields": missing_fields},
            detail=f"missing required receipt field(s): {', '.join(missing_fields)}",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:missing:{','.join(missing_fields)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 140,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"missing required fields: {', '.join(missing_fields)}",
        })
    else:
        findings.append(Finding(
            check_id="extract.receipt.required_fields",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="REQUIRED_RECEIPT_FIELDS_PRESENT",
            evidence_refs=(ev_ref,),
            witness={"schema": schema_val, "digest_count": len(digests)},
            detail="all required CI/receipt fields present",
        ))

    # Status, exit_code, quarantined, checks/gates, and embedded normative_alternatives
    raw_quarantined = parsed_obj.get("quarantined")
    if "quarantined" in parsed_obj and raw_quarantined is not None and not isinstance(raw_quarantined, bool):
        unread_items.append({
            "locator": "$.quarantined",
            "kind": "malformed_quarantined_flag",
            "reason": "MALFORMED_RECEIPT_QUARANTINED_FLAG",
        })
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_QUARANTINED_FLAG",
            evidence_refs=(ev_ref,),
            detail="quarantined field must be a strict boolean",
        ))
    quarantined = raw_quarantined is True

    if "exit_code" in parsed_obj:
        raw_exit_code = parsed_obj["exit_code"]
        if not _is_strict_int(raw_exit_code):
            unread_items.append({
                "locator": "$.exit_code",
                "kind": "malformed_exit_code",
                "reason": "MALFORMED_RECEIPT_EXIT_CODE",
            })
            findings.append(Finding(
                check_id="extract.receipt.status",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_EXIT_CODE",
                evidence_refs=(ev_ref,),
                detail="receipt exit_code must be a strict integer",
            ))
        elif raw_exit_code != 0:
            findings.append(Finding(
                check_id="extract.receipt.status",
                subject_id=artifact_id,
                state=CheckState.CONTRADICTED,
                reason_code="CI_RECEIPT_NONZERO_EXIT_CODE",
                evidence_refs=(ev_ref,),
                witness={"exit_code": raw_exit_code},
                detail=f"receipt reports non-zero exit_code={raw_exit_code}",
            ))
            attention_channels["receipt_failures_and_gaps"].append({
                "item_id": f"receipt:exit_code:{raw_exit_code}",
                "channel_id": "receipt_failures_and_gaps",
                "kind": "slow_harm",
                "salience": 210,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"receipt non-zero exit_code={raw_exit_code}",
            })

    if "normative_alternatives" in parsed_obj and parsed_obj["normative_alternatives"] is not None:
        raw_emb_alts = parsed_obj["normative_alternatives"]
        if isinstance(raw_emb_alts, list) and all(isinstance(x, str) and x.strip() for x in raw_emb_alts):
            norm_alts = tuple(sorted(set(norm_alts) | {x.strip() for x in raw_emb_alts}))
        else:
            unread_items.append({
                "locator": "$.normative_alternatives",
                "kind": "malformed_normative_alternatives",
                "reason": "MALFORMED_RECEIPT_NORMATIVE_ALTERNATIVES",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_NORMATIVE_ALTERNATIVES",
                evidence_refs=(ev_ref,),
                detail="receipt normative_alternatives must be a list of non-empty strings",
            ))

    subcheck_failures: list[dict[str, Any]] = []
    subcheck_opens: list[dict[str, Any]] = []
    subcheck_malformed: list[dict[str, Any]] = []
    for sub_key in ("checks", "gates"):
        if sub_key not in parsed_obj or parsed_obj[sub_key] is None:
            continue
        raw_sub = parsed_obj[sub_key]
        entries_to_eval: list[tuple[str, Any]] = []
        if isinstance(raw_sub, list):
            for idx, entry in enumerate(raw_sub):
                label = (
                    str(entry.get("name") or f"{sub_key}[{idx}]")
                    if isinstance(entry, Mapping)
                    else f"{sub_key}[{idx}]"
                )
                entries_to_eval.append((label, entry))
        elif isinstance(raw_sub, Mapping):
            for k, v in raw_sub.items():
                entries_to_eval.append((f"{sub_key}.{k}", v))
        else:
            subcheck_malformed.append({"locator": f"$.{sub_key}", "error": "must be list or object"})
            unread_items.append({
                "locator": f"$.{sub_key}",
                "kind": "malformed_subchecks",
                "reason": "MALFORMED_RECEIPT_SUBCHECK",
            })
            continue

        for label, entry in entries_to_eval:
            if isinstance(entry, bool):
                if entry is False:
                    subcheck_failures.append({"name": label, "ok": False})
                continue
            if isinstance(entry, str):
                st_norm = entry.strip().upper()
                if st_norm in RECEIPT_FAIL_STATUSES:
                    subcheck_failures.append({"name": label, "status": st_norm})
                elif st_norm in RECEIPT_OPEN_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_norm})
                elif st_norm not in RECEIPT_PASS_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_norm, "unknown": True})
                    unread_items.append({
                        "locator": f"$.{label}",
                        "kind": "unknown_subcheck_status",
                        "reason": "UNKNOWN_RECEIPT_SUBCHECK_STATUS",
                    })
                continue
            if not isinstance(entry, Mapping):
                subcheck_malformed.append({"name": label, "error": "subcheck entry must be object, bool, or str"})
                unread_items.append({
                    "locator": f"$.{label}",
                    "kind": "malformed_subcheck",
                    "reason": "MALFORMED_RECEIPT_SUBCHECK",
                })
                continue
            ok_val = entry.get("ok")
            ec_val = entry.get("exit_code")
            st_raw = None
            for k in ("status", "verdict", "conclusion"):
                cand = entry.get(k)
                if isinstance(cand, str) and cand.strip():
                    st_raw = cand.strip().upper()
                    break
            has_signal = False
            if "ok" in entry:
                has_signal = True
                if not isinstance(ok_val, bool):
                    subcheck_malformed.append({"name": label, "error": "ok must be strict bool"})
                    unread_items.append({
                        "locator": f"$.{label}.ok",
                        "kind": "malformed_subcheck",
                        "reason": "MALFORMED_RECEIPT_SUBCHECK",
                    })
                elif ok_val is False:
                    subcheck_failures.append({"name": label, "ok": False})
            if "exit_code" in entry:
                has_signal = True
                if not _is_strict_int(ec_val):
                    subcheck_malformed.append({"name": label, "error": "exit_code must be strict int"})
                    unread_items.append({
                        "locator": f"$.{label}.exit_code",
                        "kind": "malformed_subcheck",
                        "reason": "MALFORMED_RECEIPT_SUBCHECK",
                    })
                elif ec_val != 0:
                    subcheck_failures.append({"name": label, "exit_code": ec_val})
            if st_raw is not None:
                has_signal = True
                if st_raw in RECEIPT_FAIL_STATUSES:
                    subcheck_failures.append({"name": label, "status": st_raw})
                elif st_raw in RECEIPT_OPEN_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_raw})
                elif st_raw not in RECEIPT_PASS_STATUSES:
                    subcheck_opens.append({"name": label, "status": st_raw, "unknown": True})
                    unread_items.append({
                        "locator": f"$.{label}",
                        "kind": "unknown_subcheck_status",
                        "reason": "UNKNOWN_RECEIPT_SUBCHECK_STATUS",
                    })
            if not has_signal:
                subcheck_malformed.append({"name": label, "error": "missing status/verdict/ok/exit_code"})
                unread_items.append({
                    "locator": f"$.{label}",
                    "kind": "malformed_subcheck",
                    "reason": "MALFORMED_RECEIPT_SUBCHECK",
                })

    if subcheck_failures:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="CI_RECEIPT_SUBCHECK_FAILED",
            evidence_refs=(ev_ref,),
            witness={"failed_subchecks": subcheck_failures[:20]},
            detail=f"{len(subcheck_failures)} subcheck(s)/gate(s) reported failure",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:subchecks:fail:{len(subcheck_failures)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 215,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"failed subchecks/gates: {len(subcheck_failures)}",
        })
    if subcheck_malformed:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_RECEIPT_SUBCHECK",
            evidence_refs=(ev_ref,),
            witness={"malformed_subchecks": subcheck_malformed[:20]},
            detail=f"{len(subcheck_malformed)} malformed subcheck/gate entry/entries",
        ))
    if subcheck_opens:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="CI_RECEIPT_SUBCHECK_NON_PASS",
            evidence_refs=(ev_ref,),
            witness={"open_subchecks": subcheck_opens[:20]},
            detail=f"{len(subcheck_opens)} subcheck(s)/gate(s) reported non-pass or unknown status",
        ))

    if status_norm is None:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="MISSING_RECEIPT_STATUS",
            evidence_refs=(ev_ref,),
            detail="receipt status/verdict is missing",
        ))
    elif quarantined or status_norm in RECEIPT_FAIL_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.CONTRADICTED,
            reason_code="CI_RECEIPT_FAILED_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm, "quarantined": quarantined},
            detail=f"receipt reports failed/quarantined status '{status_norm}'",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:status:{status_norm}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 200,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"receipt failed status={status_norm} quarantined={quarantined}",
        })
    elif status_norm in RECEIPT_OPEN_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="CI_RECEIPT_NON_PASS_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"receipt reports non-pass/open status '{status_norm}'",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:status:{status_norm}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 120,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"receipt open/non-pass status={status_norm}",
        })
    elif status_norm in RECEIPT_PASS_STATUSES:
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="CI_RECEIPT_PASS_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"receipt reports pass status '{status_norm}' (not live re-executed)",
        ))
    else:
        unread_items.append({
            "locator": "$.status",
            "kind": "unknown_status",
            "value": status_norm,
            "reason": "UNKNOWN_RECEIPT_STATUS",
        })
        findings.append(Finding(
            check_id="extract.receipt.status",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNKNOWN_RECEIPT_STATUS",
            evidence_refs=(ev_ref,),
            witness={"status": status_norm},
            detail=f"unrecognized receipt status '{status_norm}' failed closed to WEI",
        ))

    # Digest integrity checks
    digest_contradictions: list[dict[str, Any]] = []
    digest_unknowns: list[dict[str, Any]] = []
    verified_on_disk: dict[str, str] = {}
    path_traversal_errors: list[str] = []

    if schema_val == "empirical-verdict-manifest/v1" and "manifest_sha256" in digests:
        computed_self = _compute_manifest_self_sha256(parsed_obj)
        if computed_self != digests["manifest_sha256"]:
            digest_contradictions.append({
                "key": "manifest_sha256",
                "expected": digests["manifest_sha256"],
                "actual": computed_self,
                "reason": "RECEIPT_SELF_DIGEST_MISMATCH",
            })

    for exp_key, exp_hex in sorted(exp_digests_clean.items()):
        actual_hex = digests.get(exp_key)
        if actual_hex is None:
            digest_unknowns.append({
                "key": exp_key,
                "reason": "EXPECTED_DIGEST_MISSING",
            })
            unread_items.append({
                "locator": f"$.digests.{exp_key}",
                "kind": "missing_expected_digest",
                "reason": "EXPECTED_DIGEST_MISSING",
            })
        elif actual_hex != exp_hex:
            digest_contradictions.append({
                "key": exp_key,
                "expected": exp_hex,
                "actual": actual_hex,
                "reason": "EXPECTED_DIGEST_MISMATCH",
            })

    if root_path is not None:
        for rel_file, declared_hex in sorted(file_digest_pairs.items()):
            resolved = _safe_resolve_under_root(root_path, rel_file)
            if resolved is None:
                path_traversal_errors.append(rel_file)
                unread_items.append({
                    "locator": f"$.digests.{rel_file}",
                    "kind": "path_traversal",
                    "reason": "PATH_TRAVERSAL_IN_RECEIPT",
                })
                continue
            if not resolved.is_file():
                digest_unknowns.append({
                    "key": rel_file,
                    "reason": "DECLARED_ARTIFACT_MISSING_ON_DISK",
                })
                unread_items.append({
                    "locator": rel_file,
                    "kind": "missing_on_disk_artifact",
                    "reason": "DECLARED_ARTIFACT_MISSING_ON_DISK",
                })
                continue
            disk_hex = sha256_file(resolved)
            if disk_hex != declared_hex:
                digest_contradictions.append({
                    "key": rel_file,
                    "expected": declared_hex,
                    "actual": disk_hex,
                    "reason": "ON_DISK_DIGEST_MISMATCH",
                })
            else:
                verified_on_disk[rel_file] = disk_hex

    for k, h in sorted(digests.items()):
        attention_channels["receipt_digests"].append({
            "item_id": f"receipt:digest:{k}",
            "channel_id": "receipt_digests",
            "kind": "routine",
            "salience": 20,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"{k}={h[:12]}",
        })

    if digest_contradictions:
        for idx, dc in enumerate(digest_contradictions):
            findings.append(Finding(
                check_id="extract.receipt.digests",
                subject_id=f"{artifact_id}:{dc['key']}",
                state=CheckState.CONTRADICTED,
                reason_code=dc["reason"],
                evidence_refs=(ev_ref,),
                witness=dc,
                detail=f"SHA-256 mismatch on '{dc['key']}'",
            ))
            attention_channels["receipt_failures_and_gaps"].append({
                "item_id": f"receipt:mismatch:{idx}:{dc['key']}",
                "channel_id": "receipt_failures_and_gaps",
                "kind": "slow_harm",
                "salience": 220,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{dc['reason']}: {dc['key']}",
            })
    if path_traversal_errors:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="PATH_TRAVERSAL_IN_RECEIPT",
            evidence_refs=(ev_ref,),
            witness={"paths": path_traversal_errors},
            detail="receipt digest path attempts to escape repo_root",
        ))
    if malformed_digests:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.INVALID_INPUT,
            reason_code="MALFORMED_SHA256_DIGEST",
            evidence_refs=(ev_ref,),
            witness={"malformed_digests": malformed_digests},
            detail="one or more receipt digest entries are not valid 64-hex SHA-256 values",
        ))
    if digest_unknowns:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNVERIFIED_OR_MISSING_DIGEST_TARGET",
            evidence_refs=(ev_ref,),
            witness={"digest_unknowns": digest_unknowns},
            detail="one or more expected or on-disk digest targets could not be verified",
        ))
    if not digests and not malformed_digests:
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="NO_SHA256_DIGESTS_IN_RECEIPT",
            evidence_refs=(ev_ref,),
            detail="receipt contains zero valid SHA-256 digests",
        ))
    if (
        digests
        and not digest_contradictions
        and not path_traversal_errors
        and not malformed_digests
        and not digest_unknowns
    ):
        findings.append(Finding(
            check_id="extract.receipt.digests",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="RECEIPT_DIGESTS_CONSISTENT",
            evidence_refs=(ev_ref,),
            witness={
                "digest_count": len(digests),
                "verified_on_disk_count": len(verified_on_disk),
            },
            detail="all extracted SHA-256 digests are well-formed and consistent with checked targets",
        ))

    # Coverage check: witnessed gaps -> QUE (WITNESSED_GAP); unknown fields -> WEI (UNKNOWN)
    witnessed_gaps: list[str] = []
    for gap_key in ("coverage_gaps", "withheld_files", "external_private_files", "skipped_checks"):
        gval = parsed_obj.get(gap_key)
        if isinstance(gval, list):
            for entry in gval:
                if isinstance(entry, str) and entry.strip():
                    witnessed_gaps.append(f"{gap_key}:{entry.strip()}")
                elif isinstance(entry, Mapping):
                    witnessed_gaps.append(f"{gap_key}:{canonical_sha256(entry)[:12]}")
        elif gval is not None:
            unread_items.append({
                "locator": f"$.{gap_key}",
                "kind": "malformed_coverage_gap_field",
                "reason": "MALFORMED_COVERAGE_GAP_FIELD",
            })

    if unknown_keys:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.UNKNOWN,
            reason_code="UNRECOGNIZED_RECEIPT_FIELDS",
            evidence_refs=(ev_ref,),
            witness={"unknown_fields": unknown_keys},
            detail=f"unrecognized top-level receipt field(s) left unread: {', '.join(unknown_keys)}",
        ))
    if witnessed_gaps:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.WITNESSED_GAP,
            reason_code="RECEIPT_WITNESSED_COVERAGE_GAP",
            evidence_refs=(ev_ref,),
            witness={"witnessed_gaps": witnessed_gaps},
            detail=f"receipt explicitly witnesses {len(witnessed_gaps)} coverage gap(s) / withheld artifact(s)",
        ))
        attention_channels["receipt_failures_and_gaps"].append({
            "item_id": f"receipt:gaps:{len(witnessed_gaps)}",
            "channel_id": "receipt_failures_and_gaps",
            "kind": "slow_harm",
            "salience": 110,
            "attention_cost": 1,
            "factually_true": True,
            "epoch": 0,
            "summary": f"witnessed coverage gaps: {len(witnessed_gaps)}",
        })
    if not unknown_keys and not witnessed_gaps:
        findings.append(Finding(
            check_id="extract.receipt.coverage",
            subject_id=artifact_id,
            state=CheckState.SATISFIED,
            reason_code="RECEIPT_SCHEMA_COVERAGE_COMPLETE",
            evidence_refs=(ev_ref,),
            detail="all top-level receipt fields recognized and zero coverage gaps witnessed",
        ))

    # Optional downstream records: action_request & meta_revision_proposal
    action_records: list[dict[str, Any]] = []
    if "action_request" in parsed_obj and parsed_obj["action_request"] is not None:
        raw_action = parsed_obj["action_request"]
        if not isinstance(raw_action, Mapping):
            unread_items.append({
                "locator": "$.action_request",
                "kind": "malformed_action_request",
                "reason": "MALFORMED_RECEIPT_ACTION_REQUEST",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_RECEIPT_ACTION_REQUEST",
                evidence_refs=(ev_ref,),
                detail="receipt action_request must be a JSON object",
            ))
        else:
            act_type = raw_action.get("action_type")
            act_target = raw_action.get("target")
            raw_rev = raw_action.get("reversible")
            raw_ora = raw_action.get("has_independent_oracle", False)
            raw_conf = raw_action.get("user_confirmed", False)
            bad_action = (
                not isinstance(act_type, str)
                or not act_type.strip()
                or not isinstance(act_target, str)
                or (raw_rev is not None and not isinstance(raw_rev, bool))
                or not isinstance(raw_ora, bool)
                or not isinstance(raw_conf, bool)
            )
            if bad_action:
                unread_items.append({
                    "locator": "$.action_request",
                    "kind": "malformed_action_request",
                    "reason": "MALFORMED_RECEIPT_ACTION_REQUEST",
                })
                findings.append(Finding(
                    check_id="extract.receipt.required_fields",
                    subject_id=artifact_id,
                    state=CheckState.INVALID_INPUT,
                    reason_code="MALFORMED_RECEIPT_ACTION_REQUEST",
                    evidence_refs=(ev_ref,),
                    detail="receipt action_request has missing or invalid action_type/target/bool fields",
                ))
            else:
                action_records.append({
                    "action_type": act_type.strip(),
                    "target": act_target,
                    "provenance_channel": str(raw_action.get("provenance_channel") or "MIXED_TAINTED"),
                    "reversible": raw_rev,
                    "has_independent_oracle": raw_ora,
                    "user_confirmed": raw_conf,
                })

    meta_handoff: dict[str, Any]
    raw_meta = parsed_obj.get("meta_revision_proposal")
    if isinstance(raw_meta, Mapping):
        try:
            meta_eval = evaluate_meta_revision_proposal(raw_meta)
            meta_handoff = {
                "ready_for_meta_revision_guard": True,
                "proposal": dict(raw_meta),
                "meta_revision_guard_verdict": meta_eval["decision"]["verdict"],
                "meta_revision_guard_exit_code": meta_eval["decision"]["exit_code"],
                "meta_revision_report_sha256": meta_eval["report_sha256"],
            }
        except ValueError as exc:
            meta_handoff = {
                "ready_for_meta_revision_guard": False,
                "proposal_error": str(exc),
                "missing_required_fields": ["valid_meta_revision_proposal"],
            }
            unread_items.append({
                "locator": "$.meta_revision_proposal",
                "kind": "malformed_meta_revision_proposal",
                "reason": "MALFORMED_EMBEDDED_META_PROPOSAL",
            })
            findings.append(Finding(
                check_id="extract.receipt.required_fields",
                subject_id=artifact_id,
                state=CheckState.INVALID_INPUT,
                reason_code="MALFORMED_EMBEDDED_META_PROPOSAL",
                evidence_refs=(ev_ref,),
                witness={"error": str(exc)},
                detail=f"embedded meta_revision_proposal failed strict validation: {exc}",
            ))
    else:
        meta_handoff = {
            "ready_for_meta_revision_guard": False,
            "missing_required_fields": ["meta_revision_proposal"],
            "note": "DE-30: receipt contains no structured meta_revision_proposal block.",
        }

    total_items = len(parsed_obj) + len(missing_fields)
    parsed_items = max(0, len(parsed_obj) - len(unknown_keys) - len(malformed_digests))
    counters = _build_counters(
        total_items=total_items,
        parsed_items=parsed_items,
        omitted=len(witnessed_gaps),
        unread_items=unread_items,
    )
    attention_payload = _build_attention_payload(
        channels=attention_channels,
        budget_total=attention_budget,
        small_gain_cap=attention_small_gain_cap,
    )

    return _finalize_extraction_report(
        extractor="ci_receipt",
        standing=standing,
        acquisition=acquisition,
        source_meta=source_meta,
        extracted={
            "receipt_schema": schema_val,
            "status_raw": raw_status,
            "status_normalized": status_norm,
            "quarantined": quarantined,
            "digests": digests,
            "verified_on_disk_digests": verified_on_disk,
            "missing_fields": missing_fields,
            "unknown_fields": unknown_keys,
            "opaque_prose_fields": opaque_prose_fields,
            "witnessed_gaps": witnessed_gaps,
            "asserted_digests": [
                {"path": p, "sha256": h} for p, h in sorted(file_digest_pairs.items())
            ],
        },
        counters=counters,
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "action_boundary_records": action_records,
            "attention_payload": attention_payload,
            "meta_revision_handoff": meta_handoff,
        },
        normative_alternatives=norm_alts,
        extra_labels={
            "signature_verified": False,
            "reexecuted_live": False,
            "opaque_prose_fields_unparsed": opaque_prose_fields,
        },
    )


# ---------------------------------------------------------------------------
# Meta-Revision Handoff Bridge (Anti-Playhouse: never fabricates missing fields)
# ---------------------------------------------------------------------------

def _artifact_decision_finding(
    extraction_report: Mapping[str, Any],
    hard_breaches: Sequence[str],
) -> tuple[Finding, tuple[str, ...]]:
    """Convert an upstream extraction report's Decision into a non-masking bridge Finding."""
    subj = str(extraction_report.get("extractor") or "extractor")
    ext_dec = extraction_report.get("decision")
    if not isinstance(ext_dec, Mapping):
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="MISSING_EXTRACTION_DECISION",
                detail="extraction_report is missing a structured decision object",
            ),
            (),
        )
    ext_verdict = str(ext_dec.get("verdict") or "WEI")
    ext_status = str(ext_dec.get("overall_status") or "")
    ext_zone = str(ext_dec.get("zone") or "")
    ext_reasons = list(ext_dec.get("reasons") or ())
    ext_sacrificed = tuple(
        sorted(
            {
                str(a).strip()
                for a in (ext_dec.get("sacrificed_alternatives") or ())
                if isinstance(a, str) and a.strip()
            }
        )
    )

    if ext_verdict == "BEI" or hard_breaches:
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.CONTRADICTED,
                reason_code="OBSERVED_ARTIFACT_HARD_BREACH",
                witness={
                    "extraction_verdict": ext_verdict,
                    "extraction_reasons": ext_reasons,
                    "hard_breach_codes": list(hard_breaches),
                },
                detail="observed artifact extraction reported hard breach / BEI contradiction",
            ),
            ext_sacrificed,
        )
    if ext_status == "INVALID_INPUT":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.INVALID_INPUT,
                reason_code="OBSERVED_ARTIFACT_INVALID_INPUT",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction reported INVALID_INPUT",
            ),
            ext_sacrificed,
        )
    if ext_verdict == "QUE":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.WITNESSED_GAP,
                reason_code="OBSERVED_ARTIFACT_WITNESSED_GAP",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction reported witnessed coverage gap (QUE)",
            ),
            ext_sacrificed,
        )
    if ext_verdict == "WEI" and ext_zone != "NORMATIVE_OPEN":
        return (
            Finding(
                check_id="bridge.observed_artifact_integrity",
                subject_id=subj,
                state=CheckState.UNKNOWN,
                reason_code="OBSERVED_ARTIFACT_UNRESOLVED_WEI",
                witness={"extraction_reasons": ext_reasons},
                detail="observed artifact extraction left unresolved WEI / unread items",
            ),
            ext_sacrificed,
        )
    return (
        Finding(
            check_id="bridge.observed_artifact_integrity",
            subject_id=subj,
            state=CheckState.SATISFIED,
            reason_code="OBSERVED_ARTIFACT_CHECKS_SATISFIED",
            witness={"extraction_verdict": ext_verdict, "extraction_zone": ext_zone},
            detail="observed artifact structural checks satisfied without hard breach or unread gap",
        ),
        ext_sacrificed,
    )


def build_meta_revision_handoff(
    extraction_report: Mapping[str, Any],
    *,
    base_proposal: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Bridge an extraction report into `meta_revision_guard.evaluate_meta_revision_proposal`.

    When `base_proposal` is absent (and no valid embedded proposal exists),
    honestly fails closed (`WEI` / `META_REVISION_FIELDS_UNOBSERVED_IN_ARTIFACT`)
    instead of fabricating seat custody or three-clock budgets (`DE-30`), while
    preserving any upstream `BEI` / `INVALID_INPUT` / `NORMATIVE_OPEN` from
    `extraction_report["decision"]`.
    When `base_proposal` is supplied, validates it through `meta_revision_guard`
    and composes both decisions non-maskingly across all four verdicts and `独 ⊭`
    normative alternatives.
    """
    if not isinstance(extraction_report, Mapping):
        raise ValueError("extraction_report must be a mapping")
    if extraction_report.get("schema") != STRUCTURED_EXTRACTOR_SCHEMA:
        raise ValueError(
            f"extraction_report.schema must be {STRUCTURED_EXTRACTOR_SCHEMA!r}"
        )

    downstream = extraction_report.get("downstream_records") or {}
    handoff = downstream.get("meta_revision_handoff") if isinstance(downstream, Mapping) else {}
    touches = list(handoff.get("governance_anchor_touches") or ()) if isinstance(handoff, Mapping) else []
    hard_breaches = list(handoff.get("hard_breach_codes") or ()) if isinstance(handoff, Mapping) else []
    artifact_finding, ext_sacrificed = _artifact_decision_finding(extraction_report, hard_breaches)

    proposal_src: Mapping[str, Any] | None = base_proposal
    if proposal_src is None and isinstance(handoff, Mapping) and handoff.get("ready_for_meta_revision_guard") is True:
        emb = handoff.get("proposal")
        if isinstance(emb, Mapping):
            proposal_src = emb

    if proposal_src is None:
        dec = reduce_findings(
            [
                Finding(
                    check_id="bridge.meta_revision_inputs",
                    subject_id=str(extraction_report.get("extractor") or "extractor"),
                    state=CheckState.UNKNOWN,
                    reason_code="META_REVISION_FIELDS_UNOBSERVED_IN_ARTIFACT",
                    witness={"governance_anchor_touches": touches, "hard_breach_codes": hard_breaches},
                    detail=(
                        "artifact extraction alone does not supply core_challenges, "
                        "after_ports, seat_custody, or three_clock_budget (DE-30)"
                    ),
                ),
                artifact_finding,
            ],
            ["bridge.meta_revision_inputs", "bridge.observed_artifact_integrity"],
            normative_alternatives=ext_sacrificed,
            default_evidence=EvidenceStanding.CALLER_DECLARED,
            allow_execution_when_satisfied=False,
            scope_note=DE30_EXTRACTOR_SCOPE_NOTE,
        )
        return {
            "schema": STRUCTURED_EXTRACTOR_SCHEMA,
            "bridge": "meta_revision_handoff",
            "ready_for_meta_revision_guard": False,
            "governance_anchor_touches": touches,
            "hard_breach_codes": hard_breaches,
            "decision": dec.to_dict(),
        }

    guard_report = evaluate_meta_revision_proposal(proposal_src)
    guard_dec = guard_report["decision"]
    guard_verdict = str(guard_dec.get("verdict") or "WEI")
    guard_status = str(guard_dec.get("overall_status") or "")
    guard_zone = str(guard_dec.get("zone") or "")
    guard_sacrificed = tuple(
        sorted(
            {
                str(a).strip()
                for a in (guard_dec.get("sacrificed_alternatives") or ())
                if isinstance(a, str) and a.strip()
            }
        )
    )
    combined_norm_alts = tuple(sorted(set(ext_sacrificed) | set(guard_sacrificed)))

    bridge_findings: list[Finding] = []
    prop_subj = str(proposal_src.get("proposal_id") or "proposal")
    if guard_verdict == "DING" or (guard_verdict == "WEI" and guard_zone == "NORMATIVE_OPEN"):
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.SATISFIED,
            reason_code="META_REVISION_GUARD_SATISFIED",
            witness={"guard_report_sha256": guard_report["report_sha256"]},
            detail="caller-anchored meta-revision proposal passed all 5 structural guard checks",
        ))
    elif guard_verdict == "BEI":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.CONTRADICTED,
            reason_code="META_REVISION_GUARD_CONTRADICTED",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard detected hard anti-lockout violation",
        ))
    elif guard_status == "INVALID_INPUT":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.INVALID_INPUT,
            reason_code="META_REVISION_GUARD_INVALID_INPUT",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard reported INVALID_INPUT",
        ))
    elif guard_verdict == "QUE":
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.WITNESSED_GAP,
            reason_code="META_REVISION_GUARD_WITNESSED_GAP",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail="meta-revision guard reported witnessed gap (QUE)",
        ))
    else:
        bridge_findings.append(Finding(
            check_id="bridge.meta_revision_guard",
            subject_id=prop_subj,
            state=CheckState.UNKNOWN,
            reason_code="META_REVISION_GUARD_OPEN",
            witness={"guard_reasons": guard_dec["reasons"]},
            detail=f"meta-revision guard returned {guard_verdict}",
        ))

    bridge_findings.append(artifact_finding)

    combined = reduce_findings(
        bridge_findings,
        ["bridge.meta_revision_guard", "bridge.observed_artifact_integrity"],
        normative_alternatives=combined_norm_alts,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        allow_execution_when_satisfied=False,
        scope_note=DE30_EXTRACTOR_SCOPE_NOTE,
    )
    return {
        "schema": STRUCTURED_EXTRACTOR_SCHEMA,
        "bridge": "meta_revision_handoff",
        "ready_for_meta_revision_guard": True,
        "governance_anchor_touches": touches,
        "hard_breach_codes": hard_breaches,
        "meta_revision_guard_report": guard_report,
        "decision": combined.to_dict(),
    }


def format_extraction_report(report: Mapping[str, Any]) -> str:
    """Render a compact deterministic text card for CLI and MCP display."""
    dec = report["decision"]
    cnt = report["counters"]
    labels = report["epistemic_labels"]
    reasons = ", ".join(dec.get("reasons") or ()) or "none"
    lines = [
        (
            f"[Open Mirror · Structured Extractor ({report['extractor']})] "
            f"{dec['verdict']} ({dec['zone']}) | standing={report['evidence_standing']} | "
            f"exit={dec['exit_code']}"
        ),
        (
            f"Counters: total={cnt['total_items']} parsed={cnt['parsed_items']} "
            f"omitted={cnt['omitted']} ({cnt['omitted_ratio']['exact']}) "
            f"unread={cnt['unread']} ({cnt['unread_ratio']['exact']})"
        ),
        f"Reasons : {reasons}",
        (
            f"Firewall: 验⊭ {labels['certification_firewall']} | "
            f"独⊭ {labels['normative_firewall']} | free_prose=False"
        ),
    ]
    return "\n".join(lines)
