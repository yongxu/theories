"""Deterministic pre-entry Git diff / commit range extractor."""

from __future__ import annotations

from pathlib import Path
import posixpath
from typing import Any, Sequence

from ._common import *  # noqa: F401,F403
from ._common import (
    _ADDENDUM_NAME_RE,
    _CORE_LEDGER_EXACT_PATHS,
    _DIGEST_MAP_KEYS,
    _EMPTY_TREE_SHA,
    _ERRATUM_NAME_RE,
    _FREEZE_SPEC_NAME_RE,
    _GOVERNANCE_PATH_PREFIXES,
    _KNOWN_RECEIPT_TOP_KEYS,
    _MAX_UNREAD_LIST,
    _OPAQUE_PROSE_RECEIPT_KEYS,
    _PATH_PAIR_DIGEST_KEYS,
    _SHA256_HEX_RE,
    _SINGLE_DIGEST_KEYS,
    _STATUS_TO_ACTION,
    _build_attention_payload,
    _build_counters,
    _epistemic_labels,
    _finalize_extraction_report,
    _frac_dict,
    _has_head_commit,
    _is_hex64,
    _is_immutable_archive_path,
    _is_strict_int,
    _maybe_unwrap_json_string,
    _normalize_normative_alternatives,
    _parse_name_status_z,
    _req_bool,
    _req_int,
    _resolve_provenance,
    _resolve_repo_root,
    _run_git,
    _sanitize_command_target,
    _sanitize_path_target,
    _sha256_text,
    _split_range,
)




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
