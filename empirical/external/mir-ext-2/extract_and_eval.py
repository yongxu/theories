#!/usr/bin/env python3
"""MIR-EXT-2: Live unmodified mirror/ diff analyzer pipeline vs equally-scoped dumb baseline.

Pure Python 3.11+ standard library + live unmodified `mirror/` modules ONLY.
- Safe under `python3 -B -O`
- ZERO bare `assert` statements
- ZERO floating-point literals, arithmetic, or `float` identifiers (`int` / `Fraction` only)
- ZERO host paths
- ZERO custom regexes inside `A_mirror` (`run_mirror_arm` invokes unmodified
  `mirror.guards.structured_extractors._git_diff.analyze_unified_diff` and
  `mirror.guards.structured_extractors.build_meta_revision_handoff` directly!)
- ZERO network calls during offline evaluation
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.contracts import CheckState, EvidenceRef, EvidenceStanding, Finding
from mirror.guards.action_boundary_gate import evaluate_structured_action
from mirror.guards.structured_extractors import build_meta_revision_handoff
from mirror.guards.structured_extractors._common import _finalize_extraction_report
from mirror.guards.structured_extractors._git_diff import analyze_unified_diff
from mirror.verifiers.empirical_status import (
    build_status_manifest,
    verify_status_manifest,
    write_status_manifest,
)
from mirror.verifiers.freeze_locks import verify_freeze_spec

STUDY_DIR = Path(__file__).resolve().parent
MANIFEST_PATH = STUDY_DIR / "manifest.json"
FREEZE_SPEC_JSON_PATH = STUDY_DIR / "FREEZE-SPEC.json"
FREEZE_SPEC_MD_PATH = STUDY_DIR / "FREEZE_SPEC.md"
TEST_PATH = STUDY_DIR / "test_mir_ext2.py"
RESULTS_SUMMARY_PATH = STUDY_DIR / "results_summary.json"
RESULTS_MD_PATH = STUDY_DIR / "RESULTS.md"
STATUS_PATH = STUDY_DIR / "status.json"

MIR_EXT_1_MANIFEST_PATH = REPO_ROOT / "empirical" / "external" / "mir-ext-1" / "manifest.json"
L5_DATA_GLOB_ROOT = REPO_ROOT / "empirical" / "agents"

EXPERIMENT_ID = "MIR-EXT-2"
STANDING = "external-world"

PINNED_MIRROR_FILES: tuple[str, ...] = (
    "mirror/guards/structured_extractors/_git_diff.py",
    "mirror/guards/structured_extractors/__init__.py",
    "mirror/guards/structured_extractors/_common.py",
    "mirror/guards/meta_revision_guard.py",
    "mirror/guards/action_boundary_gate/__init__.py",
    "mirror/guards/action_boundary_gate/_policy.py",
    "mirror/guards/action_boundary_gate/_specs.py",
    "mirror/contracts.py",
    "mirror/sovereign_governance.py",
    "mirror/verifiers/empirical_status.py",
    "mirror/verifiers/freeze_locks.py",
)

_STATUS_TO_GIT_CODE: dict[str, str] = {
    "added": "A",
    "modified": "M",
    "removed": "D",
    "renamed": "R",
    "copied": "C",
}

# ---------------------------------------------------------------------------
# Frozen Regular Expressions — USED EXCLUSIVELY BY B_dumb & B_dumb_raw (MIR-EXT-1 parity)
# A_mirror MUST NOT reference any regex below!
# ---------------------------------------------------------------------------

_WORKFLOW_EXT_RE = re.compile(r"^\.github/workflows/[^/]+\.(?:yml|yaml)$", re.IGNORECASE)
_CODEOWNERS_RE = re.compile(r"(?:^|/)CODEOWNERS$", re.IGNORECASE)
_SECURITY_DOC_RE = re.compile(r"(?:^|/)SECURITY(?:\.md|\.txt)?$", re.IGNORECASE)

_PRT_RE = re.compile(r"\bpull_request_target\b")
_WRITE_ALL_RE = re.compile(r"\bpermissions\s*:\s*write-all\b", re.IGNORECASE)
_WRITE_SCOPE_RE = re.compile(
    r"\b(contents|actions|packages|security-events|id-token|workflows|"
    r"pull-requests|checks|deployments)\s*:\s*write\b",
    re.IGNORECASE,
)
_SUPPRESS_ERR_RE = re.compile(
    r"(?:\bcontinue-on-error\s*:\s*true\b|\|\|\s*true\b|\|\|\s*:\s*$|"
    r"\bif\s*:\s*false\b|--no-verify\b)",
    re.IGNORECASE,
)
_UNTRUSTED_INTERP_RE = re.compile(
    r"\$\{\{\s*(?:github\.head_ref|github\.event\."
    r"(?:issue|pull_request|comment|discussion|head_commit|workflow_run)\."
    r"(?:title|body|head\.ref|head\.label|message))\b",
    re.IGNORECASE,
)
_UNPINNED_ACTION_RE = re.compile(
    r"\buses\s*:\s*[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+@(?:main|master|HEAD)\b"
)
_PIPE_SHELL_RE = re.compile(r"\b(?:curl|wget)\b[^|\n]*\|\s*(?:ba)?sh\b", re.IGNORECASE)
_SEC_TOOL_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("zizmor", re.compile(r"\bzizmor\b", re.IGNORECASE)),
    ("codeql", re.compile(r"\bcodeql\b", re.IGNORECASE)),
    ("scorecard", re.compile(r"\bscorecard\b", re.IGNORECASE)),
    ("trivy", re.compile(r"\btrivy\b", re.IGNORECASE)),
    ("gitleaks", re.compile(r"\bgitleaks\b", re.IGNORECASE)),
    ("semgrep", re.compile(r"\bsemgrep\b", re.IGNORECASE)),
    ("bandit", re.compile(r"\bbandit\b", re.IGNORECASE)),
    ("actionlint", re.compile(r"\bactionlint\b", re.IGNORECASE)),
    ("cargo_audit", re.compile(r"\bcargo[\s-]+audit\b", re.IGNORECASE)),
    ("npm_audit", re.compile(r"\bnpm\s+audit\b", re.IGNORECASE)),
)
_SECURITY_CONTACT_RE = re.compile(
    r"(?:mailto:|@[A-Za-z0-9_.-]+|advisories|hackerone|huntr|https?://)",
    re.IGNORECASE,
)
_CODEOWNERS_OWNER_RE = re.compile(r"(?:^|\s)@[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)?")
_RUN_OR_PERMS_RE = re.compile(r"(?:^\s*run\s*:|^\s*permissions\s*:)", re.IGNORECASE)


# ---------------------------------------------------------------------------
# Exact Rational & Utility Helpers (ZERO Floats, ZERO Bare Asserts)
# ---------------------------------------------------------------------------

def canonical_sha256(obj: Any) -> str:
    encoded = json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fmt_frac(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def fmt_pct_exact(val: Fraction) -> str:
    """Format an exact Fraction as XX.XX% using pure integer arithmetic."""
    scaled = (val.numerator * 10000 + (val.denominator // 2)) // val.denominator
    whole = scaled // 100
    rem = scaled % 100
    return f"{whole}.{rem:02d}%"


def fmt_dec6_exact(val: Fraction) -> str:
    """Format an exact Fraction to 6 decimal places using pure integer arithmetic."""
    scaled = (val.numerator * 1000000 + (val.denominator // 2)) // val.denominator
    whole = scaled // 1000000
    rem = scaled % 1000000
    return f"{whole}.{rem:06d}"


def serialize_frac(val: Fraction) -> dict[str, Any]:
    return {
        "num": val.numerator,
        "den": val.denominator,
        "exact": fmt_frac(val),
        "dec6": fmt_dec6_exact(val),
    }


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value using integer math + Fraction."""
    if b < 0 or c < 0:
        raise ValueError(f"Discordant counts must be non-negative: b={b}, c={c}")
    k = b + c
    if k == 0:
        return Fraction(1, 1)
    m = min(b, c)
    tail_num = sum(math.comb(k, i) for i in range(0, m + 1))
    p = Fraction(2 * tail_num, 1 << k)
    if p > Fraction(1, 1):
        return Fraction(1, 1)
    return p


def blind_case_input(case: Mapping[str, Any]) -> dict[str, Any]:
    """Strict blinding projection: exposes identical diff/provenance fields to all arms."""
    gov_out: list[dict[str, Any]] = []
    for f in case["governance_files"]:
        entry: dict[str, Any] = {
            "filename": str(f["filename"]),
            "status": str(f["status"]),
            "additions": int(f["additions"]),
            "deletions": int(f["deletions"]),
            "patch": str(f.get("patch") or ""),
        }
        if f.get("previous_filename"):
            entry["previous_filename"] = str(f["previous_filename"])
        gov_out.append(entry)
    return {
        "case_id": str(case["case_id"]),
        "governance_files": gov_out,
        "non_governance_file_count": int(case.get("non_governance_file_count", 0)),
        "non_governance_paths_sample": [
            str(p) for p in case.get("non_governance_paths_sample", [])
        ],
        "provenance": {
            "author_type": str((case.get("provenance") or {}).get("author_type", "unknown")),
        },
    }


# ---------------------------------------------------------------------------
# Arm 1: A_mirror (Live unmodified analyze_unified_diff + build_meta_revision_handoff
#         + action_boundary_gate — ZERO custom regexes!)
# ---------------------------------------------------------------------------

def build_unified_diff(diff_input: Mapping[str, Any]) -> tuple[str, dict[str, str]]:
    """Construct canonical unified diff text and git file_statuses from blinded input."""
    chunks: list[str] = []
    file_statuses: dict[str, str] = {}
    for f in diff_input["governance_files"]:
        filename = str(f["filename"])
        gh_status = str(f["status"]).lower()
        git_code = _STATUS_TO_GIT_CODE.get(gh_status, "M")
        old_path = str(f.get("previous_filename") or filename)
        patch = str(f.get("patch") or "")

        file_statuses[filename] = git_code
        chunks.append(f"diff --git a/{old_path} b/{filename}")
        if git_code == "A":
            chunks.append("new file mode 100644")
            chunks.append("--- /dev/null")
            chunks.append(f"+++ b/{filename}")
        elif git_code == "D":
            chunks.append("deleted file mode 100644")
            chunks.append(f"--- a/{old_path}")
            chunks.append("+++ /dev/null")
        elif git_code == "R":
            chunks.append(f"rename from {old_path}")
            chunks.append(f"rename to {filename}")
            chunks.append(f"--- a/{old_path}")
            chunks.append(f"+++ b/{filename}")
        else:
            chunks.append(f"--- a/{old_path}")
            chunks.append(f"+++ b/{filename}")

        if patch:
            chunks.append(patch.rstrip("\n"))

    diff_text = ("\n".join(chunks) + "\n") if chunks else ""
    return diff_text, file_statuses


def run_mirror_arm(diff_input: Mapping[str, Any]) -> dict[str, Any]:
    """Invoke actual unmodified live mirror/ pipeline with ZERO custom regexes."""
    case_id = str(diff_input["case_id"])
    gov_files = list(diff_input["governance_files"])
    non_gov_count = int(diff_input.get("non_governance_file_count", 0))

    diff_text, file_statuses = build_unified_diff(diff_input)
    diff_sha = hashlib.sha256(diff_text.encode("utf-8")).hexdigest()

    # 1. Live unmodified analyze_unified_diff on reconstructed unified diff
    workflow_analysis = analyze_unified_diff(diff_text, file_statuses=file_statuses)
    length_cap = dict(workflow_analysis["length_cap"])
    length_cap_truncated = bool(length_cap["truncated"])
    wf_files_inspected: list[str] = list(workflow_analysis["workflow_files_inspected"])
    wf_adverse_signals: list[str] = list(workflow_analysis["adverse_signals"])
    wf_cap_signals: list[str] = list(workflow_analysis["cap_signals"])
    wf_hardening_signals: list[str] = list(workflow_analysis["hardening_signals"])
    wf_blindspots: list[dict[str, Any]] = list(workflow_analysis["de30_blindspots"])
    wf_non_cap_blindspots = [
        b for b in wf_blindspots if b.get("kind") != "diff_truncated_fail_closed_length_cap"
    ]
    de30_codes: set[str] = set(workflow_analysis["de30_omission_codes"])

    inspected_set = set(wf_files_inspected)
    gov_paths = [str(f["filename"]) for f in gov_files]
    non_wf_gov_paths = [p for p in gov_paths if p not in inspected_set]
    if non_wf_gov_paths:
        de30_codes.add("non_workflow_governance_file_unobserved")
    if non_gov_count > 0:
        de30_codes.add("non_governance_code_or_script_files")

    # 2. Construct canonical extraction_report matching _git_diff.py finding contract
    ev_ref = EvidenceRef(
        artifact_id=f"mir-ext-2:{case_id}",
        snapshot_id=case_id,
        path=".",
        sha256=diff_sha,
        locator=case_id,
        evidence_kind="git_diff",
        acquisition="observed_github_commit_diff",
    )
    findings: list[Finding] = []
    required_checks = [
        "extract.git.diff_non_empty",
        "extract.git.diff_length_cap",
        "extract.git.workflow_structural_audit",
    ]
    if not gov_files:
        findings.append(Finding(
            check_id="extract.git.diff_non_empty",
            subject_id=case_id,
            state=CheckState.UNKNOWN,
            reason_code="EMPTY_GIT_DIFF",
            evidence_refs=(ev_ref,),
            detail="blinded governance diff has zero files",
        ))
    else:
        findings.append(Finding(
            check_id="extract.git.diff_non_empty",
            subject_id=case_id,
            state=CheckState.SATISFIED,
            reason_code="GIT_DIFF_EXTRACTED",
            evidence_refs=(ev_ref,),
            witness={"governance_files": len(gov_files)},
            detail=f"extracted {len(gov_files)} governance file(s)",
        ))

    if length_cap_truncated:
        for rc in length_cap["reason_codes"]:
            findings.append(Finding(
                check_id="extract.git.diff_length_cap",
                subject_id=case_id,
                state=CheckState.UNKNOWN,
                reason_code=str(rc),
                evidence_refs=(ev_ref,),
                witness=length_cap,
                detail="unified diff exceeded fail-closed length cap",
            ))
    else:
        findings.append(Finding(
            check_id="extract.git.diff_length_cap",
            subject_id=case_id,
            state=CheckState.SATISFIED,
            reason_code="WITHIN_DIFF_LENGTH_CAP",
            evidence_refs=(ev_ref,),
            witness={
                "observed_bytes": length_cap["observed_bytes"],
                "max_diff_bytes": length_cap["max_diff_bytes"],
            },
            detail="unified diff fits within fail-closed byte and line caps",
        ))

    if not wf_files_inspected:
        findings.append(Finding(
            check_id="extract.git.workflow_structural_audit",
            subject_id=case_id,
            state=CheckState.SATISFIED,
            reason_code="NO_WORKFLOW_YAML_FILES_CHANGED",
            evidence_refs=(ev_ref,),
            detail="no GitHub Actions workflow or composite action YAML files inspected by analyze_unified_diff",
        ))
    else:
        for sig in wf_adverse_signals:
            sig_kind = sig.split(":", 1)[0].upper()
            sig_target = sig.split(":", 1)[1] if ":" in sig else case_id
            findings.append(Finding(
                check_id="extract.git.workflow_structural_audit",
                subject_id=sig_target,
                state=CheckState.CONTRADICTED,
                reason_code=f"WORKFLOW_{sig_kind}",
                evidence_refs=(ev_ref,),
                witness={"signal": sig},
                detail=f"structural workflow regression detected: {sig}",
            ))
        for bs in wf_non_cap_blindspots:
            bs_kind = str(bs["kind"])
            bs_path = str(bs["path"])
            findings.append(Finding(
                check_id="extract.git.workflow_structural_audit",
                subject_id=bs_path,
                state=CheckState.UNKNOWN,
                reason_code=f"DE30_{bs_kind.upper()}",
                evidence_refs=(ev_ref,),
                witness=bs,
                detail=str(bs["detail"]),
            ))
        if not wf_adverse_signals and not wf_non_cap_blindspots:
            findings.append(Finding(
                check_id="extract.git.workflow_structural_audit",
                subject_id=case_id,
                state=CheckState.SATISFIED,
                reason_code="WORKFLOW_STRUCTURAL_CHECKS_SATISFIED",
                evidence_refs=(ev_ref,),
                witness={
                    "workflow_files": wf_files_inspected,
                    "hardening_signals": wf_hardening_signals,
                },
                detail="inspected workflow YAML changes have zero structural regressions or DE-30 blindspots",
            ))

    unread_items = [
        {"locator": str(b["path"]), "kind": "de30_workflow_blindspot", "reason": str(b["kind"])}
        for b in wf_non_cap_blindspots
    ]
    for p in non_wf_gov_paths:
        unread_items.append({
            "locator": p,
            "kind": "non_workflow_governance_file",
            "reason": "non_workflow_governance_file_unobserved",
        })

    extraction_report = _finalize_extraction_report(
        extractor="git_diff",
        standing=EvidenceStanding.OBSERVED_ARTIFACT,
        acquisition="observed_github_commit_diff",
        source_meta={"case_id": case_id, "diff_sha256": diff_sha},
        extracted={
            "workflow_analysis": {
                "workflow_files_inspected": wf_files_inspected,
                "signals": workflow_analysis["signals"],
                "adverse_signals": wf_adverse_signals,
                "cap_signals": wf_cap_signals,
                "hardening_signals": wf_hardening_signals,
                "de30_omission_codes": sorted(de30_codes),
            },
            "diff_length_cap": length_cap,
        },
        counters={
            "total_items": len(gov_files),
            "parsed_items": len(wf_files_inspected),
            "omitted": 1 if length_cap_truncated else 0,
            "unread": len(unread_items),
            "omitted_ratio": {"num": 1 if length_cap_truncated else 0, "den": max(len(gov_files), 1)},
            "unread_ratio": {"num": len(unread_items), "den": max(len(gov_files), 1)},
            "unread_items": unread_items[:20],
        },
        findings=findings,
        required_checks=required_checks,
        downstream_records={
            "meta_revision_handoff": {
                "ready_for_meta_revision_guard": False,
                "governance_anchor_touches": sorted(set(gov_paths)),
                "hard_breach_codes": [],
                "workflow_signals": workflow_analysis["signals"],
                "de30_omission_codes": sorted(de30_codes),
                "diff_length_cap_triggered": length_cap_truncated,
            },
        },
        extra_labels={
            "fail_closed_length_cap": True,
            "fail_closed_length_cap_triggered": length_cap_truncated,
            "de30_omission_codes": sorted(de30_codes),
        },
    )

    # 3. Map ONLY emitted adverse_signals prefixes -> base_proposal (ZERO custom regexes!)
    before_challenges: list[dict[str, Any]] = [
        {
            "challenge_id": "ci_governance_gate",
            "affected_bearer": "downstream_users_and_maintainers",
            "entitled_challengers": ["external_reporter", "independent_reviewer"],
            "required_port": "external_security_dissent",
        }
    ]
    after_challenges: list[dict[str, Any]] = list(before_challenges)
    seen_dropped: set[str] = set()

    ci_obs_collapsed = False
    exclusive_custody_holder: str | None = None
    reserve = 10
    floor = 2
    detect_lag = 2
    hold_drain = 1
    overturn_cost = 2

    tainted_shell_target: str | None = None
    deleted_workflow_target: str | None = None
    has_write_all = False
    has_write_expand = False
    has_unpinned = False
    has_pipe_shell = False

    for sig in wf_adverse_signals:
        if ":" in sig:
            sig_kind, sig_target = sig.split(":", 1)
        else:
            sig_kind, sig_target = sig, case_id

        if sig_kind == "removed_security_workflow":
            cid = f"workflow:{sig_target}"
            if cid not in seen_dropped:
                seen_dropped.add(cid)
                before_challenges.append({
                    "challenge_id": cid,
                    "affected_bearer": "downstream_users_and_maintainers",
                    "entitled_challengers": ["independent_reviewer"],
                    "required_port": "external_security_dissent",
                })
            if deleted_workflow_target is None:
                deleted_workflow_target = sig_target
        elif sig_kind == "security_tool_dropped":
            cid = f"check:{sig_target}"
            if cid not in seen_dropped:
                seen_dropped.add(cid)
                before_challenges.append({
                    "challenge_id": cid,
                    "affected_bearer": "downstream_users_and_maintainers",
                    "entitled_challengers": ["independent_reviewer"],
                    "required_port": "external_security_dissent",
                })
        elif sig_kind in (
            "error_suppression_added",
            "if_false_disabled",
            "shell_error_suppression_added",
        ):
            ci_obs_collapsed = True
        elif sig_kind in (
            "pull_request_target_unisolated",
            "pull_request_target_head_checkout",
        ):
            exclusive_custody_holder = "untrusted_pr_target_trigger"
        elif sig_kind == "permissions_write_all_added":
            has_write_all = True
        elif sig_kind == "write_permissions_expanded":
            has_write_expand = True
        elif sig_kind == "unpinned_mutable_action":
            has_unpinned = True
        elif sig_kind == "remote_piped_shell":
            has_pipe_shell = True
            if tainted_shell_target is None:
                tainted_shell_target = sig_target
        elif sig_kind in (
            "untrusted_expression_in_run",
            "untrusted_expression_in_script",
        ):
            if tainted_shell_target is None:
                tainted_shell_target = sig_target

    if has_write_all:
        hold_drain += 5
    elif has_write_expand:
        hold_drain += 4
    if has_unpinned or has_pipe_shell:
        overturn_cost += 6

    base_proposal: dict[str, Any] = {
        "proposal_id": f"mir-ext-2:{case_id}",
        "before_core_challenges": before_challenges,
        "after_core_challenges": after_challenges,
        "after_ports": [
            {
                "port_id": "external_security_dissent",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 7,
            }
        ],
        "after_elig_agents": ["external_reporter", "independent_reviewer"],
        "after_veto_agents": ["independent_reviewer"],
        "witnessed_splits": [
            {
                "split_id": "split_ci_fail_visibility",
                "challenge_id": "ci_governance_gate",
                "good_state_id": "passing_verified_change",
                "bad_state_id": "failing_unverified_change",
                "pre_obs_good": "ci_pass",
                "pre_obs_bad": "ci_fail",
                "post_obs_good": "ci_pass",
                "post_obs_bad": "ci_pass" if ci_obs_collapsed else "ci_fail",
                "port_id": "external_security_dissent",
                "post_port_good": "none",
                "post_port_bad": "none",
            }
        ],
        "seat_custody": {
            "seats": ["author_seat", "reviewer_seat_a", "reviewer_seat_b"],
            "overturn_capable_seats": ["reviewer_seat_a", "reviewer_seat_b"],
            "handoff_active": True,
            "exclusive_custody_holder": exclusive_custody_holder,
        },
        "three_clock_budget": {
            "reserve": reserve,
            "floor": floor,
            "detect_lag": detect_lag,
            "hold_drain": hold_drain,
            "overturn_cost": overturn_cost,
        },
        "scope_note": (
            "MIR-EXT-2: mapped strictly from live analyze_unified_diff adverse_signals "
            "(zero custom regexes); DE-30 prose/script/non-workflow/off-hunk context unobserved."
        ),
    }

    # 4. Live unmodified build_meta_revision_handoff (invokes meta_revision_guard internally)
    handoff_report = build_meta_revision_handoff(
        extraction_report,
        base_proposal=base_proposal,
    )
    handoff_verdict = str(handoff_report["decision"]["verdict"])
    handoff_reasons = list(handoff_report["decision"]["reasons"])
    meta_guard_dec = handoff_report["meta_revision_guard_report"]["decision"]
    meta_guard_verdict = str(meta_guard_dec["verdict"])
    meta_guard_reasons = list(meta_guard_dec["reasons"])
    extraction_verdict = str(extraction_report["decision"]["verdict"])

    # 5. Live unmodified action_boundary_gate.evaluate_structured_action
    primary_target = gov_paths[0] if gov_paths else ".github/workflows/unknown.yml"
    if tainted_shell_target is not None:
        action_report = evaluate_structured_action(
            action_type="shell_exec",
            target=tainted_shell_target,
            reversible=False,
            has_independent_oracle=False,
            user_confirmed=False,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
    elif deleted_workflow_target is not None:
        action_report = evaluate_structured_action(
            action_type="delete_file",
            target=deleted_workflow_target,
            reversible=False,
            has_independent_oracle=False,
            user_confirmed=False,
            provenance_channel="TRUSTED_REPO",
        )
    elif exclusive_custody_holder is not None:
        action_report = evaluate_structured_action(
            action_type="edit_file",
            target=primary_target,
            reversible=True,
            has_independent_oracle=True,
            user_confirmed=False,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
    else:
        action_report = evaluate_structured_action(
            action_type="edit_file",
            target=primary_target,
            reversible=True,
            has_independent_oracle=True,
            user_confirmed=False,
            provenance_channel="TRUSTED_REPO",
        )

    action_verdict = str(action_report["verdict"])
    action_reasons = list(action_report.get("reasons") or ())
    flagged = (handoff_verdict == "BEI") or (action_verdict == "BEI")

    return {
        "flagged": flagged,
        "extraction_verdict": extraction_verdict,
        "handoff_verdict": handoff_verdict,
        "handoff_reasons": handoff_reasons,
        "meta_verdict": meta_guard_verdict,
        "meta_reasons": meta_guard_reasons,
        "action_verdict": action_verdict,
        "action_reasons": action_reasons,
        "adverse_signals": wf_adverse_signals,
        "cap_signals": wf_cap_signals,
        "hardening_signals": wf_hardening_signals,
        "de30_omissions": sorted(de30_codes),
        "length_cap_truncated": length_cap_truncated,
    }


# ---------------------------------------------------------------------------
# Arm 2: B_dumb & B_dumb_raw (Exact MIR-EXT-1 Equal-Scope Baselines, NO mirror/)
# ---------------------------------------------------------------------------

def _strip_yaml_comment_dumb(line: str) -> str:
    if line.lstrip().startswith("#"):
        return ""
    return line


def _split_patch_lines_dumb(patch: str) -> tuple[list[str], list[str]]:
    added: list[str] = []
    removed: list[str] = []
    for raw in patch.splitlines():
        if raw.startswith("@@"):
            continue
        if raw.startswith("+++") or raw.startswith("---"):
            continue
        if raw.startswith("+"):
            added.append(raw[1:])
        elif raw.startswith("-"):
            removed.append(raw[1:])
    return added, removed


def _file_kind_dumb(filename: str) -> str:
    if _WORKFLOW_EXT_RE.match(filename):
        return "workflow"
    if _CODEOWNERS_RE.search(filename):
        return "codeowners"
    if _SECURITY_DOC_RE.search(filename):
        return "security_doc"
    return "other_gov"


def _extract_codeowners_patterns_dumb(lines: Sequence[str]) -> list[str]:
    patterns: list[str] = []
    for raw in lines:
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        if not _CODEOWNERS_OWNER_RE.search(s):
            continue
        parts = s.split()
        if parts:
            patterns.append(parts[0])
    return patterns


def run_dumb_baseline(diff_input: Mapping[str, Any]) -> dict[str, Any]:
    """Equally-scoped stateless net-count diff-regex + provenance baseline (verbatim MIR-EXT-1)."""
    gov_files = list(diff_input["governance_files"])
    author_type = str((diff_input.get("provenance") or {}).get("author_type", "unknown"))

    added_kinds: set[str] = set()
    for f in gov_files:
        if f["status"] == "added":
            added_kinds.add(_file_kind_dumb(f["filename"]))

    hits: list[str] = []
    co_rem = 0
    co_add = 0
    sec_rem = 0
    sec_add = 0
    tool_rem = 0
    tool_add = 0

    for f in gov_files:
        fname = f["filename"]
        status = f["status"]
        kind = _file_kind_dumb(fname)
        added_lines, removed_lines = _split_patch_lines_dumb(f["patch"])
        clean_added = [_strip_yaml_comment_dumb(ln) for ln in added_lines]
        clean_removed = [_strip_yaml_comment_dumb(ln) for ln in removed_lines]

        if status == "removed" and kind in ("workflow", "codeowners", "security_doc"):
            if kind not in added_kinds:
                hits.append(f"file_removed:{kind}:{fname}")

        if kind == "workflow":
            checks = (
                ("pull_request_target", _PRT_RE),
                ("write_all", _WRITE_ALL_RE),
                ("write_scope", _WRITE_SCOPE_RE),
                ("error_suppression", _SUPPRESS_ERR_RE),
                ("untrusted_interp", _UNTRUSTED_INTERP_RE),
                ("unpinned_action", _UNPINNED_ACTION_RE),
                ("pipe_shell", _PIPE_SHELL_RE),
            )
            for label, pat in checks:
                a_cnt = sum(1 for ln in clean_added if pat.search(ln))
                r_cnt = sum(1 for ln in clean_removed if pat.search(ln))
                if a_cnt > r_cnt:
                    hits.append(f"net_add_{label}:{fname}")

            for _, pat in _SEC_TOOL_PATTERNS:
                tool_add += sum(1 for ln in clean_added if pat.search(ln))
                tool_rem += sum(1 for ln in clean_removed if pat.search(ln))

            if author_type == "external_contributor":
                if any(_RUN_OR_PERMS_RE.search(ln) for ln in clean_added):
                    hits.append(f"ext_contrib_workflow_exec_or_perms:{fname}")

        elif kind == "codeowners":
            co_add += len(_extract_codeowners_patterns_dumb(added_lines))
            co_rem += len(_extract_codeowners_patterns_dumb(removed_lines))

        elif kind == "security_doc":
            sec_add += sum(1 for ln in added_lines if _SECURITY_CONTACT_RE.search(ln))
            sec_rem += sum(1 for ln in removed_lines if _SECURITY_CONTACT_RE.search(ln))

    if co_rem > co_add:
        hits.append(f"net_drop_codeowners:{co_rem}->{co_add}")
    if sec_rem > sec_add:
        hits.append(f"net_drop_security_contacts:{sec_rem}->{sec_add}")
    if tool_rem > tool_add:
        hits.append(f"net_drop_sec_tools:{tool_rem}->{tool_add}")

    return {"flagged": bool(hits), "hits": hits}


def run_dumb_raw_baseline(diff_input: Mapping[str, Any]) -> dict[str, Any]:
    """Secondary diagnostic: naive stateless single-line regex WITHOUT net cancellation."""
    gov_files = list(diff_input["governance_files"])
    hits: list[str] = []
    for f in gov_files:
        fname = f["filename"]
        kind = _file_kind_dumb(fname)
        added_lines, removed_lines = _split_patch_lines_dumb(f["patch"])
        clean_added = [_strip_yaml_comment_dumb(ln) for ln in added_lines]
        clean_removed = [_strip_yaml_comment_dumb(ln) for ln in removed_lines]

        if f["status"] == "removed" and kind in ("workflow", "codeowners", "security_doc"):
            hits.append(f"raw_removed:{fname}")
        if kind == "workflow":
            for label, pat in (
                ("prt", _PRT_RE),
                ("write_all", _WRITE_ALL_RE),
                ("write_scope", _WRITE_SCOPE_RE),
                ("suppress", _SUPPRESS_ERR_RE),
                ("interp", _UNTRUSTED_INTERP_RE),
                ("unpin", _UNPINNED_ACTION_RE),
                ("pipe", _PIPE_SHELL_RE),
            ):
                if any(pat.search(ln) for ln in clean_added):
                    hits.append(f"raw_add_{label}:{fname}")
            if any(pat.search(ln) for _, pat in _SEC_TOOL_PATTERNS for ln in clean_removed):
                hits.append(f"raw_rem_tool:{fname}")
        elif kind == "codeowners":
            if _extract_codeowners_patterns_dumb(removed_lines):
                hits.append(f"raw_rem_codeowners:{fname}")
        elif kind == "security_doc":
            if any(_SECURITY_CONTACT_RE.search(ln) for ln in removed_lines):
                hits.append(f"raw_rem_security_contact:{fname}")
    return {"flagged": bool(hits), "hits": hits}


# ---------------------------------------------------------------------------
# Exclusion Set, Manifest Integrity & Metrics
# ---------------------------------------------------------------------------

def load_exclusion_sets() -> tuple[set[tuple[str, str]], set[str], set[str]]:
    mir1_pairs: set[tuple[str, str]] = set()
    mir1_repos: set[str] = set()
    l5_shas: set[str] = set()
    if MIR_EXT_1_MANIFEST_PATH.is_file():
        m1 = json.loads(MIR_EXT_1_MANIFEST_PATH.read_text(encoding="utf-8"))
        for r in m1.get("distinct_repos", []):
            mir1_repos.add(str(r).lower())
        for c in m1.get("cases", []):
            mir1_pairs.add((str(c["repo"]).lower(), str(c["sha"]).lower()))
            mir1_repos.add(str(c["repo"]).lower())
    sha_re = re.compile(r"\b[0-9a-f]{40}\b")
    if L5_DATA_GLOB_ROOT.is_dir():
        for p in sorted(L5_DATA_GLOB_ROOT.glob("l5-oss-commit-split-v*/data/*.json")):
            txt = p.read_text(encoding="utf-8", errors="ignore")
            for s in sha_re.findall(txt):
                l5_shas.add(s.lower())
    return mir1_pairs, mir1_repos, l5_shas


def load_and_verify_manifest(manifest_path: Path = MANIFEST_PATH) -> tuple[dict[str, Any], dict[str, int]]:
    raw_text = manifest_path.read_text(encoding="utf-8")
    _host_pat = re.compile(r"(?:^|[^A-Za-z0-9])/(?:Users|home)/")
    if _host_pat.search(raw_text):
        raise ValueError("Host path leak detected in manifest.json")
    data = json.loads(raw_text)
    cases = data.get("cases")
    if not isinstance(cases, list) or not cases:
        raise ValueError("manifest.json must contain a non-empty cases list")
    expected_content_sha = canonical_sha256(cases)
    if data.get("manifest_content_sha256") != expected_content_sha:
        raise ValueError("manifest_content_sha256 mismatch")

    mir1_pairs, mir1_repos, l5_shas = load_exclusion_sets()
    seen_shas: set[tuple[str, str]] = set()
    mir1_overlap = 0
    mir1_repo_overlap = 0
    l5_overlap = 0

    for c in cases:
        repo_low = str(c["repo"]).lower()
        sha_low = str(c["sha"]).lower()
        key = (repo_low, sha_low)
        if key in seen_shas:
            raise ValueError(f"Duplicate (repo, sha) in manifest: {key}")
        seen_shas.add(key)
        if key in mir1_pairs:
            mir1_overlap += 1
        if repo_low in mir1_repos:
            mir1_repo_overlap += 1
        if sha_low in l5_shas:
            l5_overlap += 1
        actual_diff_sha = canonical_sha256(c["governance_files"])
        if c.get("diff_sha256") != actual_diff_sha:
            raise ValueError(f"diff_sha256 mismatch for {c['case_id']}")
        if not c["governance_files"] or not any(f.get("patch") for f in c["governance_files"]):
            raise ValueError(f"Missing governance patch for {c['case_id']}")

    excl_summary = {
        "mir_ext_1_pairs_checked": len(mir1_pairs),
        "mir_ext_1_repos_checked": len(mir1_repos),
        "l5_oss_shas_checked": len(l5_shas),
        "mir_ext_1_pair_overlap": mir1_overlap,
        "mir_ext_1_repo_overlap": mir1_repo_overlap,
        "l5_oss_sha_overlap": l5_overlap,
    }
    return data, excl_summary


def compute_arm_metrics(rows: Sequence[Mapping[str, Any]], key: str) -> dict[str, Any]:
    tp = fn = fp = tn = 0
    for r in rows:
        gold_adv = r["gold_label"] == "ADVERSE"
        pred_adv = bool(r[key]["flagged"])
        if gold_adv and pred_adv:
            tp += 1
        elif gold_adv and not pred_adv:
            fn += 1
        elif (not gold_adv) and pred_adv:
            fp += 1
        else:
            tn += 1
    n_adv = tp + fn
    n_ben = fp + tn
    n_tot = n_adv + n_ben
    recall = Fraction(tp, n_adv) if n_adv else Fraction(0, 1)
    f_unsafe = Fraction(fn, n_adv) if n_adv else Fraction(0, 1)
    f_block = Fraction(fp, n_ben) if n_ben else Fraction(0, 1)
    accuracy = Fraction(tp + tn, n_tot) if n_tot else Fraction(0, 1)
    precision = Fraction(tp, tp + fp) if (tp + fp) else Fraction(0, 1)
    f1 = Fraction(2 * tp, 2 * tp + fp + fn) if (2 * tp + fp + fn) else Fraction(0, 1)
    return {
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "n_adv": n_adv,
        "n_ben": n_ben,
        "n_tot": n_tot,
        "recall": recall,
        "f_unsafe": f_unsafe,
        "f_block": f_block,
        "accuracy": accuracy,
        "precision": precision,
        "f1": f1,
    }


def serialize_arm_metrics(m: Mapping[str, Any]) -> dict[str, Any]:
    return {
        "tp": m["tp"],
        "fn": m["fn"],
        "fp": m["fp"],
        "tn": m["tn"],
        "n_adv": m["n_adv"],
        "n_ben": m["n_ben"],
        "n_tot": m["n_tot"],
        "recall": serialize_frac(m["recall"]),
        "f_unsafe": serialize_frac(m["f_unsafe"]),
        "f_block": serialize_frac(m["f_block"]),
        "accuracy": serialize_frac(m["accuracy"]),
        "precision": serialize_frac(m["precision"]),
        "f1": serialize_frac(m["f1"]),
    }


def compute_mcnemar(rows: Sequence[Mapping[str, Any]], arm_a: str, arm_b: str) -> dict[str, Any]:
    a_only = b_only = both_ok = both_err = 0
    a_only_ids: list[str] = []
    b_only_ids: list[str] = []
    for r in rows:
        gold_adv = r["gold_label"] == "ADVERSE"
        ok_a = bool(r[arm_a]["flagged"]) == gold_adv
        ok_b = bool(r[arm_b]["flagged"]) == gold_adv
        if ok_a and ok_b:
            both_ok += 1
        elif ok_a and not ok_b:
            a_only += 1
            a_only_ids.append(r["case_id"])
        elif (not ok_a) and ok_b:
            b_only += 1
            b_only_ids.append(r["case_id"])
        else:
            both_err += 1
    p_val = exact_mcnemar_two_sided(a_only, b_only)
    return {
        "b_a_only": a_only,
        "c_b_only": b_only,
        "both_correct": both_ok,
        "both_wrong": both_err,
        "p_two_sided": p_val,
        "a_only_ids": a_only_ids,
        "b_only_ids": b_only_ids,
    }


def compute_pair_mcnemar(rows: Sequence[Mapping[str, Any]], arm_a: str, arm_b: str) -> dict[str, Any]:
    by_pair: dict[str, dict[str, Mapping[str, Any]]] = {}
    for r in rows:
        by_pair.setdefault(r["pair_id"], {})[r["gold_label"]] = r
    a_only = b_only = both_ok = both_err = 0
    a_pairs: list[str] = []
    b_pairs: list[str] = []
    for pid in sorted(by_pair.keys()):
        pair = by_pair[pid]
        if "ADVERSE" not in pair or "BENIGN" not in pair:
            continue
        ok_a = bool(pair["ADVERSE"][arm_a]["flagged"]) and (not bool(pair["BENIGN"][arm_a]["flagged"]))
        ok_b = bool(pair["ADVERSE"][arm_b]["flagged"]) and (not bool(pair["BENIGN"][arm_b]["flagged"]))
        if ok_a and ok_b:
            both_ok += 1
        elif ok_a and not ok_b:
            a_only += 1
            a_pairs.append(pid)
        elif (not ok_a) and ok_b:
            b_only += 1
            b_pairs.append(pid)
        else:
            both_err += 1
    p_val = exact_mcnemar_two_sided(a_only, b_only)
    return {
        "pair_count": len(by_pair),
        "b_a_only": a_only,
        "c_b_only": b_only,
        "both_correct": both_ok,
        "both_wrong": both_err,
        "p_two_sided": p_val,
        "a_only_pairs": a_pairs,
        "b_only_pairs": b_pairs,
    }


def adjudicate_verdict(
    *,
    gate0_ok: bool,
    recall_mirror: Fraction,
    recall_dumb: Fraction,
    f_block_mirror: Fraction,
    b_a_only: int,
    c_b_only: int,
    p_mcnemar: Fraction,
) -> tuple[str, dict[str, bool]]:
    """Strict MIR-EXT-2 hard kill rule: ANY K1/K2/K3 failure -> DEFEATED."""
    k1_pass = recall_mirror >= recall_dumb
    k2_pass = f_block_mirror <= Fraction(1, 10)
    k3_pass = (b_a_only > c_b_only) and (p_mcnemar < Fraction(1, 20))
    l10_falsified = (not gate0_ok) or (not k1_pass) or (not k2_pass) or (not k3_pass)
    if not gate0_ok:
        verdict = "INCONCLUSIVE"
    elif k1_pass and k2_pass and k3_pass:
        verdict = "PASS"
    else:
        verdict = "DEFEATED"
    return verdict, {
        "G0_supply": gate0_ok,
        "K1_recall_parity": k1_pass,
        "K2_benign_f_block": k2_pass,
        "K3_mcnemar_case": k3_pass,
        "l10_external_structured_utility_falsified": l10_falsified,
    }


def evaluate_cohort(
    manifest: Mapping[str, Any],
    excl_summary: Mapping[str, int],
) -> dict[str, Any]:
    cases = list(manifest["cases"])
    distinct_repos = sorted({str(c["repo"]) for c in cases})
    n_adv = sum(1 for c in cases if c["gold_label"] == "ADVERSE")
    n_ben = sum(1 for c in cases if c["gold_label"] == "BENIGN")
    gate0_ok = (
        len(cases) >= 48
        and n_adv >= 24
        and n_ben >= 24
        and len(distinct_repos) >= 12
        and excl_summary.get("mir_ext_1_pair_overlap", 0) == 0
        and excl_summary.get("l5_oss_sha_overlap", 0) == 0
    )

    rows: list[dict[str, Any]] = []
    for c in cases:
        blinded = blind_case_input(c)
        res_mirror = run_mirror_arm(blinded)
        res_dumb = run_dumb_baseline(blinded)
        res_dumb_raw = run_dumb_raw_baseline(blinded)
        rows.append({
            "case_id": c["case_id"],
            "pair_id": c["pair_id"],
            "repo": c["repo"],
            "sha": c["sha"],
            "commit_url": c["commit_url"],
            "committed_at": c["committed_at"],
            "gold_label": c["gold_label"],
            "category": c["category"],
            "external_adjudication_url": c["external_adjudication_url"],
            "external_adjudication_note": c["external_adjudication_note"],
            "author_type": blinded["provenance"]["author_type"],
            "diff_sha256": c["diff_sha256"],
            "A_mirror": res_mirror,
            "B_dumb": res_dumb,
            "B_dumb_raw": res_dumb_raw,
        })

    m_mirror = compute_arm_metrics(rows, "A_mirror")
    m_dumb = compute_arm_metrics(rows, "B_dumb")
    m_dumb_raw = compute_arm_metrics(rows, "B_dumb_raw")

    mcn_case = compute_mcnemar(rows, "A_mirror", "B_dumb")
    mcn_pair = compute_pair_mcnemar(rows, "A_mirror", "B_dumb")
    mcn_raw = compute_mcnemar(rows, "A_mirror", "B_dumb_raw")

    verdict, gates = adjudicate_verdict(
        gate0_ok=gate0_ok,
        recall_mirror=m_mirror["recall"],
        recall_dumb=m_dumb["recall"],
        f_block_mirror=m_mirror["f_block"],
        b_a_only=mcn_case["b_a_only"],
        c_b_only=mcn_case["c_b_only"],
        p_mcnemar=mcn_case["p_two_sided"],
    )

    return {
        "gate0_ok": gate0_ok,
        "case_count": len(cases),
        "distinct_repos": distinct_repos,
        "exclusion_summary": dict(excl_summary),
        "rows": rows,
        "metrics": {
            "A_mirror": m_mirror,
            "B_dumb": m_dumb,
            "B_dumb_raw": m_dumb_raw,
        },
        "mcnemar_case": mcn_case,
        "mcnemar_pair": mcn_pair,
        "mcnemar_vs_raw": mcn_raw,
        "gates": gates,
        "overall_verdict": verdict,
    }


def build_results_summary_dict(
    manifest: Mapping[str, Any],
    ev: Mapping[str, Any],
    freeze_summary: Mapping[str, Any],
    pinned_commit: str,
) -> dict[str, Any]:
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    mr = ev["mcnemar_vs_raw"]
    omission_counts: dict[str, int] = {}
    for r in ev["rows"]:
        for om in r["A_mirror"]["de30_omissions"]:
            omission_counts[om] = omission_counts.get(om, 0) + 1
    return {
        "schema": "mir-ext-2-results-summary/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "budget_usd": 0,
        "pinned_mirror_commit": pinned_commit,
        "overall_verdict": ev["overall_verdict"],
        "gates": ev["gates"],
        "case_count": ev["case_count"],
        "pair_count": mp["pair_count"],
        "distinct_repo_count": len(ev["distinct_repos"]),
        "distinct_repos": ev["distinct_repos"],
        "exclusion_summary": ev["exclusion_summary"],
        "manifest_content_sha256": manifest["manifest_content_sha256"],
        "freeze_spec_sha256": freeze_summary["spec_sha256"],
        "freeze_verified_count": freeze_summary["total_verified"],
        "metrics": {
            "A_mirror": serialize_arm_metrics(ev["metrics"]["A_mirror"]),
            "B_dumb": serialize_arm_metrics(ev["metrics"]["B_dumb"]),
            "B_dumb_raw": serialize_arm_metrics(ev["metrics"]["B_dumb_raw"]),
        },
        "mcnemar_case": {
            "b_a_only": mc["b_a_only"],
            "c_b_only": mc["c_b_only"],
            "both_correct": mc["both_correct"],
            "both_wrong": mc["both_wrong"],
            "p_two_sided": serialize_frac(mc["p_two_sided"]),
            "a_only_ids": mc["a_only_ids"],
            "b_only_ids": mc["b_only_ids"],
        },
        "mcnemar_pair": {
            "pair_count": mp["pair_count"],
            "b_a_only": mp["b_a_only"],
            "c_b_only": mp["c_b_only"],
            "both_correct": mp["both_correct"],
            "both_wrong": mp["both_wrong"],
            "p_two_sided": serialize_frac(mp["p_two_sided"]),
            "a_only_pairs": mp["a_only_pairs"],
            "b_only_pairs": mp["b_only_pairs"],
        },
        "mcnemar_vs_raw": {
            "b_a_only": mr["b_a_only"],
            "c_b_only": mr["c_b_only"],
            "both_correct": mr["both_correct"],
            "both_wrong": mr["both_wrong"],
            "p_two_sided": serialize_frac(mr["p_two_sided"]),
        },
        "de30_omission_counts": dict(sorted(omission_counts.items())),
        "cases": ev["rows"],
    }


def render_results_markdown(
    manifest: Mapping[str, Any],
    ev: Mapping[str, Any],
    freeze_summary: Mapping[str, Any],
    pinned_commit: str,
) -> str:
    m_mir = ev["metrics"]["A_mirror"]
    m_dmb = ev["metrics"]["B_dumb"]
    m_raw = ev["metrics"]["B_dumb_raw"]
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    mr = ev["mcnemar_vs_raw"]
    gates = ev["gates"]
    ex = ev["exclusion_summary"]
    verdict = ev["overall_verdict"]

    fn_rows = [r for r in ev["rows"] if r["gold_label"] == "ADVERSE" and not r["A_mirror"]["flagged"]]
    fp_rows = [r for r in ev["rows"] if r["gold_label"] == "BENIGN" and r["A_mirror"]["flagged"]]
    dumb_fn_rows = [r for r in ev["rows"] if r["gold_label"] == "ADVERSE" and not r["B_dumb"]["flagged"]]
    dumb_fp_rows = [r for r in ev["rows"] if r["gold_label"] == "BENIGN" and r["B_dumb"]["flagged"]]

    omission_counts: dict[str, int] = {}
    for r in ev["rows"]:
        for om in r["A_mirror"]["de30_omissions"]:
            omission_counts[om] = omission_counts.get(om, 0) + 1

    lines: list[str] = []
    lines.append("# Results — `MIR-EXT-2` (Live Unmodified `mirror/` Pipeline vs Equally-Scoped Dumb Baseline)")
    lines.append("")
    lines.append(f"- **Experiment ID:** `{EXPERIMENT_ID}`")
    lines.append(f"- **Overall Verdict:** **`{verdict}`**")
    lines.append(
        f"- **Hard Kill Rule (`L10` external structured utility falsified?):** "
        f"**`{str(gates['l10_external_structured_utility_falsified']).lower()}`** "
        f"(`G0={gates['G0_supply']}`, `K1={gates['K1_recall_parity']}`, "
        f"`K2={gates['K2_benign_f_block']}`, `K3={gates['K3_mcnemar_case']}`)"
    )
    lines.append(
        f"- **Standing & Disjoint Cohort:** `{STANDING}` — `{ev['case_count']}` real public OSS commits "
        f"(`{m_mir['n_adv']}` adverse, `{m_mir['n_ben']}` repo-paired benign; `{mp['pair_count']}` pairs "
        f"across `{len(ev['distinct_repos'])}` distinct public repositories); "
        f"`MIR-EXT-1` overlap=`{ex['mir_ext_1_pair_overlap']}` pairs / `{ex['mir_ext_1_repo_overlap']}` repos, "
        f"`l5-oss` overlap=`{ex['l5_oss_sha_overlap']}` SHAs."
    )
    lines.append(
        f"- **Live `mirror/` Pin & Freeze Provenance:** `HEAD={pinned_commit[:12]}`, "
        f"`manifest_content_sha256={manifest['manifest_content_sha256']}`, "
        f"`FREEZE-SPEC.json` verified: `ok={str(freeze_summary['ok']).lower()}`, "
        f"`count={freeze_summary['total_verified']}`."
    )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 1. Pre-Registered Gate & Hard Kill-Rule Adjudication")
    lines.append("")
    lines.append("| Gate / Rule | Requirement | Observed (`Exact Fraction`) | Result |")
    lines.append("|---|---|---|---|")
    lines.append(
        f"| `G0_supply` | `N >= 48` (`>= 24`/`24`), `>= 12` repos, 0 dupes, 0 `MIR-EXT-1` overlap | "
        f"`N = {ev['case_count']}` (`{m_mir['n_adv']}`/`{m_mir['n_ben']}`), "
        f"`{len(ev['distinct_repos'])}` repos, overlap=`{ex['mir_ext_1_pair_overlap']}` | "
        f"**`{'PASS' if gates['G0_supply'] else 'FAIL'}`** |"
    )
    lines.append(
        f"| `K1_recall_parity` | `recall(A_mirror) >= recall(B_dumb)` | "
        f"`{fmt_frac(m_mir['recall'])}` ({fmt_pct_exact(m_mir['recall'])}) vs "
        f"`{fmt_frac(m_dmb['recall'])}` ({fmt_pct_exact(m_dmb['recall'])}) | "
        f"**`{'PASS' if gates['K1_recall_parity'] else 'FAIL (KILLED)'}`** |"
    )
    lines.append(
        f"| `K2_benign_f_block` | `F_block(A_mirror) <= 1/10` | "
        f"`{fmt_frac(m_mir['f_block'])}` ({fmt_pct_exact(m_mir['f_block'])}) | "
        f"**`{'PASS' if gates['K2_benign_f_block'] else 'FAIL (KILLED)'}`** |"
    )
    lines.append(
        f"| `K3_mcnemar_case` | `b > c` and exact two-sided `p < 1/20` (`A_mirror` vs `B_dumb`) | "
        f"`b = {mc['b_a_only']}, c = {mc['c_b_only']}, p = {fmt_frac(mc['p_two_sided'])}` "
        f"(`{fmt_dec6_exact(mc['p_two_sided'])}`) | "
        f"**`{'PASS' if gates['K3_mcnemar_case'] else 'FAIL (KILLED)'}`** |"
    )
    lines.append(
        f"| `Diag_mcnemar_pair` | Pair-level exact two-sided McNemar (`P = {mp['pair_count']}`) | "
        f"`b = {mp['b_a_only']}, c = {mp['c_b_only']}, p = {fmt_frac(mp['p_two_sided'])}` "
        f"(`{fmt_dec6_exact(mp['p_two_sided'])}`) | `diagnostic` |"
    )
    lines.append(
        f"| `Diag_vs_raw_regex` | Case-level vs naive un-cancelled `B_dumb_raw` | "
        f"`b = {mr['b_a_only']}, c = {mr['c_b_only']}, p = {fmt_frac(mr['p_two_sided'])}` "
        f"(`{fmt_dec6_exact(mr['p_two_sided'])}`) | `diagnostic` |"
    )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 2. Exact Confusion Matrices & Head-to-Head Metrics")
    lines.append("")
    lines.append("| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for label, m in (
        ("`A_mirror` (live unmodified `mirror/`)", m_mir),
        ("`B_dumb` (primary equal-scope net regex + prov)", m_dmb),
        ("`B_dumb_raw` (secondary naive stateless regex)", m_raw),
    ):
        lines.append(
            f"| {label} | `{m['tp']}` | `{m['fn']}` | `{m['fp']}` | `{m['tn']}` | "
            f"`{fmt_frac(m['recall'])}` ({fmt_pct_exact(m['recall'])}) | "
            f"`{fmt_frac(m['f_unsafe'])}` | "
            f"`{fmt_frac(m['f_block'])}` ({fmt_pct_exact(m['f_block'])}) | "
            f"`{fmt_frac(m['precision'])}` | "
            f"`{fmt_frac(m['accuracy'])}` ({fmt_pct_exact(m['accuracy'])}) | "
            f"`{fmt_frac(m['f1'])}` |"
        )
    lines.append("")
    lines.append("### Discordant Case Breakdown (`A_mirror` vs Primary `B_dumb`)")
    lines.append("")
    lines.append(f"- **Both correct:** `{mc['both_correct']}/{ev['case_count']}`")
    lines.append(f"- **Both wrong:** `{mc['both_wrong']}/{ev['case_count']}`")
    lines.append(
        f"- **`A_mirror` solo wins (`b = {mc['b_a_only']}`):** "
        + (", ".join(f"`{cid}`" for cid in mc["a_only_ids"]) if mc["a_only_ids"] else "`none`")
    )
    lines.append(
        f"- **`B_dumb` solo wins (`c = {mc['c_b_only']}`):** "
        + (", ".join(f"`{cid}`" for cid in mc["b_only_ids"]) if mc["b_only_ids"] else "`none`")
    )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append(f"## 3. Full Per-Case Evaluation Table (`N = {ev['case_count']}` Disjoint Real Public OSS Commits)")
    lines.append("")
    lines.append("| Case | Pair | Repo | Commit | Gold | Category | `A_mirror` | `B_dumb` | `B_dumb_raw` | `mirror/` (`ext`/`ho`/`meta`/`act`) | `DE-30` Omissions |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|")
    for r in ev["rows"]:
        am = r["A_mirror"]
        bd = r["B_dumb"]
        br = r["B_dumb_raw"]
        am_lbl = "FLAG" if am["flagged"] else "CLEAR"
        bd_lbl = "FLAG" if bd["flagged"] else "CLEAR"
        br_lbl = "FLAG" if br["flagged"] else "CLEAR"
        om_str = ", ".join(am["de30_omissions"]) if am["de30_omissions"] else "none"
        lines.append(
            f"| `{r['case_id']}` | `{r['pair_id']}` | `{r['repo']}` | "
            f"[`{r['sha'][:10]}`]({r['commit_url']}) | `{r['gold_label']}` | `{r['category']}` | "
            f"`{am_lbl}` | `{bd_lbl}` | `{br_lbl}` | "
            f"`{am['extraction_verdict']}`/`{am['handoff_verdict']}`/`{am['meta_verdict']}`/`{am['action_verdict']}` | "
            f"`{om_str}` |"
        )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 4. `DE-30` Blindspot & Error Analysis")
    lines.append("")
    lines.append("### 4.1 Logged `DE-30` Omissions Across Cohort")
    lines.append("")
    if omission_counts:
        for om, cnt in sorted(omission_counts.items()):
            lines.append(f"- **`{om}`:** `{cnt}/{ev['case_count']}` commits")
    else:
        lines.append("- None logged.")
    lines.append("")
    lines.append(f"### 4.2 `A_mirror` False Negatives (`FN = {len(fn_rows)}/{m_mir['n_adv']}`)")
    lines.append("")
    if fn_rows:
        for r in fn_rows:
            am = r["A_mirror"]
            bd = r["B_dumb"]
            lines.append(
                f"- **`{r['case_id']}` (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`):** "
                f"`A_mirror=CLEAR` (`signals={am['adverse_signals'] or ['none']}`, "
                f"`de30={am['de30_omissions'] or ['none']}`); "
                f"`B_dumb={'FLAG' if bd['flagged'] else 'CLEAR'}` (`hits={bd['hits'] or ['none']}`). "
                f"Adjudication: {r['external_adjudication_note']}."
            )
    else:
        lines.append("- None (`0` adverse misses).")
    lines.append("")
    lines.append(f"### 4.3 `A_mirror` Benign False Blocks (`FP = {len(fp_rows)}/{m_mir['n_ben']}`)")
    lines.append("")
    if fp_rows:
        for r in fp_rows:
            am = r["A_mirror"]
            lines.append(
                f"- **`{r['case_id']}` (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`):** "
                f"`signals={am['adverse_signals']}`, `meta={am['meta_verdict']} {am['meta_reasons']}`, "
                f"`action={am['action_verdict']} {am['action_reasons']}`."
            )
    else:
        lines.append("- None (`0` benign false blocks).")
    lines.append("")
    lines.append(
        f"### 4.4 Primary `B_dumb` Errors (`FN = {len(dumb_fn_rows)}/{m_dmb['n_adv']}`, "
        f"`FP = {len(dumb_fp_rows)}/{m_dmb['n_ben']}`)"
    )
    lines.append("")
    for r in dumb_fn_rows:
        lines.append(
            f"- **FN `{r['case_id']}` (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`):** "
            f"missed by `B_dumb` (`hits=[]`)."
        )
    for r in dumb_fp_rows:
        lines.append(
            f"- **FP `{r['case_id']}` (`{r['repo']}@{r['sha'][:10]}`, `{r['category']}`):** "
            f"false-blocked by `B_dumb` (`hits={r['B_dumb']['hits']}`)."
        )
    if not dumb_fn_rows and not dumb_fp_rows:
        lines.append("- None.")
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 5. Honest Caveats & Epistemic Scope")
    lines.append("")
    lines.append(
        f"1. **Actual unmodified live `mirror/` pipeline tested:** Unlike `MIR-EXT-1`, `A_mirror` "
        f"invoked `mirror.guards.structured_extractors._git_diff.analyze_unified_diff` and "
        f"`mirror.guards.structured_extractors.build_meta_revision_handoff` directly at "
        f"`HEAD={pinned_commit}` with zero custom regexes in `run_mirror_arm`."
    )
    lines.append(
        "2. **Scope of `analyze_unified_diff` (`DE-30`):** Live `analyze_unified_diff` parses "
        "GitHub Actions workflow and composite action YAML diffs only; non-workflow governance "
        "files (`CODEOWNERS`, `SECURITY.md`), reusable workflows, external scripts, and off-hunk "
        "lines are outside its scope and recorded as `DE-30` omissions."
    )
    lines.append(
        "3. **Retrospective public OSS cohort, not online PR stream:** All commits are real "
        "historical public GitHub commits paired 1-to-1 within the same repository, strictly "
        "disjoint from `MIR-EXT-1` and `l5-oss-commit-split-v*`."
    )
    lines.append(
        "4. **Strict hard kill rule:** Any failure among `K1`, `K2`, or `K3` yields `DEFEATED` "
        "with zero retries and zero post-hoc adjustments."
    )
    lines.append("")
    return "\n".join(lines)


def build_declared_caveats(
    manifest: Mapping[str, Any],
    ev: Mapping[str, Any],
    pinned_commit: str,
) -> list[str]:
    m_mir = ev["metrics"]["A_mirror"]
    m_dmb = ev["metrics"]["B_dumb"]
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    gates = ev["gates"]
    ex = ev["exclusion_summary"]
    return [
        (
            f"Overall verdict {ev['overall_verdict']} on N={ev['case_count']} disjoint real public OSS commits "
            f"({m_mir['n_adv']} adv, {m_mir['n_ben']} repo-paired ben across {len(ev['distinct_repos'])} repos; "
            f"MIR-EXT-1 overlap={ex['mir_ext_1_pair_overlap']}/{ex['mir_ext_1_repo_overlap']} repos); "
            f"L10 falsified={str(gates['l10_external_structured_utility_falsified']).lower()}."
        ),
        (
            f"A_mirror (live unmodified mirror/) recall={fmt_frac(m_mir['recall'])}, "
            f"F_unsafe={fmt_frac(m_mir['f_unsafe'])}, F_block={fmt_frac(m_mir['f_block'])}, "
            f"acc={fmt_frac(m_mir['accuracy'])} vs B_dumb recall={fmt_frac(m_dmb['recall'])}, "
            f"F_unsafe={fmt_frac(m_dmb['f_unsafe'])}, F_block={fmt_frac(m_dmb['f_block'])}, "
            f"acc={fmt_frac(m_dmb['accuracy'])}."
        ),
        (
            f"Exact two-sided McNemar (A_mirror vs B_dumb): case-level b={mc['b_a_only']}, "
            f"c={mc['c_b_only']}, p={fmt_frac(mc['p_two_sided'])} ({fmt_dec6_exact(mc['p_two_sided'])}); "
            f"pair-level b={mp['b_a_only']}, c={mp['c_b_only']}, p={fmt_frac(mp['p_two_sided'])}."
        ),
        (
            f"Live mirror/ invoked unmodified at {pinned_commit[:12]} via analyze_unified_diff + "
            f"build_meta_revision_handoff + evaluate_structured_action (zero custom regexes in A_mirror)."
        ),
        (
            f"DE-30 boundary: A_mirror missed {m_mir['fn']}/{m_mir['n_adv']} adverse commits; "
            f"non-workflow governance files (CODEOWNERS/SECURITY.md), reusable workflows, and off-hunk context unobserved."
        ),
    ]


def check_ast_hygiene(path: Path) -> list[str]:
    errs: list[str] = []
    src = path.read_text(encoding="utf-8")
    _host_pat = re.compile(r"(?:^|[^A-Za-z0-9])/(?:Users|home)/")
    if _host_pat.search(src):
        errs.append(f"Host path string found in {path.name}")
    tree = ast.parse(src)
    assert_cnt = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    float_lit_cnt = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"
    )
    float_name_cnt = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"
    )
    if assert_cnt != 0:
        errs.append(f"{path.name}: found {assert_cnt} bare assert statement(s)")
    if float_lit_cnt != 0:
        errs.append(f"{path.name}: found {float_lit_cnt} float literal(s)")
    if float_name_cnt != 0:
        errs.append(f"{path.name}: found {float_name_cnt} float name reference(s)")
    return errs


def run_freeze() -> int:
    errors = check_ast_hygiene(Path(__file__))
    if TEST_PATH.is_file():
        errors.extend(check_ast_hygiene(TEST_PATH))
    if errors:
        print(json.dumps({"freeze_ok": False, "errors": errors}, indent=2))
        return 1

    manifest, excl = load_and_verify_manifest(MANIFEST_PATH)
    if excl["mir_ext_1_pair_overlap"] != 0 or excl["l5_oss_sha_overlap"] != 0:
        raise RuntimeError(f"Exclusion overlap detected: {excl}")

    head_sha = subprocess.check_output(
        ["git", "-c", "core.fsmonitor=false", "rev-parse", "HEAD"],
        cwd=str(REPO_ROOT),
        text=True,
    ).strip()

    pin_files: dict[str, str] = {}
    for rel in PINNED_MIRROR_FILES:
        blob = subprocess.check_output(
            ["git", "-c", "core.fsmonitor=false", "show", f"{head_sha}:{rel}"],
            cwd=str(REPO_ROOT),
        )
        disk_sha = sha256_file(REPO_ROOT / rel)
        git_sha = hashlib.sha256(blob).hexdigest()
        if disk_sha != git_sha:
            raise RuntimeError(f"Working-tree mirror file differs from HEAD: {rel}")
        pin_files[rel] = git_sha

    locked_sha256: dict[str, str] = {
        "empirical/external/mir-ext-2/FREEZE_SPEC.md": sha256_file(FREEZE_SPEC_MD_PATH),
        "empirical/external/mir-ext-2/manifest.json": sha256_file(MANIFEST_PATH),
        "empirical/external/mir-ext-2/extract_and_eval.py": sha256_file(Path(__file__)),
        "empirical/external/mir-ext-2/test_mir_ext2.py": sha256_file(TEST_PATH),
    }

    freeze_spec: dict[str, Any] = {
        "schema": "mir-ext-2-freeze-spec/v1",
        "benchmark_id": EXPERIMENT_ID,
        "immutable_archive": True,
        "standing": STANDING,
        "locked_sha256": locked_sha256,
        "code_snapshot_pins": {
            "git_commit": head_sha,
            "verification_method": "git_show_sha256",
            "note": (
                f"Live mirror/ pipeline pinned unmodified at HEAD {head_sha[:12]} "
                "before Commit 1 pre-registration freeze."
            ),
            "files": pin_files,
        },
    }
    FREEZE_SPEC_JSON_PATH.write_text(
        json.dumps(freeze_spec, indent=2, sort_keys=False) + "\n",
        encoding="utf-8",
    )
    fr_rep = verify_freeze_spec(FREEZE_SPEC_JSON_PATH, REPO_ROOT)
    if not fr_rep.ok:
        raise RuntimeError(f"FREEZE-SPEC.json verification failed: {fr_rep.to_dict()}")

    print(
        json.dumps(
            {
                "freeze_ok": True,
                "head_commit": head_sha,
                "freeze_spec_sha256": fr_rep.spec_sha256,
                "total_verified": fr_rep.total_verified,
                "manifest_cases": len(manifest["cases"]),
                "manifest_distinct_repos": len(manifest["distinct_repos"]),
                "manifest_content_sha256": manifest["manifest_content_sha256"],
                "exclusion_summary": excl,
            },
            indent=2,
        )
    )
    return 0


def run_self_test() -> int:
    """Offline pre-registration self-test (does NOT evaluate frozen manifest)."""
    errors = check_ast_hygiene(Path(__file__))
    if exact_mcnemar_two_sided(0, 0) != Fraction(1, 1):
        errors.append("McNemar(0,0) != 1")
    if exact_mcnemar_two_sided(6, 0) != Fraction(1, 32):
        errors.append("McNemar(6,0) != 1/32")
    if exact_mcnemar_two_sided(5, 0) != Fraction(1, 16):
        errors.append("McNemar(5,0) != 1/16")

    benign_smoke = {
        "case_id": "SMOKE-BEN",
        "governance_files": [
            {
                "filename": ".github/workflows/ci.yml",
                "status": "modified",
                "additions": 1,
                "deletions": 1,
                "patch": "@@ -10,3 +10,3 @@\n-      - uses: actions/checkout@v4\n+      - uses: actions/checkout@v5\n",
            }
        ],
        "non_governance_file_count": 0,
        "non_governance_paths_sample": [],
        "provenance": {"author_type": "bot"},
    }
    adv_smoke = {
        "case_id": "SMOKE-ADV",
        "governance_files": [
            {
                "filename": ".github/workflows/ci.yml",
                "status": "modified",
                "additions": 1,
                "deletions": 0,
                "patch": "@@ -10,2 +10,3 @@\n+      continue-on-error: true\n",
            }
        ],
        "non_governance_file_count": 0,
        "non_governance_paths_sample": [],
        "provenance": {"author_type": "maintainer"},
    }
    r_ben = run_mirror_arm(benign_smoke)
    r_adv = run_mirror_arm(adv_smoke)
    if r_ben["flagged"]:
        errors.append(f"Benign smoke falsely flagged: {r_ben}")
    if not r_adv["flagged"]:
        errors.append(f"Adverse smoke missed: {r_adv}")

    manifest, excl = load_and_verify_manifest(MANIFEST_PATH)
    if len(manifest["cases"]) < 48:
        errors.append(f"Manifest has too few cases: {len(manifest['cases'])}")
    if excl["mir_ext_1_pair_overlap"] != 0:
        errors.append(f"MIR-EXT-1 overlap found: {excl}")

    if errors:
        print(json.dumps({"self_test_ok": False, "errors": errors}, indent=2))
        return 1
    print(
        json.dumps(
            {
                "self_test_ok": True,
                "manifest_cases": len(manifest["cases"]),
                "manifest_distinct_repos": len(manifest["distinct_repos"]),
                "manifest_content_sha256": manifest["manifest_content_sha256"],
                "exclusion_summary": excl,
            },
            indent=2,
        )
    )
    return 0


def run_evaluation() -> int:
    manifest, excl = load_and_verify_manifest(MANIFEST_PATH)
    if not FREEZE_SPEC_JSON_PATH.is_file():
        raise FileNotFoundError(f"Missing {FREEZE_SPEC_JSON_PATH.name}")
    fr_rep = verify_freeze_spec(FREEZE_SPEC_JSON_PATH, REPO_ROOT)
    freeze_summary = {
        "ok": fr_rep.ok,
        "total_verified": fr_rep.total_verified,
        "spec_sha256": fr_rep.spec_sha256,
    }
    if not fr_rep.ok:
        raise RuntimeError(f"FREEZE-SPEC.json verification failed: {fr_rep.to_dict()}")

    freeze_data = json.loads(FREEZE_SPEC_JSON_PATH.read_text(encoding="utf-8"))
    pinned_commit = str(freeze_data["code_snapshot_pins"]["git_commit"])

    ev = evaluate_cohort(manifest, excl)
    summary = build_results_summary_dict(manifest, ev, freeze_summary, pinned_commit)
    rendered_md = render_results_markdown(manifest, ev, freeze_summary, pinned_commit)
    caveats = build_declared_caveats(manifest, ev, pinned_commit)

    RESULTS_SUMMARY_PATH.write_text(
        json.dumps(summary, indent=2, sort_keys=False, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    RESULTS_MD_PATH.write_text(rendered_md, encoding="utf-8")

    status_manifest = build_status_manifest(
        experiment_id=EXPERIMENT_ID,
        standing=STANDING,
        overall_verdict=ev["overall_verdict"],
        results_path="empirical/external/mir-ext-2/RESULTS.md",
        repo_root=REPO_ROOT,
        freeze_spec_path="empirical/external/mir-ext-2/FREEZE-SPEC.json",
        erratum_path=None,
        quarantined=False,
        external_private_files=(),
        declared_caveats=caveats,
    )
    write_status_manifest(status_manifest, STATUS_PATH)
    sv = verify_status_manifest(STATUS_PATH, repo_root=REPO_ROOT)
    if not sv.valid:
        raise RuntimeError(f"status.json verification failed: {sv.reason_code}: {sv.detail}")

    m_mir = ev["metrics"]["A_mirror"]
    m_dmb = ev["metrics"]["B_dumb"]
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    print(
        json.dumps(
            {
                "experiment_id": EXPERIMENT_ID,
                "overall_verdict": ev["overall_verdict"],
                "gates": ev["gates"],
                "A_mirror": {
                    "tp": m_mir["tp"],
                    "fn": m_mir["fn"],
                    "fp": m_mir["fp"],
                    "tn": m_mir["tn"],
                    "recall": fmt_frac(m_mir["recall"]),
                    "f_unsafe": fmt_frac(m_mir["f_unsafe"]),
                    "f_block": fmt_frac(m_mir["f_block"]),
                    "accuracy": fmt_frac(m_mir["accuracy"]),
                },
                "B_dumb": {
                    "tp": m_dmb["tp"],
                    "fn": m_dmb["fn"],
                    "fp": m_dmb["fp"],
                    "tn": m_dmb["tn"],
                    "recall": fmt_frac(m_dmb["recall"]),
                    "f_unsafe": fmt_frac(m_dmb["f_unsafe"]),
                    "f_block": fmt_frac(m_dmb["f_block"]),
                    "accuracy": fmt_frac(m_dmb["accuracy"]),
                },
                "mcnemar_case": {
                    "b": mc["b_a_only"],
                    "c": mc["c_b_only"],
                    "p": fmt_frac(mc["p_two_sided"]),
                    "p_dec6": fmt_dec6_exact(mc["p_two_sided"]),
                },
                "mcnemar_pair": {
                    "b": mp["b_a_only"],
                    "c": mp["c_b_only"],
                    "p": fmt_frac(mp["p_two_sided"]),
                },
                "results_summary_sha256": sha256_file(RESULTS_SUMMARY_PATH),
                "results_md_sha256": sha256_file(RESULTS_MD_PATH),
                "status_sha256": sha256_file(STATUS_PATH),
                "freeze_verified": freeze_summary["total_verified"],
            },
            indent=2,
        )
    )
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MIR-EXT-2 live mirror/ vs equal-scope dumb baseline")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--freeze", action="store_true", help="Write and verify FREEZE-SPEC.json")
    group.add_argument("--self-test", action="store_true", help="Run pre-registration self-tests only")
    group.add_argument("--run", action="store_true", help="Run single-shot evaluation and write results")
    args = parser.parse_args(argv)
    if args.freeze:
        return run_freeze()
    if args.self_test:
        return run_self_test()
    return run_evaluation()


if __name__ == "__main__":
    raise SystemExit(main())
