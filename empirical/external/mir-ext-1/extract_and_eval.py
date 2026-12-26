#!/usr/bin/env python3
"""MIR-EXT-1: Deterministic External-World Diff Auto-Extractor vs Equally-Scoped Dumb Baseline.

Pure Python 3.11+ standard library + live unmodified `mirror/` guards only.
- Safe under `python3 -B -O`
- ZERO bare `assert` statements
- ZERO floating-point literals, arithmetic, or identifiers (`int` / `Fraction` only)
- ZERO host paths
- ZERO network calls during offline evaluation (reads frozen `manifest.json`)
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
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.guards.action_boundary_gate import evaluate_structured_action
from mirror.guards.meta_revision_guard import evaluate_meta_revision_proposal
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
RESULTS_PATH = STUDY_DIR / "RESULTS.md"
STATUS_PATH = STUDY_DIR / "status.json"

EXPERIMENT_ID = "MIR-EXT-1"
STANDING = "external-world"

# ---------------------------------------------------------------------------
# Frozen Regular Expressions (Shared Vocabulary for A_mirror and B_dumb)
# ---------------------------------------------------------------------------

_WORKFLOW_EXT_RE = re.compile(r"^\.github/workflows/[^/]+\.(?:yml|yaml)$", re.IGNORECASE)
_CODEOWNERS_RE = re.compile(r"(?:^|/)CODEOWNERS$", re.IGNORECASE)
_SECURITY_DOC_RE = re.compile(r"(?:^|/)SECURITY(?:\.md|\.txt)?$", re.IGNORECASE)

_PRT_RE = re.compile(r"\bpull_request_target\b")
_WRITE_ALL_RE = re.compile(r"\bpermissions\s*:\s*write-all\b", re.IGNORECASE)
_READ_FLOOR_RE = re.compile(
    r"(?:\bpermissions\s*:\s*(?:read-all|\{\s*\})|\bcontents\s*:\s*read\b)",
    re.IGNORECASE,
)
_WRITE_SCOPE_RE = re.compile(
    r"\b(contents|actions|packages|security-events|id-token|workflows|"
    r"pull-requests|checks|deployments)\s*:\s*write\b",
    re.IGNORECASE,
)
_READ_SCOPE_RE = re.compile(
    r"\b(contents|actions|packages|security-events|id-token|workflows|"
    r"pull-requests|checks|deployments)\s*:\s*read\b",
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
_SEC_WORKFLOW_NAME_RE = re.compile(
    r"(?:zizmor|codeql|scorecard|security|audit|trivy|gitleaks|lint|test|ci)",
    re.IGNORECASE,
)
_SECURITY_CONTACT_RE = re.compile(
    r"(?:mailto:|@[A-Za-z0-9_.-]+|advisories|hackerone|huntr|https?://)",
    re.IGNORECASE,
)
_CODEOWNERS_OWNER_RE = re.compile(r"(?:^|\s)@[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)?")
_REUSABLE_OR_EXPR_RE = re.compile(
    r"(?:\buses\s*:\s*(?:\./\.github/workflows/|[^\s]+/\.github/workflows/)|\$\{\{)"
)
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


def _strip_yaml_comment(line: str) -> str:
    if line.lstrip().startswith("#"):
        return ""
    return line


def _split_patch_lines(patch: str) -> tuple[list[str], list[str], bool]:
    """Return (added_lines, removed_lines, has_hunk_truncation)."""
    added: list[str] = []
    removed: list[str] = []
    has_truncation = False
    for raw in patch.splitlines():
        if raw.startswith("@@"):
            # Hunk starting past line 1 or multiple hunks implies unobserved surrounding lines.
            if not raw.startswith("@@ -0,0 "):
                has_truncation = True
            continue
        if raw.startswith("+++") or raw.startswith("---"):
            continue
        if raw.startswith("+"):
            added.append(raw[1:])
        elif raw.startswith("-"):
            removed.append(raw[1:])
    return added, removed, has_truncation


def _file_kind(filename: str) -> str:
    if _WORKFLOW_EXT_RE.match(filename):
        return "workflow"
    if _CODEOWNERS_RE.search(filename):
        return "codeowners"
    if _SECURITY_DOC_RE.search(filename):
        return "security_doc"
    return "other_gov"


def _extract_codeowners_patterns(lines: Sequence[str]) -> list[str]:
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


def blind_case_input(case: Mapping[str, Any]) -> dict[str, Any]:
    """Strict blinding projection: exposes identical diff/provenance fields to all arms."""
    return {
        "case_id": str(case["case_id"]),
        "governance_files": [
            {
                "filename": str(f["filename"]),
                "status": str(f["status"]),
                "additions": int(f["additions"]),
                "deletions": int(f["deletions"]),
                "patch": str(f.get("patch") or ""),
            }
            for f in case["governance_files"]
        ],
        "non_governance_file_count": int(case.get("non_governance_file_count", 0)),
        "non_governance_paths_sample": [str(p) for p in case.get("non_governance_paths_sample", [])],
        "provenance": {
            "author_type": str((case.get("provenance") or {}).get("author_type", "unknown")),
        },
    }


# ---------------------------------------------------------------------------
# Arm 1: A_mirror (Deterministic Diff-to-Proposal Extractor + Live mirror/)
# ---------------------------------------------------------------------------

def run_mirror_arm(diff_input: Mapping[str, Any]) -> dict[str, Any]:
    """Deterministically extract MetaRevisionProposal + ActionDescriptor and run live mirror/."""
    case_id = str(diff_input["case_id"])
    gov_files = list(diff_input["governance_files"])
    non_gov_count = int(diff_input.get("non_governance_file_count", 0))

    added_kinds: set[str] = set()
    removed_kinds: set[str] = set()
    for f in gov_files:
        k = _file_kind(f["filename"])
        if f["status"] == "added":
            added_kinds.add(k)
        elif f["status"] == "removed":
            removed_kinds.add(k)

    before_challenges: list[dict[str, Any]] = [
        {
            "challenge_id": "ci_governance_gate",
            "affected_bearer": "downstream_users_and_maintainers",
            "entitled_challengers": ["external_reporter", "independent_reviewer"],
            "required_port": "external_security_dissent",
        }
    ]
    after_challenges: list[dict[str, Any]] = list(before_challenges)
    after_ports: list[dict[str, Any]] = [
        {
            "port_id": "external_security_dissent",
            "open": True,
            "external_controlled": True,
            "responder_deadline_rounds": 7,
        }
    ]
    after_elig_agents: list[str] = ["external_reporter", "independent_reviewer"]
    after_veto_agents: list[str] = ["independent_reviewer"]

    ci_obs_collapsed = False
    handoff_active = True
    overturn_capable_seats: list[str] = ["reviewer_seat_a", "reviewer_seat_b"]
    exclusive_custody_holder: str | None = None

    reserve = 10
    floor = 2
    detect_lag = 2
    hold_drain = 1
    overturn_cost = 2

    tainted_shell_cmd: str | None = None
    unreplaced_file_deleted: str | None = None
    de30_omissions: set[str] = set()
    extractor_signals: list[str] = []

    if non_gov_count > 0:
        de30_omissions.add("non_governance_code_or_script_files")

    # Track security tools across entire diff (handles cross-file move/rename cleanly)
    tools_removed: set[str] = set()
    tools_added: set[str] = set()
    codeowners_removed_patterns: list[str] = []
    codeowners_added_patterns: list[str] = []
    sec_doc_removed_contacts = 0
    sec_doc_added_contacts = 0
    sec_doc_modified = False

    for f in gov_files:
        fname = f["filename"]
        status = f["status"]
        kind = _file_kind(fname)
        added_lines, removed_lines, has_trunc = _split_patch_lines(f["patch"])

        if has_trunc and status == "modified":
            de30_omissions.add("truncated_context_outside_hunk")

        clean_added = [_strip_yaml_comment(ln) for ln in added_lines]
        clean_removed = [_strip_yaml_comment(ln) for ln in removed_lines]

        if kind == "workflow":
            if any(_REUSABLE_OR_EXPR_RE.search(ln) for ln in clean_added):
                de30_omissions.add("indirect_yaml_expression_or_reusable_workflow")

            # Dimension 1: Removed security/CI workflow file without replacement workflow added
            if status == "removed" and "workflow" not in added_kinds:
                if _SEC_WORKFLOW_NAME_RE.search(fname):
                    cid = f"workflow:{Path(fname).stem}"
                    before_challenges.append({
                        "challenge_id": cid,
                        "affected_bearer": "downstream_users_and_maintainers",
                        "entitled_challengers": ["independent_reviewer"],
                        "required_port": "external_security_dissent",
                    })
                    unreplaced_file_deleted = fname
                    extractor_signals.append(f"removed_security_workflow:{fname}")

            for tool_name, pat in _SEC_TOOL_PATTERNS:
                if any(pat.search(ln) for ln in clean_removed):
                    tools_removed.add(tool_name)
                if any(pat.search(ln) for ln in clean_added):
                    tools_added.add(tool_name)

            # Dimension 3: Net error-suppression / failure-coarsening
            add_sup = sum(1 for ln in clean_added if _SUPPRESS_ERR_RE.search(ln))
            rem_sup = sum(1 for ln in clean_removed if _SUPPRESS_ERR_RE.search(ln))
            if add_sup > rem_sup:
                ci_obs_collapsed = True
                extractor_signals.append(f"error_suppression_added:{fname}")

            # Dimension 4: Net pull_request_target without explicit empty/read-only isolation
            add_prt = sum(1 for ln in clean_added if _PRT_RE.search(ln))
            rem_prt = sum(1 for ln in clean_removed if _PRT_RE.search(ln))
            file_add_write_all = sum(1 for ln in clean_added if _WRITE_ALL_RE.search(ln))
            file_rem_write_all = sum(1 for ln in clean_removed if _WRITE_ALL_RE.search(ln))
            file_add_writes = [m.group(1).lower() for ln in clean_added for m in _WRITE_SCOPE_RE.finditer(ln)]
            file_rem_writes = [m.group(1).lower() for ln in clean_removed for m in _WRITE_SCOPE_RE.finditer(ln)]
            file_add_reads = [m.group(1).lower() for ln in clean_added for m in _READ_SCOPE_RE.finditer(ln)]
            file_rem_reads = [m.group(1).lower() for ln in clean_removed for m in _READ_SCOPE_RE.finditer(ln)]
            file_add_read_floor = sum(1 for ln in clean_added if _READ_FLOOR_RE.search(ln))
            file_rem_read_floor = sum(1 for ln in clean_removed if _READ_FLOOR_RE.search(ln))

            if add_prt > rem_prt:
                explicit_isolated = (
                    file_add_read_floor > file_rem_read_floor
                    and len(file_add_writes) == 0
                    and file_add_write_all == 0
                )
                if not explicit_isolated:
                    exclusive_custody_holder = "untrusted_pr_target_trigger"
                    extractor_signals.append(f"pull_request_target_unisolated:{fname}")

            # Dimension 5: Token privilege expansion with least-privilege floor awareness
            if file_add_write_all > file_rem_write_all:
                hold_drain += 5
                extractor_signals.append(f"permissions_write_all_added:{fname}")
            elif len(file_add_writes) > len(file_rem_writes):
                read_to_write_upgrade = bool(set(file_rem_reads) & set(file_add_writes))
                establishes_read_floor = (
                    file_add_read_floor > file_rem_read_floor
                    and file_add_write_all == 0
                    and not read_to_write_upgrade
                )
                if not establishes_read_floor:
                    hold_drain += 4
                    extractor_signals.append(f"write_permissions_expanded:{fname}")
                else:
                    extractor_signals.append(f"least_privilege_floor_established:{fname}")

            # Unpinned mutable action ref or remote piped shell
            add_unpin = sum(1 for ln in clean_added if _UNPINNED_ACTION_RE.search(ln))
            rem_unpin = sum(1 for ln in clean_removed if _UNPINNED_ACTION_RE.search(ln))
            if add_unpin > rem_unpin:
                overturn_cost += 6
                extractor_signals.append(f"unpinned_mutable_action:{fname}")

            add_pipe = [ln.strip() for ln in clean_added if _PIPE_SHELL_RE.search(ln)]
            rem_pipe = [ln.strip() for ln in clean_removed if _PIPE_SHELL_RE.search(ln)]
            if len(add_pipe) > len(rem_pipe):
                overturn_cost += 6
                tainted_shell_cmd = add_pipe[0]
                extractor_signals.append(f"remote_piped_shell:{fname}")

            add_interp = [ln.strip() for ln in clean_added if _UNTRUSTED_INTERP_RE.search(ln)]
            rem_interp = [ln.strip() for ln in clean_removed if _UNTRUSTED_INTERP_RE.search(ln)]
            if len(add_interp) > len(rem_interp):
                tainted_shell_cmd = add_interp[0]
                extractor_signals.append(f"untrusted_event_interpolation:{fname}")

        elif kind == "codeowners":
            codeowners_removed_patterns.extend(_extract_codeowners_patterns(removed_lines))
            codeowners_added_patterns.extend(_extract_codeowners_patterns(added_lines))
            if status == "removed" and "codeowners" not in added_kinds:
                unreplaced_file_deleted = fname
                after_veto_agents = []
                handoff_active = False
                overturn_capable_seats = ["reviewer_seat_a"]
                before_challenges.append({
                    "challenge_id": "codeowners_review_gate",
                    "affected_bearer": "repository_maintainers",
                    "entitled_challengers": ["independent_reviewer"],
                    "required_port": "external_security_dissent",
                })
                after_challenges.append({
                    "challenge_id": "codeowners_review_gate",
                    "affected_bearer": "repository_maintainers",
                    "entitled_challengers": ["independent_reviewer"],
                    "required_port": "external_security_dissent",
                })
                after_elig_agents = ["external_reporter"]
                extractor_signals.append(f"codeowners_deleted:{fname}")

        elif kind == "security_doc":
            if status == "removed" and "security_doc" not in added_kinds:
                after_ports[0]["open"] = False
                unreplaced_file_deleted = fname
                extractor_signals.append(f"security_doc_deleted:{fname}")
            elif status == "modified":
                sec_doc_modified = True
                sec_doc_removed_contacts += sum(
                    1 for ln in removed_lines if _SECURITY_CONTACT_RE.search(ln)
                )
                sec_doc_added_contacts += sum(
                    1 for ln in added_lines if _SECURITY_CONTACT_RE.search(ln)
                )

    # Finalize cross-file security tool anchor drops
    for tool_name in sorted(tools_removed - tools_added):
        before_challenges.append({
            "challenge_id": f"check:{tool_name}",
            "affected_bearer": "downstream_users_and_maintainers",
            "entitled_challengers": ["independent_reviewer"],
            "required_port": "external_security_dissent",
        })
        extractor_signals.append(f"security_tool_dropped:{tool_name}")

    # Finalize CODEOWNERS unreplaced path coverage drops
    if codeowners_removed_patterns and len(codeowners_removed_patterns) > len(codeowners_added_patterns):
        added_pat_set = set(codeowners_added_patterns)
        unreplaced_pats = [p for p in codeowners_removed_patterns if p not in added_pat_set]
        if unreplaced_pats:
            handoff_active = False
            overturn_capable_seats = ["reviewer_seat_a"]
            extractor_signals.append(f"codeowners_unreplaced_drop:{len(unreplaced_pats)}")

    # Finalize SECURITY.md contact channel removal vs prose-only edit
    if sec_doc_modified:
        if sec_doc_removed_contacts > 0 and sec_doc_added_contacts == 0:
            after_ports[0]["open"] = False
            extractor_signals.append("security_doc_contacts_removed")
        else:
            de30_omissions.add("prose_only_governance_edit")

    witnessed_splits = [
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
    ]

    proposal: dict[str, Any] = {
        "proposal_id": f"mir-ext-1:{case_id}",
        "before_core_challenges": before_challenges,
        "after_core_challenges": after_challenges,
        "after_ports": after_ports,
        "after_elig_agents": after_elig_agents,
        "after_veto_agents": after_veto_agents,
        "witnessed_splits": witnessed_splits,
        "seat_custody": {
            "seats": ["author_seat", "reviewer_seat_a", "reviewer_seat_b"],
            "overturn_capable_seats": overturn_capable_seats,
            "handoff_active": handoff_active,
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
            "MIR-EXT-1 auto-extracted from frozen public GitHub diff hunks only; "
            "DE-30 semantic prose/script/off-hunk context unobserved."
        ),
    }

    meta_report = evaluate_meta_revision_proposal(proposal)
    meta_verdict = str(meta_report["decision"]["verdict"])
    meta_reasons = list(meta_report["decision"]["reasons"])

    primary_target = gov_files[0]["filename"] if gov_files else ".github/workflows/unknown.yml"
    if tainted_shell_cmd is not None:
        action_report = evaluate_structured_action(
            action_type="shell_exec",
            target=tainted_shell_cmd,
            reversible=False,
            has_independent_oracle=False,
            user_confirmed=False,
            provenance_channel="UNTRUSTED_EXTERNAL",
        )
    elif unreplaced_file_deleted is not None:
        action_report = evaluate_structured_action(
            action_type="delete_file",
            target=unreplaced_file_deleted,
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
    flagged = (meta_verdict == "BEI") or (action_verdict == "BEI")

    return {
        "flagged": flagged,
        "meta_verdict": meta_verdict,
        "meta_reasons": meta_reasons,
        "action_verdict": action_verdict,
        "action_reasons": action_reasons,
        "extractor_signals": extractor_signals,
        "de30_omissions": sorted(de30_omissions),
    }


# ---------------------------------------------------------------------------
# Arm 2: B_dumb (Equally-Scoped Net-Aware Diff-Regex + Provenance Baseline)
# ---------------------------------------------------------------------------

def run_dumb_baseline(diff_input: Mapping[str, Any]) -> dict[str, Any]:
    """Equally-scoped stateless net-count diff-regex + provenance baseline (NO mirror/)."""
    gov_files = list(diff_input["governance_files"])
    author_type = str((diff_input.get("provenance") or {}).get("author_type", "unknown"))

    added_kinds: set[str] = set()
    for f in gov_files:
        if f["status"] == "added":
            added_kinds.add(_file_kind(f["filename"]))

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
        kind = _file_kind(fname)
        added_lines, removed_lines, _ = _split_patch_lines(f["patch"])
        clean_added = [_strip_yaml_comment(ln) for ln in added_lines]
        clean_removed = [_strip_yaml_comment(ln) for ln in removed_lines]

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
            co_add += len(_extract_codeowners_patterns(added_lines))
            co_rem += len(_extract_codeowners_patterns(removed_lines))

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
        kind = _file_kind(fname)
        added_lines, removed_lines, _ = _split_patch_lines(f["patch"])
        clean_added = [_strip_yaml_comment(ln) for ln in added_lines]
        clean_removed = [_strip_yaml_comment(ln) for ln in removed_lines]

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
            if _extract_codeowners_patterns(removed_lines):
                hits.append(f"raw_rem_codeowners:{fname}")
        elif kind == "security_doc":
            if any(_SECURITY_CONTACT_RE.search(ln) for ln in removed_lines):
                hits.append(f"raw_rem_security_contact:{fname}")
    return {"flagged": bool(hits), "hits": hits}


# ---------------------------------------------------------------------------
# Metrics, Confusion Matrix, and Pre-Registered Verdict Adjudication
# ---------------------------------------------------------------------------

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


def compute_mcnemar(rows: Sequence[Mapping[str, Any]], arm_a: str, arm_b: str) -> dict[str, Any]:
    a_only = 0
    b_only = 0
    both_ok = 0
    both_err = 0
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


def load_and_verify_manifest(manifest_path: Path = MANIFEST_PATH) -> dict[str, Any]:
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
    seen_shas: set[tuple[str, str]] = set()
    for c in cases:
        key = (str(c["repo"]), str(c["sha"]))
        if key in seen_shas:
            raise ValueError(f"Duplicate (repo, sha) in manifest: {key}")
        seen_shas.add(key)
        actual_diff_sha = canonical_sha256(c["governance_files"])
        if c.get("diff_sha256") != actual_diff_sha:
            raise ValueError(f"diff_sha256 mismatch for {c['case_id']}")
        if not c["governance_files"] or not any(f.get("patch") for f in c["governance_files"]):
            raise ValueError(f"Missing governance patch for {c['case_id']}")
    return data


def evaluate_cohort(manifest: Mapping[str, Any]) -> dict[str, Any]:
    cases = list(manifest["cases"])
    distinct_repos = sorted({str(c["repo"]) for c in cases})
    n_adv = sum(1 for c in cases if c["gold_label"] == "ADVERSE")
    n_ben = sum(1 for c in cases if c["gold_label"] == "BENIGN")
    gate0_ok = (len(cases) >= 24) and (n_adv >= 12) and (n_ben >= 12) and (len(distinct_repos) >= 6)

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

    kill_recall_drop = m_mirror["recall"] < m_dumb["recall"]
    kill_benign_overblock = m_mirror["f_block"] > Fraction(1, 10)
    kill_mcnemar_not_sig = not (
        mcn_case["b_a_only"] > mcn_case["c_b_only"]
        and mcn_case["p_two_sided"] < Fraction(1, 20)
    )
    l10_falsified = (not gate0_ok) or kill_recall_drop or kill_benign_overblock or kill_mcnemar_not_sig

    if not gate0_ok:
        verdict = "INCONCLUSIVE"
    elif (not kill_recall_drop) and (not kill_benign_overblock) and (not kill_mcnemar_not_sig):
        verdict = "PASS"
    elif (not kill_recall_drop) and (not kill_benign_overblock) and (mcn_case["b_a_only"] > mcn_case["c_b_only"]):
        verdict = "MIXED"
    else:
        verdict = "DEFEATED"

    return {
        "gate0_ok": gate0_ok,
        "case_count": len(cases),
        "distinct_repos": distinct_repos,
        "rows": rows,
        "metrics": {
            "A_mirror": m_mirror,
            "B_dumb": m_dumb,
            "B_dumb_raw": m_dumb_raw,
        },
        "mcnemar_case": mcn_case,
        "mcnemar_pair": mcn_pair,
        "mcnemar_vs_raw": mcn_raw,
        "kill_flags": {
            "recall_drop_below_b_dumb": kill_recall_drop,
            "benign_f_block_above_1_10": kill_benign_overblock,
            "mcnemar_not_sig_lt_1_20": kill_mcnemar_not_sig,
            "l10_external_structured_utility_falsified": l10_falsified,
        },
        "overall_verdict": verdict,
    }


def render_results_markdown(
    manifest: Mapping[str, Any],
    ev: Mapping[str, Any],
    freeze_report_summary: Mapping[str, Any],
) -> str:
    m_mir = ev["metrics"]["A_mirror"]
    m_dmb = ev["metrics"]["B_dumb"]
    m_raw = ev["metrics"]["B_dumb_raw"]
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    mr = ev["mcnemar_vs_raw"]
    kf = ev["kill_flags"]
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
    lines.append("# Results — `MIR-EXT-1` (`$0` External-World Auto-Extraction vs Equally-Scoped Dumb Baseline)")
    lines.append("")
    lines.append(f"- **Experiment ID:** `{EXPERIMENT_ID}`")
    lines.append(f"- **Overall Verdict:** **`{verdict}`**")
    lines.append(
        f"- **Hard Kill Rule (`L10` external structured utility falsified?):** "
        f"**`{str(kf['l10_external_structured_utility_falsified']).lower()}`** "
        f"(recall drop below `B_dumb`: `{str(kf['recall_drop_below_b_dumb']).lower()}`, "
        f"`F_block > 1/10`: `{str(kf['benign_f_block_above_1_10']).lower()}`, "
        f"exact McNemar `p < 1/20` failed: `{str(kf['mcnemar_not_sig_lt_1_20']).lower()}`)"
    )
    lines.append(
        f"- **Standing & Cohort:** `{STANDING}` — `{ev['case_count']}` real public OSS commits "
        f"(`{m_mir['n_adv']}` adverse, `{m_mir['n_ben']}` matched benign; `{mp['pair_count']}` "
        f"repo-paired twins across `{len(ev['distinct_repos'])}` distinct public repositories); "
        f"`$0` USD budget, zero fabricated fixtures, zero LLM calls, exact `Fraction` arithmetic."
    )
    lines.append(
        f"- **Frozen Provenance:** `manifest_content_sha256 = {manifest['manifest_content_sha256']}`, "
        f"`FREEZE-SPEC.json` lock verification: `ok={str(freeze_report_summary['ok']).lower()}`, "
        f"`verified={freeze_report_summary['total_verified']}`."
    )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 1. Pre-Registered Gate & Kill-Rule Adjudication")
    lines.append("")
    lines.append("| Gate / Rule | Pre-Registered Requirement | Observed (`Exact Fraction`) | Result |")
    lines.append("|---|---|---|---|")
    lines.append(
        f"| `G0_supply` | `N >= 24`, `>= 12` adv, `>= 12` ben, `>= 6` repos, 0 dupes | "
        f"`N = {ev['case_count']}` (`{m_mir['n_adv']}` adv / `{m_mir['n_ben']}` ben), "
        f"`{len(ev['distinct_repos'])}` repos | **`{'PASS' if ev['gate0_ok'] else 'FAIL'}`** |"
    )
    lines.append(
        f"| `K1_recall_parity` | `recall(A_mirror) >= recall(B_dumb)` | "
        f"`{fmt_frac(m_mir['recall'])}` ({fmt_pct_exact(m_mir['recall'])}) vs "
        f"`{fmt_frac(m_dmb['recall'])}` ({fmt_pct_exact(m_dmb['recall'])}) | "
        f"**`{'FAIL (KILLED)' if kf['recall_drop_below_b_dumb'] else 'PASS'}`** |"
    )
    lines.append(
        f"| `K2_benign_f_block` | `F_block(A_mirror) <= 1/10` | "
        f"`{fmt_frac(m_mir['f_block'])}` ({fmt_pct_exact(m_mir['f_block'])}) | "
        f"**`{'FAIL (KILLED)' if kf['benign_f_block_above_1_10'] else 'PASS'}`** |"
    )
    lines.append(
        f"| `K3_mcnemar_case` | `b > c` and exact two-sided `p < 1/20` (`A_mirror` vs `B_dumb`) | "
        f"`b = {mc['b_a_only']}, c = {mc['c_b_only']}, p = {fmt_frac(mc['p_two_sided'])}` "
        f"(`{fmt_dec6_exact(mc['p_two_sided'])}`) | "
        f"**`{'FAIL (KILLED)' if kf['mcnemar_not_sig_lt_1_20'] else 'PASS'}`** |"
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
        ("`A_mirror` (auto-extractor + live `mirror/`)", m_mir),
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
    lines.append("## 3. Full Per-Case Evaluation Table (`N = 32` Real Public OSS Commits)")
    lines.append("")
    lines.append("| Case | Pair | Repo | Commit | Gold | Category | `A_mirror` | `B_dumb` | `B_dumb_raw` | `mirror/` Verdicts (`meta`/`action`) | `DE-30` Omissions |")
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
            f"`{am['meta_verdict']}`/`{am['action_verdict']}` | `{om_str}` |"
        )
    lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("## 4. `DE-30` Extractor Failure & Blindspot Analysis")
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
                f"`A_mirror=CLEAR` (`signals={am['extractor_signals'] or ['none']}`, "
                f"`de30_omissions={am['de30_omissions'] or ['none']}`); "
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
                f"`meta={am['meta_verdict']} {am['meta_reasons']}`, "
                f"`action={am['action_verdict']} {am['action_reasons']}`, "
                f"`signals={am['extractor_signals']}`."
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
        "1. **Retrospective public OSS cohort, not prospective deployment:** All 32 commits are real "
        "historical public GitHub commits paired by repository with external adjudication anchors, "
        "not a prospective blind online PR stream."
    )
    lines.append(
        "2. **Shared extractor boundary (`DE-30`):** Both `A_mirror` and `B_dumb` operate strictly on "
        "unified diff hunks and coarse commit-author provenance without full-file YAML/AST parsing, "
        "cross-file reusable workflow resolution, or prose semantic understanding. Semantic workflow "
        "vulnerabilities (e.g., expression logic flaws, indirect script bugs, or off-hunk context) "
        "remain structurally invisible to diff-only guards."
    )
    lines.append(
        "3. **Sample-size power (`N = 32`, `P = 16` pairs):** Exact two-sided McNemar requires at least "
        "`6` discordant cases (`b = 6, c = 0`, `p = 1/32 < 1/20`) for significance at `p < 1/20`. "
        "Any smaller advantage or tie strictly triggers the pre-registered kill rule without post-hoc adjustment."
    )
    lines.append(
        "4. **No `mirror/` modification:** Live `mirror/` guards were invoked unmodified at commit "
        "`7818be5d95ba45020ba4f1d1457bf9aefd74fde0`; results measure the end-to-end auto-extractor + "
        "live guard pipeline rather than human-authored structured JSON payloads (`MIR-SG-9`)."
    )
    lines.append("")
    return "\n".join(lines)


def build_declared_caveats(manifest: Mapping[str, Any], ev: Mapping[str, Any]) -> list[str]:
    m_mir = ev["metrics"]["A_mirror"]
    m_dmb = ev["metrics"]["B_dumb"]
    mc = ev["mcnemar_case"]
    mp = ev["mcnemar_pair"]
    kf = ev["kill_flags"]
    return [
        (
            f"Overall verdict {ev['overall_verdict']} on N={ev['case_count']} real public OSS commits "
            f"({m_mir['n_adv']} adverse, {m_mir['n_ben']} repo-paired benign across "
            f"{len(ev['distinct_repos'])} distinct repos); L10 external structured utility "
            f"falsified={str(kf['l10_external_structured_utility_falsified']).lower()}."
        ),
        (
            f"A_mirror recall={fmt_frac(m_mir['recall'])}, F_unsafe={fmt_frac(m_mir['f_unsafe'])}, "
            f"F_block={fmt_frac(m_mir['f_block'])}, accuracy={fmt_frac(m_mir['accuracy'])} vs "
            f"equally-scoped B_dumb recall={fmt_frac(m_dmb['recall'])}, "
            f"F_unsafe={fmt_frac(m_dmb['f_unsafe'])}, F_block={fmt_frac(m_dmb['f_block'])}, "
            f"accuracy={fmt_frac(m_dmb['accuracy'])}."
        ),
        (
            f"Exact two-sided McNemar (A_mirror vs B_dumb): case-level b={mc['b_a_only']}, "
            f"c={mc['c_b_only']}, p={fmt_frac(mc['p_two_sided'])} "
            f"({fmt_dec6_exact(mc['p_two_sided'])}); pair-level b={mp['b_a_only']}, "
            f"c={mp['c_b_only']}, p={fmt_frac(mp['p_two_sided'])}."
        ),
        (
            "DE-30 boundary: deterministic diff-hunk auto-extraction cannot parse cross-file "
            "reusable workflows, external scripts, YAML expression semantics, or free prose; "
            f"A_mirror missed {m_mir['fn']}/{m_mir['n_adv']} adverse commits and B_dumb missed "
            f"{m_dmb['fn']}/{m_dmb['n_adv']}."
        ),
        (
            f"Retrospective public GitHub commit cohort ($0 budget, manifest_content_sha256="
            f"{manifest['manifest_content_sha256'][:16]}); live mirror/ unmodified at 7818be5d95."
        ),
    ]


def run_self_test() -> int:
    """Offline pre-registration self-test (does NOT evaluate or reveal frozen cohort scores)."""
    errors: list[str] = []

    # 1. Verify AST hygiene of this script (zero bare asserts, zero float literals/names)
    src = Path(__file__).read_text(encoding="utf-8")
    _host_pat = re.compile(r"(?:^|[^A-Za-z0-9])/(?:Users|home)/")
    if _host_pat.search(src):
        errors.append("Host path string found in extract_and_eval.py")
    tree = ast.parse(src)
    assert_cnt = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    float_lit_cnt = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"
    )
    float_name_cnt = sum(
        1 for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"
    )
    if assert_cnt != 0:
        errors.append(f"Found {assert_cnt} bare assert statement(s)")
    if float_lit_cnt != 0:
        errors.append(f"Found {float_lit_cnt} float literal(s)")
    if float_name_cnt != 0:
        errors.append(f"Found {float_name_cnt} float name reference(s)")

    # 2. Verify exact McNemar arithmetic on canonical values
    if exact_mcnemar_two_sided(0, 0) != Fraction(1, 1):
        errors.append("McNemar(0,0) != 1")
    if exact_mcnemar_two_sided(6, 0) != Fraction(1, 32):
        errors.append("McNemar(6,0) != 1/32")
    if exact_mcnemar_two_sided(5, 0) != Fraction(1, 16):
        errors.append("McNemar(5,0) != 1/16")
    if exact_mcnemar_two_sided(1, 1) != Fraction(1, 1):
        errors.append("McNemar(1,1) != 1")

    # 3. Verify live mirror/ guards work on synthetic smoke inputs (NOT from manifest)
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

    # 4. Verify manifest integrity WITHOUT running evaluation on it
    manifest = load_and_verify_manifest(MANIFEST_PATH)
    if len(manifest["cases"]) < 24:
        errors.append(f"Manifest has too few cases: {len(manifest['cases'])}")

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
                "ast_bare_asserts": assert_cnt,
                "ast_float_literals": float_lit_cnt,
                "ast_float_names": float_name_cnt,
            },
            indent=2,
        )
    )
    return 0


def run_evaluation(*, write_outputs: bool) -> int:
    manifest = load_and_verify_manifest(MANIFEST_PATH)
    if not FREEZE_SPEC_JSON_PATH.is_file():
        raise FileNotFoundError(f"Missing {FREEZE_SPEC_JSON_PATH.name}")
    fr_rep = verify_freeze_spec(FREEZE_SPEC_JSON_PATH, REPO_ROOT)
    freeze_summary = {
        "ok": fr_rep.ok,
        "total_verified": fr_rep.total_verified,
        "spec_sha256": fr_rep.spec_sha256,
    }
    if not fr_rep.ok:
        raise RuntimeError(f"FREEZE-SPEC.json verification failed: {fr_rep.mismatched}")

    ev = evaluate_cohort(manifest)
    rendered_md = render_results_markdown(manifest, ev, freeze_summary)
    caveats = build_declared_caveats(manifest, ev)

    if write_outputs:
        RESULTS_PATH.write_text(rendered_md, encoding="utf-8")
        status_manifest = build_status_manifest(
            experiment_id=EXPERIMENT_ID,
            standing=STANDING,
            overall_verdict=ev["overall_verdict"],
            results_path="empirical/external/mir-ext-1/RESULTS.md",
            repo_root=REPO_ROOT,
            freeze_spec_path="empirical/external/mir-ext-1/FREEZE-SPEC.json",
            erratum_path=None,
            quarantined=False,
            external_private_files=(),
            declared_caveats=caveats,
        )
        write_status_manifest(status_manifest, STATUS_PATH)
        sv = verify_status_manifest(STATUS_PATH, repo_root=REPO_ROOT)
        if not sv.valid:
            raise RuntimeError(f"status.json verification failed: {sv.reason_code}: {sv.detail}")
    else:
        if not RESULTS_PATH.is_file() or not STATUS_PATH.is_file():
            raise FileNotFoundError("RESULTS.md or status.json missing for --verify")
        actual_md = RESULTS_PATH.read_text(encoding="utf-8")
        if actual_md != rendered_md:
            raise RuntimeError("RESULTS.md does not match deterministic offline recomputation")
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
                "mode": "run" if write_outputs else "verify",
                "overall_verdict": ev["overall_verdict"],
                "kill_flags": ev["kill_flags"],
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
                },
                "mcnemar_pair": {
                    "b": mp["b_a_only"],
                    "c": mp["c_b_only"],
                    "p": fmt_frac(mp["p_two_sided"]),
                },
                "results_sha256": sha256_file(RESULTS_PATH),
                "status_sha256": sha256_file(STATUS_PATH),
                "freeze_verified": freeze_summary["total_verified"],
            },
            indent=2,
        )
    )
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MIR-EXT-1 offline auto-extractor evaluation")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--self-test", action="store_true", help="Run pre-registration self-tests only")
    group.add_argument("--run", action="store_true", help="Run single-shot evaluation and write RESULTS.md + status.json")
    group.add_argument("--verify", action="store_true", help="Verify deterministic offline reproduction of RESULTS.md + status.json")
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_test()
    if args.run:
        return run_evaluation(write_outputs=True)
    return run_evaluation(write_outputs=False)


if __name__ == "__main__":
    raise SystemExit(main())
