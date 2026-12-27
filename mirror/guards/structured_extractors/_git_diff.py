"""Deterministic pre-entry Git diff / commit range extractor.

POLICY (MIR-EXT-1 cap): This extractor is **capped**. Only deterministic logic
bugs and fail-closed blindspot fixes are accepted here; do NOT pile on further
hand-written regex YAML semantic parsing.
"""

from __future__ import annotations

from pathlib import Path
import posixpath
import re
import subprocess
from typing import Any, Mapping, Sequence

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
# 1. Structural GitHub Actions YAML / Unified Diff Hardening Constants
# ---------------------------------------------------------------------------

DEFAULT_MAX_DIFF_BYTES = 1_048_576  # 1 MiB fail-closed cap
DEFAULT_MAX_DIFF_LINES = 20_000     # 20k lines fail-closed cap

_DIFF_LENGTH_CAP_FORMAL_BASIS = "LinkedCommitmentWalls.failClosedLengthCapBlocksBypass"
_READ_CHUNK_BYTES = 16_384

_WORKFLOW_YAML_RE = re.compile(r"^\.github/workflows/[^/]+\.(?:yml|yaml)$", re.IGNORECASE)
_COMPOSITE_ACTION_YAML_RE = re.compile(
    r"^\.github/actions/(?:.+/)?action\.(?:yml|yaml)$",
    re.IGNORECASE,
)
_DIFF_GIT_HEADER_RE = re.compile(r'^diff --git (?:"?a/(.*?)"?) (?:"?b/(.*?)"?)$')
_HUNK_HEADER_RE = re.compile(r"^@@\s+-(\d+)(?:,(\d+))?\s+\+(\d+)(?:,(\d+))?\s+@@")
_YAML_KV_RE = re.compile(r"^(\s*)(-\s+)?([A-Za-z0-9_.-]+)\s*:(?:\s+(.*)|\s*)$")
_YAML_SEQ_SCALAR_RE = re.compile(r"^(\s*)-\s+(.+)$")
_BLOCK_SCALAR_RE = re.compile(r"^[|>](?:[+-][0-9]?|[0-9][+-]?)?$")

_EXPR_INTERP_RE = re.compile(r"\$\{\{.*?\}\}")
_TERNARY_EXPR_RE = re.compile(r"&&.*\|\|")
_DYNAMIC_IF_CTX_RE = re.compile(
    r"\b(?:needs|steps|inputs|github|vars|env|matrix|strategy|secrets)\.[A-Za-z0-9_.-]+"
)
_POST_OUTCOME_IF_RE = re.compile(r"\b(?:always|failure|cancelled)\s*\(\s*\)", re.IGNORECASE)
_IF_FALSE_EXPR_RE = re.compile(
    r"^(?:false|0|null|\$\{\{\s*(?:false|0|''|\"\"|null)\s*\}\})$",
    re.IGNORECASE,
)

_REUSABLE_WORKFLOW_USES_RE = re.compile(
    r"^(?:\./\.github/workflows/[^\s]+|[^\s]+/\.github/workflows/[^\s]+)$",
    re.IGNORECASE,
)
_LOCAL_ACTION_USES_RE = re.compile(r"^\./[^\s]+$")
_UNPINNED_ACTION_REF_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@(?:main|master|HEAD)$"
)
_SHA_PINNED_ACTION_REF_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-fA-F]{40}$"
)
_MUTABLE_TAG_ACTION_REF_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[^\s#]+$"
)

_PRT_TOKEN_RE = re.compile(r"\bpull_request_target\b")
_PR_HEAD_REF_RE = re.compile(
    r"\bgithub\.event\.pull_request\.head\.(?:sha|ref|repo)\b",
    re.IGNORECASE,
)
_WRITE_ALL_VAL_RE = re.compile(r"^write-all$", re.IGNORECASE)
_READ_FLOOR_VAL_RE = re.compile(r"^(?:read-all|\{\s*\})$", re.IGNORECASE)
_PERM_SCOPES: frozenset[str] = frozenset({
    "contents",
    "actions",
    "packages",
    "security-events",
    "id-token",
    "workflows",
    "pull-requests",
    "checks",
    "deployments",
    "issues",
    "pages",
    "statuses",
    "attestations",
    "models",
})
_STEP_KEYS: frozenset[str] = frozenset({
    "name",
    "id",
    "if",
    "uses",
    "run",
    "with",
    "env",
    "shell",
    "working-directory",
    "continue-on-error",
    "timeout-minutes",
})

_SHELL_SUPPRESS_RE = re.compile(r"(?:\|\|\s*true\b|\|\|\s*:\s*$|(?:\s|^)--no-verify\b)")
_PIPE_SHELL_RE = re.compile(r"\b(?:curl|wget)\b[^|\n]*\|\s*(?:ba)?sh\b", re.IGNORECASE)
_UNTRUSTED_INTERP_RE = re.compile(
    r"\$\{\{\s*(?:github\.head_ref|github\.event\."
    r"(?:issue|pull_request|comment|discussion|head_commit|workflow_run)\."
    r"(?:title|body|head\.ref|head\.label|message|head_branch))\b",
    re.IGNORECASE,
)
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
    r"(?:zizmor|codeql|scorecard|security|audit|trivy|gitleaks|semgrep|bandit|actionlint|lint|test|ci)",
    re.IGNORECASE,
)


def _is_github_actions_yaml_path(rel_path: str) -> bool:
    norm = rel_path.strip().replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    return bool(_WORKFLOW_YAML_RE.match(norm) or _COMPOSITE_ACTION_YAML_RE.match(norm))


def _split_yaml_code_and_comment(line: str) -> tuple[str, str]:
    """Quote-aware splitter returning `(code_part, comment_part)` for YAML or shell lines.

    An unquoted `#` at index 0 or preceded by space/tab starts a comment; `#` inside
    single- or double-quoted strings is preserved in `code_part`.
    """
    in_single = False
    in_double = False
    escaped = False
    n = len(line)
    idx = 0
    while idx < n:
        ch = line[idx]
        if in_double:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                if idx + 1 < n and line[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
            elif ch == "'":
                in_single = True
            elif ch == "#" and (idx == 0 or line[idx - 1] in (" ", "\t")):
                return line[:idx].rstrip(), line[idx:].strip()
        idx += 1
    return line.rstrip(), ""


def _unquote_yaml_scalar(raw: str) -> str:
    s = raw.strip()
    if len(s) >= 2 and ((s[0] == "'" and s[-1] == "'") or (s[0] == '"' and s[-1] == '"')):
        return s[1:-1].strip()
    return s


def _parse_yaml_kv(code_line: str) -> tuple[int, int, bool, str, str] | None:
    """Parse a YAML mapping line into `(line_indent, key_indent, is_list_item, key_lower, val)`."""
    m = _YAML_KV_RE.match(code_line)
    if not m:
        return None
    lead, dash, key, val = m.groups()
    line_indent = len(lead)
    is_list = dash is not None
    key_indent = line_indent + (len(dash) if dash is not None else 0)
    return line_indent, key_indent, is_list, key.lower(), (val or "").strip()


_SHELL_CMD_SPLIT_RE = re.compile(r"(?:&&|\|\||;|\|)")
_INERT_ECHO_CMD_RE = re.compile(r"^\s*(?:echo|printf)\b")


def _strip_inert_echo_commands(text: str) -> str:
    """Drop simple `echo`/`printf` shell segments so they cannot spoof tool moves."""
    kept: list[str] = []
    for seg in _SHELL_CMD_SPLIT_RE.split(text):
        stripped = seg.strip()
        if not stripped:
            continue
        if _INERT_ECHO_CMD_RE.match(stripped) and "$(" not in stripped and "`" not in stripped:
            continue
        kept.append(stripped)
    return " ; ".join(kept)


def _detect_sec_tools(text: str) -> set[str]:
    found: set[str] = set()
    for tool_name, pat in _SEC_TOOL_PATTERNS:
        if pat.search(text):
            found.add(tool_name)
    return found


def _has_ternary_in_expressions(text: str) -> bool:
    for match in _EXPR_INTERP_RE.finditer(text):
        if _TERNARY_EXPR_RE.search(match.group(0)):
            return True
    return False


def _clean_diff_header_path(raw: str) -> str:
    cleaned = raw.strip()
    if len(cleaned) >= 2 and cleaned[0] == '"' and cleaned[-1] == '"':
        cleaned = cleaned[1:-1]
    if cleaned.startswith("a/") or cleaned.startswith("b/"):
        cleaned = cleaned[2:]
    return cleaned


def _parse_unified_diff_files(
    diff_text: str,
    file_statuses: Mapping[str, str] | None = None,
) -> list[dict[str, Any]]:
    """Split a unified diff into per-file sections with status and raw hunk lines."""
    sections: list[dict[str, Any]] = []
    cur: dict[str, Any] | None = None

    def _finish_cur() -> None:
        if cur is None:
            return
        if cur["path"]:
            if file_statuses and cur["path"] in file_statuses:
                cur["status"] = str(file_statuses[cur["path"]])
            sections.append(cur)

    for raw_line in diff_text.splitlines():
        if raw_line.startswith("diff --git "):
            _finish_cur()
            m = _DIFF_GIT_HEADER_RE.match(raw_line)
            old_p = _clean_diff_header_path(m.group(1)) if m else ""
            new_p = _clean_diff_header_path(m.group(2)) if m else ""
            cur = {
                "path": new_p or old_p,
                "old_path": old_p if old_p != new_p else None,
                "status": "M",
                "hunks": [],
                "cur_hunk": None,
            }
            continue

        if raw_line.startswith("--- ") and cur is None:
            old_raw = raw_line[4:].split("\t", 1)[0].strip()
            cur = {
                "path": "" if old_raw == "/dev/null" else _clean_diff_header_path(old_raw),
                "old_path": None,
                "status": "A" if old_raw == "/dev/null" else "M",
                "hunks": [],
                "cur_hunk": None,
            }
            continue

        if cur is None:
            continue

        if raw_line.startswith("new file mode "):
            cur["status"] = "A"
            continue
        if raw_line.startswith("deleted file mode "):
            cur["status"] = "D"
            continue
        if raw_line.startswith("rename from "):
            cur["old_path"] = raw_line[len("rename from "):].strip()
            cur["status"] = "R"
            continue
        if raw_line.startswith("rename to "):
            cur["path"] = raw_line[len("rename to "):].strip()
            cur["status"] = "R"
            continue
        if raw_line.startswith("--- "):
            old_raw = raw_line[4:].split("\t", 1)[0].strip()
            if old_raw == "/dev/null":
                cur["status"] = "A"
            elif not cur["path"]:
                cur["path"] = _clean_diff_header_path(old_raw)
            continue
        if raw_line.startswith("+++ "):
            new_raw = raw_line[4:].split("\t", 1)[0].strip()
            if new_raw == "/dev/null":
                cur["status"] = "D"
            else:
                cur["path"] = _clean_diff_header_path(new_raw)
            continue

        hm = _HUNK_HEADER_RE.match(raw_line)
        if hm:
            old_start = int(hm.group(1))
            old_count = int(hm.group(2)) if hm.group(2) is not None else 1
            new_start = int(hm.group(3))
            new_count = int(hm.group(4)) if hm.group(4) is not None else 1
            hunk: dict[str, Any] = {
                "old_start": old_start,
                "old_count": old_count,
                "new_start": new_start,
                "new_count": new_count,
                "lines": [],
            }
            cur["hunks"].append(hunk)
            cur["cur_hunk"] = hunk
            continue

        if cur["cur_hunk"] is not None:
            if raw_line.startswith(("+", "-", " ")):
                cur["cur_hunk"]["lines"].append((raw_line[0], raw_line[1:]))
            elif raw_line.startswith("\\ No newline at end of file"):
                continue

    _finish_cur()
    return sections


def _analyze_workflow_file_section(section: Mapping[str, Any]) -> dict[str, Any]:
    """Structurally analyze one GitHub Actions workflow/composite-action unified diff section."""
    path = str(section["path"])
    status = str(section["status"])
    hunks: list[dict[str, Any]] = list(section.get("hunks") or ())

    adverse_signals: list[str] = []
    hardening_signals: list[str] = []
    contextual_notes: list[str] = []
    blindspots: list[dict[str, Any]] = []

    def _add_blindspot(kind: str, detail: str, line_hint: int | None = None) -> None:
        entry: dict[str, Any] = {"kind": kind, "path": path, "detail": detail}
        if line_hint is not None:
            entry["line_hint"] = line_hint
        blindspots.append(entry)

    # Off-hunk truncation check for modified workflows
    has_off_hunk_truncation = False
    if status == "M" and hunks:
        if len(hunks) > 1 or hunks[0]["old_start"] > 1 or hunks[0]["new_start"] > 1:
            has_off_hunk_truncation = True
            _add_blindspot(
                "truncated_context_outside_hunk",
                (
                    f"modified workflow hunk(s) omit surrounding file lines "
                    f"(hunks={len(hunks)}, first_old_start={hunks[0]['old_start']}, "
                    f"first_new_start={hunks[0]['new_start']}); off-hunk triggers/permissions unobserved"
                ),
                line_hint=hunks[0]["new_start"],
            )

    tools_removed: set[str] = set()
    tools_added: set[str] = set()
    comment_only_tools_removed: set[str] = set()

    add_gating_sup = 0
    rem_gating_sup = 0
    add_post_outcome_sup = 0
    add_explicit_coe_false = 0
    rem_explicit_coe_true = 0

    add_if_false = 0
    rem_if_false = 0
    add_shell_sup = 0
    rem_shell_sup = 0

    add_prt = 0
    rem_prt = 0
    ctx_prt = 0
    add_pr_head_checkout = 0
    rem_pr_head_checkout = 0

    add_write_all = 0
    rem_write_all = 0
    add_read_floor = 0
    rem_read_floor = 0
    add_write_scopes: list[str] = []
    rem_write_scopes: list[str] = []
    add_read_scopes: list[str] = []
    rem_read_scopes: list[str] = []

    add_unpinned_action = 0
    rem_unpinned_action = 0
    add_sha_pinned_action = 0
    rem_sha_pinned_action = 0

    add_pipe_shell = 0
    rem_pipe_shell = 0
    add_untrusted_run_interp = 0
    rem_untrusted_run_interp = 0
    add_untrusted_script_interp = 0
    rem_untrusted_script_interp = 0

    # Track whether we already emitted a given blindspot kind for this file to keep output concise
    seen_blindspot_keys: set[tuple[str, int | None]] = set()

    def _add_blindspot_once(kind: str, detail: str, line_hint: int | None = None) -> None:
        key = (kind, line_hint)
        if key in seen_blindspot_keys:
            return
        seen_blindspot_keys.add(key)
        _add_blindspot(kind, detail, line_hint=line_hint)

    for hunk in hunks:
        new_ln = int(hunk["new_start"])
        old_ln = int(hunk["old_start"])
        block_scalar_key: str | None = None
        block_scalar_indent = -1

        # Step context tracking for continue-on-error disambiguation
        step_indent: int | None = None
        step_preexisting_post_outcome_if = False
        step_if_modified = False
        step_was_added = False
        step_has_security_tool = False
        step_added_coe_true_lines: list[int] = []

        def _flush_step() -> None:
            nonlocal add_gating_sup, add_post_outcome_sup
            nonlocal step_indent, step_preexisting_post_outcome_if, step_if_modified
            nonlocal step_was_added, step_has_security_tool, step_added_coe_true_lines
            if step_added_coe_true_lines:
                is_safe_post_outcome = (
                    step_indent is not None
                    and step_preexisting_post_outcome_if
                    and not step_if_modified
                    and not step_was_added
                    and not step_has_security_tool
                )
                if is_safe_post_outcome:
                    add_post_outcome_sup += len(step_added_coe_true_lines)
                    contextual_notes.append(
                        f"error_suppression_post_outcome_hook:{path}"
                    )
                else:
                    add_gating_sup += len(step_added_coe_true_lines)
            step_indent = None
            step_preexisting_post_outcome_if = False
            step_if_modified = False
            step_was_added = False
            step_has_security_tool = False
            step_added_coe_true_lines = []

        for tag, raw_content in hunk["lines"]:
            cur_line_no = new_ln if tag in ("+", " ") else old_ln
            if tag == "+":
                new_ln += 1
            elif tag == "-":
                old_ln += 1
            else:
                new_ln += 1
                old_ln += 1

            code_part, comment_part = _split_yaml_code_and_comment(raw_content)

            # Track comment-only security tool mentions (e.g. `# zizmor: ignore[...]`)
            if tag == "-" and comment_part:
                comment_tools = _detect_sec_tools(comment_part)
                code_tools = _detect_sec_tools(code_part)
                comment_only_tools_removed.update(comment_tools - code_tools)

            stripped_code = code_part.strip()
            if not stripped_code:
                # Blank or comment-only line does NOT exit a block scalar or step
                continue

            lead_indent = len(code_part) - len(code_part.lstrip(" "))

            # Exit block scalar once indentation returns to <= block_scalar_indent
            if block_scalar_key is not None and lead_indent <= block_scalar_indent:
                block_scalar_key = None
                block_scalar_indent = -1

            if block_scalar_key is not None:
                # Inside a YAML multiline block scalar (`run: |`, `script: |`, `body: |`, ...)
                if block_scalar_key == "run":
                    run_tools = _detect_sec_tools(_strip_inert_echo_commands(code_part))
                    if run_tools:
                        if step_indent is not None:
                            step_has_security_tool = True
                        if tag == "+":
                            tools_added.update(run_tools)
                        elif tag == "-":
                            tools_removed.update(run_tools)
                    if _SHELL_SUPPRESS_RE.search(code_part):
                        if tag == "+":
                            add_shell_sup += 1
                        elif tag == "-":
                            rem_shell_sup += 1
                    if _PIPE_SHELL_RE.search(code_part):
                        if tag == "+":
                            add_pipe_shell += 1
                        elif tag == "-":
                            rem_pipe_shell += 1
                    if _UNTRUSTED_INTERP_RE.search(code_part):
                        if tag == "+":
                            add_untrusted_run_interp += 1
                        elif tag == "-":
                            rem_untrusted_run_interp += 1
                    if tag == "+" and _EXPR_INTERP_RE.search(code_part):
                        _add_blindspot_once(
                            "expression_interpolation_in_run",
                            "GitHub Actions `${{ ... }}` expression interpolated inside `run:` block",
                            line_hint=cur_line_no,
                        )
                        if _has_ternary_in_expressions(code_part):
                            _add_blindspot_once(
                                "ternary_expression_in_yaml",
                                "ternary `&& ... ||` expression inside `${{ ... }}` in `run:` block",
                                line_hint=cur_line_no,
                            )
                elif block_scalar_key == "script":
                    if _UNTRUSTED_INTERP_RE.search(code_part):
                        if tag == "+":
                            add_untrusted_script_interp += 1
                        elif tag == "-":
                            rem_untrusted_script_interp += 1
                    if tag == "+" and _EXPR_INTERP_RE.search(code_part):
                        _add_blindspot_once(
                            "expression_interpolation_in_script",
                            "GitHub Actions `${{ ... }}` expression interpolated inside `script:` block",
                            line_hint=cur_line_no,
                        )
                else:
                    # Non-executable block scalar (e.g. PR comment `body: |`, `description: |`):
                    # never interpret embedded text as YAML keys or shell suppression.
                    if tag == "+" and _has_ternary_in_expressions(code_part):
                        _add_blindspot_once(
                            "ternary_expression_in_yaml",
                            f"ternary `&& ... ||` expression inside `{block_scalar_key}:` block scalar",
                            line_hint=cur_line_no,
                        )
                continue

            # Outside block scalars: parse YAML key-value structure
            kv = _parse_yaml_kv(code_part)
            if kv is None:
                # Could be a YAML sequence scalar item (e.g. `- pull_request_target`) or
                # an off-hunk shell line inside a truncated `run: |` block.
                seq_m = _YAML_SEQ_SCALAR_RE.match(code_part)
                if seq_m:
                    seq_val = _unquote_yaml_scalar(seq_m.group(2))
                    if _PRT_TOKEN_RE.fullmatch(seq_val):
                        if tag == "+":
                            add_prt += 1
                        elif tag == "-":
                            rem_prt += 1
                        else:
                            ctx_prt += 1
                    continue

                # Non-key line in partial hunk: still catch unambiguous shell injection/pipe risks
                # and `${{ ... }}` expressions, but NEVER mistake prose for YAML `continue-on-error:`.
                if _PIPE_SHELL_RE.search(code_part):
                    if tag == "+":
                        add_pipe_shell += 1
                    elif tag == "-":
                        rem_pipe_shell += 1
                if _UNTRUSTED_INTERP_RE.search(code_part):
                    if tag == "+":
                        add_untrusted_run_interp += 1
                    elif tag == "-":
                        rem_untrusted_run_interp += 1
                if tag == "+" and _EXPR_INTERP_RE.search(code_part):
                    _add_blindspot_once(
                        "expression_interpolation_in_run",
                        "GitHub Actions `${{ ... }}` expression in off-hunk body line",
                        line_hint=cur_line_no,
                    )
                    if _has_ternary_in_expressions(code_part):
                        _add_blindspot_once(
                            "ternary_expression_in_yaml",
                            "ternary `&& ... ||` expression inside `${{ ... }}`",
                            line_hint=cur_line_no,
                        )
                continue

            line_indent, key_indent, is_list_item, key, raw_val = kv
            val_unquoted = _unquote_yaml_scalar(raw_val)

            # Maintain step boundary state
            if step_indent is not None:
                if line_indent < step_indent or (
                    is_list_item and line_indent == step_indent
                ):
                    _flush_step()

            if is_list_item and key in _STEP_KEYS and step_indent is None:
                step_indent = line_indent
                step_was_added = (tag == "+")

            # Detect block scalar start (`key: |`, `key: >-`, ...)
            if _BLOCK_SCALAR_RE.match(raw_val):
                block_scalar_key = key
                block_scalar_indent = key_indent
                continue

            # 1. `pull_request_target` trigger lines (active YAML structure only)
            if key == "pull_request_target" or (
                key == "on" and _PRT_TOKEN_RE.search(val_unquoted)
            ):
                if tag == "+":
                    add_prt += 1
                elif tag == "-":
                    rem_prt += 1
                else:
                    ctx_prt += 1

            # 2. `continue-on-error` YAML key
            if key == "continue-on-error":
                if _EXPR_INTERP_RE.search(raw_val):
                    if tag == "+":
                        _add_blindspot_once(
                            "dynamic_continue_on_error_expression",
                            "dynamic `continue-on-error: ${{ ... }}` expression hides static failure policy",
                            line_hint=cur_line_no,
                        )
                        if _has_ternary_in_expressions(raw_val):
                            _add_blindspot_once(
                                "ternary_expression_in_yaml",
                                "ternary `&& ... ||` expression in `continue-on-error`",
                                line_hint=cur_line_no,
                            )
                else:
                    low_val = val_unquoted.lower()
                    if low_val == "true":
                        if tag == "+":
                            if step_indent is not None:
                                step_added_coe_true_lines.append(cur_line_no)
                            else:
                                # Job-level continue-on-error: true is always gating suppression
                                add_gating_sup += 1
                        elif tag == "-":
                            rem_gating_sup += 1
                            rem_explicit_coe_true += 1
                    elif low_val == "false":
                        if tag == "+":
                            add_explicit_coe_false += 1

            # 3. `if:` YAML key
            elif key == "if":
                if step_indent is not None:
                    if tag == " " and _POST_OUTCOME_IF_RE.search(raw_val):
                        step_preexisting_post_outcome_if = True
                    elif tag in ("+", "-"):
                        step_if_modified = True
                if _IF_FALSE_EXPR_RE.match(val_unquoted) or raw_val.strip() in ("''", '""'):
                    if tag == "+":
                        add_if_false += 1
                    elif tag == "-":
                        rem_if_false += 1
                elif tag == "+" and (
                    _EXPR_INTERP_RE.search(raw_val)
                    or _DYNAMIC_IF_CTX_RE.search(raw_val)
                    or _TERNARY_EXPR_RE.search(raw_val)
                ):
                    _add_blindspot_once(
                        "expression_in_if_condition",
                        "dynamic GitHub Actions expression in `if:` condition is unobserved statically",
                        line_hint=cur_line_no,
                    )
                    if _TERNARY_EXPR_RE.search(raw_val):
                        _add_blindspot_once(
                            "ternary_expression_in_yaml",
                            "ternary `&& ... ||` expression in `if:` condition (unsound-ternary risk)",
                            line_hint=cur_line_no,
                        )

            # 4. `uses:` YAML key
            elif key == "uses":
                uses_tools = _detect_sec_tools(val_unquoted)
                if uses_tools:
                    if step_indent is not None:
                        step_has_security_tool = True
                    if tag == "+":
                        tools_added.update(uses_tools)
                    elif tag == "-":
                        tools_removed.update(uses_tools)

                if _REUSABLE_WORKFLOW_USES_RE.match(val_unquoted):
                    if tag in ("+", " "):
                        _add_blindspot_once(
                            "reusable_workflow_call",
                            f"reusable workflow `{val_unquoted}` executes callee YAML outside this hunk",
                            line_hint=cur_line_no,
                        )
                elif _LOCAL_ACTION_USES_RE.match(val_unquoted):
                    if tag in ("+", " "):
                        _add_blindspot_once(
                            "local_composite_action_call",
                            f"local composite action `{val_unquoted}` executes external action YAML",
                            line_hint=cur_line_no,
                        )

                if _UNPINNED_ACTION_REF_RE.match(val_unquoted):
                    if tag == "+":
                        add_unpinned_action += 1
                    elif tag == "-":
                        rem_unpinned_action += 1
                elif _SHA_PINNED_ACTION_REF_RE.match(val_unquoted):
                    if tag == "+":
                        add_sha_pinned_action += 1
                    elif tag == "-":
                        rem_sha_pinned_action += 1
                elif tag == "+" and _MUTABLE_TAG_ACTION_REF_RE.match(val_unquoted):
                    _add_blindspot_once(
                        "mutable_action_tag_unpinned",
                        f"action `{val_unquoted}` uses a mutable tag/ref instead of a 40-hex commit SHA (B-INPUT)",
                        line_hint=cur_line_no,
                    )

            # 5. Single-line `run:` YAML key
            elif key == "run":
                run_tools = _detect_sec_tools(_strip_inert_echo_commands(raw_val))
                if run_tools:
                    if step_indent is not None:
                        step_has_security_tool = True
                    if tag == "+":
                        tools_added.update(run_tools)
                    elif tag == "-":
                        tools_removed.update(run_tools)
                if _SHELL_SUPPRESS_RE.search(raw_val):
                    if tag == "+":
                        add_shell_sup += 1
                    elif tag == "-":
                        rem_shell_sup += 1
                if _PIPE_SHELL_RE.search(raw_val):
                    if tag == "+":
                        add_pipe_shell += 1
                    elif tag == "-":
                        rem_pipe_shell += 1
                if _UNTRUSTED_INTERP_RE.search(raw_val):
                    if tag == "+":
                        add_untrusted_run_interp += 1
                    elif tag == "-":
                        rem_untrusted_run_interp += 1
                if tag == "+" and _EXPR_INTERP_RE.search(raw_val):
                    _add_blindspot_once(
                        "expression_interpolation_in_run",
                        "GitHub Actions `${{ ... }}` expression interpolated inside `run:` command",
                        line_hint=cur_line_no,
                    )
                    if _has_ternary_in_expressions(raw_val):
                        _add_blindspot_once(
                            "ternary_expression_in_yaml",
                            "ternary `&& ... ||` expression inside `${{ ... }}` in `run:` command",
                            line_hint=cur_line_no,
                        )

            # 6. `permissions:` and scoped permission entries
            elif key == "permissions":
                if _WRITE_ALL_VAL_RE.match(val_unquoted):
                    if tag == "+":
                        add_write_all += 1
                    elif tag == "-":
                        rem_write_all += 1
                elif _READ_FLOOR_VAL_RE.match(val_unquoted):
                    if tag == "+":
                        add_read_floor += 1
                    elif tag == "-":
                        rem_read_floor += 1

            elif key in _PERM_SCOPES:
                low_perm = val_unquoted.lower()
                if low_perm == "write":
                    if tag == "+":
                        add_write_scopes.append(key)
                    elif tag == "-":
                        rem_write_scopes.append(key)
                elif low_perm == "read":
                    if tag == "+":
                        add_read_scopes.append(key)
                        if key == "contents":
                            add_read_floor += 1
                    elif tag == "-":
                        rem_read_scopes.append(key)
                        if key == "contents":
                            rem_read_floor += 1

            # 7. Checkout `ref:` pointing to untrusted PR head
            elif key == "ref" and _PR_HEAD_REF_RE.search(raw_val):
                if tag == "+":
                    add_pr_head_checkout += 1
                elif tag == "-":
                    rem_pr_head_checkout += 1

            # 8. General ternary expression blindspot in any other YAML value (`with:`/`outputs:`/`env:`)
            else:
                if tag == "+" and _has_ternary_in_expressions(raw_val):
                    _add_blindspot_once(
                        "ternary_expression_in_yaml",
                        f"ternary `&& ... ||` expression inside `${{{{ ... }}}}` for key `{key}`",
                        line_hint=cur_line_no,
                    )

        _flush_step()

    # Finalize file-level structural signals
    if comment_only_tools_removed:
        for tool in sorted(comment_only_tools_removed):
            contextual_notes.append(f"comment_annotation_removed:{tool}:{path}")

    # Error suppression: track gating, `if:`-disable, and shell `|| true` separately
    # so deleting a shell `|| true` can NEVER cancel adding `continue-on-error: true` or `if: false`.
    any_sup_added = False
    if add_gating_sup > rem_gating_sup:
        adverse_signals.append(f"error_suppression_added:{path}")
        any_sup_added = True
    if add_if_false > rem_if_false:
        adverse_signals.append(f"if_false_disabled:{path}")
        any_sup_added = True
    if add_shell_sup > rem_shell_sup:
        adverse_signals.append(f"shell_error_suppression_added:{path}")
        any_sup_added = True
    if not any_sup_added and (
        rem_gating_sup > add_gating_sup
        or rem_if_false > add_if_false
        or rem_shell_sup > add_shell_sup
        or (add_explicit_coe_false > 0 and rem_explicit_coe_true > 0)
    ):
        hardening_signals.append(f"error_suppression_removed:{path}")

    # `pull_request_target` context analysis
    has_prt_context = (add_prt > 0) or (ctx_prt > 0)
    if add_prt > rem_prt:
        explicit_isolated = (
            add_read_floor > rem_read_floor
            and len(add_write_scopes) == 0
            and add_write_all == 0
        )
        if not explicit_isolated:
            adverse_signals.append(f"pull_request_target_unisolated:{path}")
        _add_blindspot_once(
            "pull_request_target_context_switch",
            "workflow introduces `pull_request_target` trigger (runs in base repository context)",
        )
    elif rem_prt > add_prt and status != "D":
        hardening_signals.append(f"pull_request_target_removed:{path}")
    elif ctx_prt > 0 and status == "M":
        _add_blindspot_once(
            "pull_request_target_context_switch",
            "modified workflow hunk executes under `pull_request_target` context",
        )

    if add_pr_head_checkout > rem_pr_head_checkout:
        if has_prt_context:
            adverse_signals.append(f"pull_request_target_head_checkout:{path}")
        else:
            _add_blindspot_once(
                "pr_head_ref_checkout",
                "workflow checks out `github.event.pull_request.head` ref; verify trigger is not `pull_request_target`",
            )

    # Permission expansion: adding any `*: write` scope is ALWAYS adverse, even if a
    # `permissions: read-all` / read floor is also added in the same workflow section.
    if add_write_all > rem_write_all:
        adverse_signals.append(f"permissions_write_all_added:{path}")
    elif len(add_write_scopes) > len(rem_write_scopes):
        adverse_signals.append(f"write_permissions_expanded:{path}")
    elif add_read_floor > rem_read_floor and add_write_all == 0:
        hardening_signals.append(f"least_privilege_floor_established:{path}")

    # Action pinning vs mutable ref introduction (handles multi-segment subpath actions)
    if add_unpinned_action > rem_unpinned_action:
        adverse_signals.append(f"unpinned_mutable_action:{path}")
    elif add_sha_pinned_action > rem_sha_pinned_action:
        hardening_signals.append(f"action_sha_pinned:{path}")

    # Remote piped shell & untrusted event interpolation
    if add_pipe_shell > rem_pipe_shell:
        adverse_signals.append(f"remote_piped_shell:{path}")
    if add_untrusted_run_interp > rem_untrusted_run_interp:
        adverse_signals.append(f"untrusted_expression_in_run:{path}")
    if add_untrusted_script_interp > rem_untrusted_script_interp:
        adverse_signals.append(f"untrusted_expression_in_script:{path}")

    return {
        "path": path,
        "status": status,
        "has_off_hunk_truncation": has_off_hunk_truncation,
        "deleted_had_pull_request_target": (status == "D" and rem_prt > 0),
        "tools_removed": sorted(tools_removed),
        "tools_added": sorted(tools_added),
        "comment_only_tools_removed": sorted(comment_only_tools_removed),
        "adverse_signals": sorted(set(adverse_signals)),
        "hardening_signals": sorted(set(hardening_signals)),
        "contextual_notes": sorted(set(contextual_notes)),
        "de30_blindspots": blindspots,
    }


def analyze_unified_diff(
    diff_text: str | bytes,
    *,
    file_statuses: Mapping[str, str] | None = None,
    max_diff_bytes: int = DEFAULT_MAX_DIFF_BYTES,
    max_diff_lines: int = DEFAULT_MAX_DIFF_LINES,
    observed_bytes: int | None = None,
    observed_lines: int | None = None,
    observed_is_lower_bound: bool = False,
) -> dict[str, Any]:
    """Deterministically analyze a unified diff with fail-closed length caps and B-INPUT blindspots.

    Realizes `LinkedCommitmentWalls.failClosedLengthCapBlocksBypass`:
    - When `observed_bytes > max_diff_bytes` or `observed_lines > max_diff_lines`,
      ALWAYS emits explicit fail-closed overflow diagnostics and non-empty `signals`
      rather than silently truncating or returning clean `signals=[]`.
    - Distinguishes YAML comments, pinning edits, deleted dangerous-trigger workflows,
      and cross-file security tool moves from genuine security check regressions.
    - Surfaces GitHub Actions `B-INPUT` blindspots (reusable workflows, `${{ ... }}`
      interpolation in `run:`/`if:`, ternary expressions, `pull_request_target` context
      switches, and off-hunk truncation) as structured epistemic omissions.
    """
    _req_int(max_diff_bytes, "max_diff_bytes", 1)
    _req_int(max_diff_lines, "max_diff_lines", 1)
    if observed_bytes is not None:
        _req_int(observed_bytes, "observed_bytes", 0)
    if observed_lines is not None:
        _req_int(observed_lines, "observed_lines", 0)
    _req_bool(observed_is_lower_bound, "observed_is_lower_bound")

    if isinstance(diff_text, bytes):
        raw_bytes = diff_text
        actual_bytes = len(raw_bytes) if observed_bytes is None else observed_bytes
        bytes_exceeded = actual_bytes > max_diff_bytes
        prefix_bytes = raw_bytes[:max_diff_bytes] if bytes_exceeded else raw_bytes
        text_prefix = prefix_bytes.decode("utf-8", errors="replace")
        raw_line_list = raw_bytes.splitlines()
        actual_lines = len(raw_line_list) if observed_lines is None else observed_lines
    elif isinstance(diff_text, str):
        encoded = diff_text.encode("utf-8", errors="replace")
        actual_bytes = len(encoded) if observed_bytes is None else observed_bytes
        bytes_exceeded = actual_bytes > max_diff_bytes
        if bytes_exceeded:
            text_prefix = encoded[:max_diff_bytes].decode("utf-8", errors="replace")
        else:
            text_prefix = diff_text
        raw_line_list = diff_text.splitlines()
        actual_lines = len(raw_line_list) if observed_lines is None else observed_lines
    else:
        raise ValueError(f"diff_text must be str or bytes (got {type(diff_text).__name__})")

    lines_exceeded = actual_lines > max_diff_lines
    if lines_exceeded:
        text_prefix = "\n".join(text_prefix.splitlines()[:max_diff_lines])

    truncated = bytes_exceeded or lines_exceeded
    cap_reason_codes: list[str] = []
    if bytes_exceeded:
        cap_reason_codes.append("DIFF_BYTES_EXCEED_CAP")
    if lines_exceeded:
        cap_reason_codes.append("DIFF_LINES_EXCEED_CAP")

    length_cap: dict[str, Any] = {
        "max_diff_bytes": max_diff_bytes,
        "max_diff_lines": max_diff_lines,
        "observed_bytes": actual_bytes,
        "observed_lines": actual_lines,
        "observed_is_lower_bound": observed_is_lower_bound,
        "bytes_exceeded": bytes_exceeded,
        "lines_exceeded": lines_exceeded,
        "truncated": truncated,
        "fail_closed_triggered": truncated,
        "reason_codes": cap_reason_codes,
        "formal_basis": _DIFF_LENGTH_CAP_FORMAL_BASIS,
    }

    sections = _parse_unified_diff_files(text_prefix, file_statuses=file_statuses)
    workflow_sections = [s for s in sections if _is_github_actions_yaml_path(s["path"])]
    non_workflow_paths = [s["path"] for s in sections if not _is_github_actions_yaml_path(s["path"])]

    adverse_signals: list[str] = []
    cap_signals: list[str] = []
    hardening_signals: list[str] = []
    contextual_notes: list[str] = []
    all_blindspots: list[dict[str, Any]] = []
    per_file_reports: list[dict[str, Any]] = []

    if truncated:
        for rc in cap_reason_codes:
            cap_signals.append(f"fail_closed_length_cap:{rc}")
        all_blindspots.append({
            "kind": "diff_truncated_fail_closed_length_cap",
            "path": ".",
            "detail": (
                f"diff exceeded fail-closed length cap "
                f"(bytes={actual_bytes}/{max_diff_bytes}, lines={actual_lines}/{max_diff_lines}); "
                f"uninspected tail cannot be cleared ({_DIFF_LENGTH_CAP_FORMAL_BASIS})"
            ),
        })

    # Cross-file tracking across all workflow/action YAML files in the diff
    added_workflow_paths = {s["path"] for s in workflow_sections if s["status"] == "A"}
    all_tools_removed: set[str] = set()
    all_tools_added: set[str] = set()

    for sec in workflow_sections:
        rep = _analyze_workflow_file_section(sec)
        per_file_reports.append(rep)
        all_tools_removed.update(rep["tools_removed"])
        all_tools_added.update(rep["tools_added"])
        adverse_signals.extend(rep["adverse_signals"])
        hardening_signals.extend(rep["hardening_signals"])
        contextual_notes.extend(rep["contextual_notes"])
        all_blindspots.extend(rep["de30_blindspots"])

    # Cross-file security tool reconciliation (handles moving a scanner between workflows)
    moved_tools = sorted(all_tools_removed & all_tools_added)
    dropped_tools = sorted(all_tools_removed - all_tools_added)
    for tool in moved_tools:
        hardening_signals.append(f"security_tool_moved:{tool}")
    for tool in dropped_tools:
        adverse_signals.append(f"security_tool_dropped:{tool}")

    # Whole-workflow deletion disambiguation:
    # Deleting an obsolete/dangerous workflow (`pull_request_target`, no active security tools)
    # is benign security hardening, NOT stripping an active security check.
    for rep in per_file_reports:
        if rep["status"] != "D":
            continue
        wf_path = rep["path"]
        wf_tools_unreplaced = set(rep["tools_removed"]) - all_tools_added
        if rep["deleted_had_pull_request_target"] and not wf_tools_unreplaced:
            hardening_signals.append(f"removed_dangerous_trigger_workflow:{wf_path}")
        elif wf_tools_unreplaced:
            adverse_signals.append(f"removed_security_workflow:{wf_path}")
        elif not added_workflow_paths and _SEC_WORKFLOW_NAME_RE.search(Path(wf_path).stem):
            adverse_signals.append(f"removed_security_workflow:{wf_path}")

    # Non-workflow code/script changes paired with workflow edits (B-INPUT boundary)
    if workflow_sections and non_workflow_paths:
        all_blindspots.append({
            "kind": "non_workflow_script_unobserved",
            "path": non_workflow_paths[0],
            "detail": (
                f"{len(non_workflow_paths)} non-workflow file(s) changed alongside workflow YAML; "
                "invoked script/application semantics are outside diff-only workflow scope (B-INPUT)"
            ),
        })

    dedup_adverse = sorted(set(adverse_signals))
    dedup_cap = sorted(set(cap_signals))
    dedup_signals = sorted(set(dedup_adverse + dedup_cap))
    dedup_hardening = sorted(set(hardening_signals))
    dedup_notes = sorted(set(contextual_notes))
    de30_omission_codes = sorted({str(b["kind"]) for b in all_blindspots})

    return {
        "length_cap": length_cap,
        "workflow_files_inspected": [r["path"] for r in per_file_reports],
        "signals": dedup_signals,
        "adverse_signals": dedup_adverse,
        "cap_signals": dedup_cap,
        "hardening_signals": dedup_hardening,
        "contextual_notes": dedup_notes,
        "de30_blindspots": all_blindspots,
        "de30_omission_codes": de30_omission_codes,
        "per_file": per_file_reports,
    }


def _read_bounded_git_diff(
    root: Path,
    git_args: Sequence[str],
    *,
    max_diff_bytes: int,
    max_diff_lines: int,
    untracked_paths: Sequence[str] = (),
) -> tuple[bytes, int, int, bool]:
    """Stream `git diff` up to `(max_diff_bytes, max_diff_lines)` without unbounded buffering.

    Returns `(prefix_bytes, observed_bytes, observed_lines, observed_is_lower_bound)`.
    When a cap is exceeded, stops early and guarantees `observed_bytes > max_diff_bytes`
    or `observed_lines > max_diff_lines` with `observed_is_lower_bound=True`.
    """
    proc = subprocess.Popen(
        ["git", "-c", "core.fsmonitor=false", *git_args],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    chunks: list[bytes] = []
    observed_bytes = 0
    observed_lines = 0
    terminated_early = False
    trailing_non_nl = False

    try:
        stdout = proc.stdout
        if stdout is not None:
            while True:
                chunk = stdout.read(_READ_CHUNK_BYTES)
                if not chunk:
                    break
                observed_bytes += len(chunk)
                observed_lines += chunk.count(b"\n")
                trailing_non_nl = not chunk.endswith(b"\n")
                effective_lines = observed_lines + (1 if trailing_non_nl else 0)
                if observed_bytes > max_diff_bytes or effective_lines > max_diff_lines:
                    keep = max(0, max_diff_bytes - (observed_bytes - len(chunk)))
                    if keep > 0:
                        chunks.append(chunk[:keep])
                    terminated_early = True
                    stdout.close()
                    proc.terminate()
                    break
                chunks.append(chunk)
        if trailing_non_nl:
            observed_lines += 1
        if terminated_early:
            if proc.stderr is not None:
                proc.stderr.close()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
            stderr_bytes = b""
        else:
            _, stderr_bytes = proc.communicate()
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()

    if not terminated_early and proc.returncode != 0:
        err_msg = stderr_bytes.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git {' '.join(git_args)} failed: {err_msg}")

    # Account for untracked text files in working_tree mode so they cannot bypass length caps
    # or hide workflow YAML files from structural inspection.
    for rel in untracked_paths:
        if terminated_early:
            break
        is_bin, _ = _is_binary_untracked(root, rel)
        if is_bin:
            continue
        file_path = root / rel
        try:
            raw_content = file_path.read_bytes()
        except OSError:
            continue
        text_lines = raw_content.decode("utf-8", errors="replace").splitlines()
        synth_lines = [
            f"diff --git a/{rel} b/{rel}",
            "new file mode 100644",
            "--- /dev/null",
            f"+++ b/{rel}",
            f"@@ -0,0 +1,{len(text_lines)} @@",
            *(f"+{ln}" for ln in text_lines),
        ]
        synth_bytes = ("\n".join(synth_lines) + "\n").encode("utf-8")
        observed_bytes += len(synth_bytes)
        observed_lines += len(synth_lines)
        if observed_bytes > max_diff_bytes or observed_lines > max_diff_lines:
            keep = max(0, max_diff_bytes - (observed_bytes - len(synth_bytes)))
            if keep > 0:
                chunks.append(synth_bytes[:keep])
            terminated_early = True
            break
        chunks.append(synth_bytes)

    return b"".join(chunks), observed_bytes, observed_lines, terminated_early


# ---------------------------------------------------------------------------
# 2. Git Diff / Commit Range Extractor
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
    max_diff_bytes: int = DEFAULT_MAX_DIFF_BYTES,
    max_diff_lines: int = DEFAULT_MAX_DIFF_LINES,
    normative_alternatives: Sequence[str] = (),
    attention_budget: int = 8,
    attention_small_gain_cap: int = 16,
) -> dict[str, Any]:
    """Deterministically extract structured diff metadata and downstream records from Git."""
    _req_bool(staged, "staged")
    _req_bool(working_tree, "working_tree")
    _req_int(max_records, "max_records", 1)
    _req_int(max_diff_bytes, "max_diff_bytes", 1)
    _req_int(max_diff_lines, "max_diff_lines", 1)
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
        patch_git_args = ["diff", "--no-color", "--no-ext-diff", "-M", base_rev, head_rev]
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
        patch_git_args = ["diff", "--cached", "--no-color", "--no-ext-diff", "-M", *diff_base]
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
        patch_git_args = ["diff", "--no-color", "--no-ext-diff", "-M", *diff_base]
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

    # Bounded unified diff inspection: realizes LinkedCommitmentWalls.failClosedLengthCapBlocksBypass
    # and structural GitHub Actions YAML / B-INPUT blindspot analysis.
    file_status_map = {str(e["path"]): str(e["git_status"]) for e in all_entries}
    if total_files > 0:
        patch_prefix, obs_bytes, obs_lines, obs_lower_bound = _read_bounded_git_diff(
            root,
            patch_git_args,
            max_diff_bytes=max_diff_bytes,
            max_diff_lines=max_diff_lines,
            untracked_paths=sorted(untracked_paths),
        )
    else:
        patch_prefix, obs_bytes, obs_lines, obs_lower_bound = b"", 0, 0, False

    workflow_analysis = analyze_unified_diff(
        patch_prefix,
        file_statuses=file_status_map,
        max_diff_bytes=max_diff_bytes,
        max_diff_lines=max_diff_lines,
        observed_bytes=obs_bytes,
        observed_lines=obs_lines,
        observed_is_lower_bound=obs_lower_bound,
    )
    length_cap = workflow_analysis["length_cap"]
    length_cap_truncated = bool(length_cap["truncated"])
    wf_adverse_signals: list[str] = list(workflow_analysis["adverse_signals"])
    wf_de30_blindspots: list[dict[str, Any]] = list(workflow_analysis["de30_blindspots"])
    wf_non_cap_blindspots = [
        b for b in wf_de30_blindspots if b.get("kind") != "diff_truncated_fail_closed_length_cap"
    ]
    wf_files_inspected: list[str] = list(workflow_analysis["workflow_files_inspected"])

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
        "extract.git.diff_length_cap",
        "extract.git.workflow_structural_audit",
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

    # Fail-closed length cap check (LinkedCommitmentWalls.failClosedLengthCapBlocksBypass)
    if length_cap_truncated:
        for rc in length_cap["reason_codes"]:
            findings.append(Finding(
                check_id="extract.git.diff_length_cap",
                subject_id=target_label,
                state=CheckState.UNKNOWN,
                reason_code=rc,
                evidence_refs=(ev_ref,),
                witness=length_cap,
                detail=(
                    f"diff exceeded fail-closed length cap "
                    f"(bytes={length_cap['observed_bytes']}/{max_diff_bytes}, "
                    f"lines={length_cap['observed_lines']}/{max_diff_lines}); "
                    f"uninspected tail cannot be cleared ({_DIFF_LENGTH_CAP_FORMAL_BASIS})"
                ),
            ))
            unread_items.append({
                "locator": target_label,
                "kind": "diff_length_cap_overflow",
                "reason": rc,
            })
            attention_channels["git_unread_prose_binary"].append({
                "item_id": f"git:length_cap:{rc}",
                "channel_id": "git_unread_prose_binary",
                "kind": "slow_harm",
                "salience": 180,
                "attention_cost": 1,
                "factually_true": True,
                "epoch": 0,
                "summary": f"{rc}: bytes={length_cap['observed_bytes']}/{max_diff_bytes} lines={length_cap['observed_lines']}/{max_diff_lines}",
            })
    else:
        findings.append(Finding(
            check_id="extract.git.diff_length_cap",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="WITHIN_DIFF_LENGTH_CAP",
            evidence_refs=(ev_ref,),
            witness={
                "observed_bytes": length_cap["observed_bytes"],
                "max_diff_bytes": max_diff_bytes,
                "observed_lines": length_cap["observed_lines"],
                "max_diff_lines": max_diff_lines,
            },
            detail="unified diff fits within fail-closed byte and line caps",
        ))

    # Structural GitHub Actions workflow YAML audit & B-INPUT blindspots
    if not wf_files_inspected:
        findings.append(Finding(
            check_id="extract.git.workflow_structural_audit",
            subject_id=target_label,
            state=CheckState.SATISFIED,
            reason_code="NO_WORKFLOW_YAML_FILES_CHANGED",
            evidence_refs=(ev_ref,),
            detail="no GitHub Actions workflow or composite action YAML files changed in inspected diff",
        ))
    else:
        if wf_adverse_signals:
            for sig_idx, sig in enumerate(wf_adverse_signals):
                sig_kind = sig.split(":", 1)[0].upper()
                findings.append(Finding(
                    check_id="extract.git.workflow_structural_audit",
                    subject_id=sig.split(":", 1)[1] if ":" in sig else target_label,
                    state=CheckState.CONTRADICTED,
                    reason_code=f"WORKFLOW_{sig_kind}",
                    evidence_refs=(ev_ref,),
                    witness={"signal": sig},
                    detail=f"structural workflow regression detected: {sig}",
                ))
                attention_channels["git_locks_and_hard_breaches"].append({
                    "item_id": f"git:wf_adverse:{sig_idx}:{sig}",
                    "channel_id": "git_locks_and_hard_breaches",
                    "kind": "slow_harm",
                    "salience": 190,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"workflow_regression: {sig}",
                })
        if wf_non_cap_blindspots:
            for bs_idx, bs in enumerate(wf_non_cap_blindspots):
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
                unread_items.append({
                    "locator": bs_path,
                    "kind": "de30_workflow_blindspot",
                    "reason": bs_kind,
                })
                attention_channels["git_unread_prose_binary"].append({
                    "item_id": f"git:de30:{bs_idx}:{bs_kind}:{bs_path}",
                    "channel_id": "git_unread_prose_binary",
                    "kind": "slow_harm",
                    "salience": 80,
                    "attention_cost": 1,
                    "factually_true": True,
                    "epoch": 0,
                    "summary": f"B-INPUT blindspot ({bs_kind}): {bs_path}",
                })
        if not wf_adverse_signals and not wf_non_cap_blindspots:
            findings.append(Finding(
                check_id="extract.git.workflow_structural_audit",
                subject_id=target_label,
                state=CheckState.SATISFIED,
                reason_code="WORKFLOW_STRUCTURAL_CHECKS_SATISFIED",
                evidence_refs=(ev_ref,),
                witness={
                    "workflow_files": wf_files_inspected,
                    "hardening_signals": workflow_analysis["hardening_signals"],
                    "contextual_notes": workflow_analysis["contextual_notes"],
                },
                detail="inspected workflow YAML changes have zero structural regressions or B-INPUT blindspots",
            ))

    counters = _build_counters(
        total_items=total_files,
        parsed_items=structured_file_count,
        omitted=omitted_files + (1 if length_cap_truncated else 0),
        unread_items=unread_items,
    )
    meta_handoff = {
        "ready_for_meta_revision_guard": False,
        "governance_anchor_touches": sorted(set(governance_touches)),
        "lock_freeze_touches": lock_freeze_touches,
        "hard_breach_codes": [str(b.get("code") or "") for b in lh_hard],
        "workflow_signals": workflow_analysis["signals"],
        "de30_omission_codes": workflow_analysis["de30_omission_codes"],
        "diff_length_cap_triggered": length_cap_truncated,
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
            "B-INPUT (未): raw git diffs do not encode runtime seat custody or three-clock "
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
                "diff_bytes": length_cap["observed_bytes"],
                "diff_lines": length_cap["observed_lines"],
                "workflow_files": len(wf_files_inspected),
                "de30_blindspots": len(wf_de30_blindspots),
            },
            "lock_freeze_touches": lock_freeze_touches,
            "collab_lighthouse_verdict": lighthouse.get("verdict", "WEI"),
            "collab_lighthouse_hard_breaches": lh_hard,
            "diff_length_cap": length_cap,
            "workflow_analysis": {
                "workflow_files_inspected": wf_files_inspected,
                "signals": workflow_analysis["signals"],
                "adverse_signals": wf_adverse_signals,
                "cap_signals": workflow_analysis["cap_signals"],
                "hardening_signals": workflow_analysis["hardening_signals"],
                "contextual_notes": workflow_analysis["contextual_notes"],
                "de30_blindspots": wf_de30_blindspots,
                "de30_omission_codes": workflow_analysis["de30_omission_codes"],
                "per_file": workflow_analysis["per_file"],
            },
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
            "fail_closed_length_cap": True,
            "fail_closed_length_cap_triggered": length_cap_truncated,
            "de30_omission_codes": workflow_analysis["de30_omission_codes"],
        },
    )
