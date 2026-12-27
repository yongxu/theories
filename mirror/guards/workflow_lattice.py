"""Full-tree GitHub Actions permission-lattice & workflow-inventory diff tool.

Compares complete `.github/workflows/*.yml` and `*.yaml` trees rather than
truncated git diff hunks, separating exact lattice `facts` (including
comment-preserving inline scanner-suppression directive deltas) from `findings`
and `verdict` (`CLEAN` / `HARDENING_ONLY` / `REVIEW_REQUIRED` /
`PARSE_INCOMPLETE`).

Honest limits (`B-INPUT`, `验 ⊭`, `独 ⊭`):
- Static YAML visibility excludes `run:` shell bodies, inline scripts, and
  external reusable/composite action implementations.
- `IMPLICIT_DEFAULT` depends on repository/organization default `GITHUB_TOKEN`
  settings that do not live inside workflow YAML.
- Retained write scopes under `IMPLICIT_DEFAULT -> EXPLICIT_MAP` hardening are
  disclosed transparently for human judgment (`独 ⊭`), never auto-approved.
- Unsupported YAML constructs (anchors, aliases, merge keys, tags, multi-doc
  streams, tab indentation, duplicate keys, malformed syntax) fail closed with
  `PARSE_LIMITATION` / `PARSE_INCOMPLETE` for changed/added/deleted workflows
  and any unchanged local reusable workflows transitively referenced via `uses:`.
  Unreferenced byte-identical unchanged workflows with parse limitations are
  disclosed under `facts.unchanged_parse_limitations` and `de30_omissions`
  without blocking the verdict.

Pure Python 3.11+ standard library only (`PATH=""` safe), `python3 -B -O` safe:
- Zero floating-point literals or float math (exact `int` only).
- Zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
import sys
from typing import Any, Sequence

SCHEMA_VERSION = "open-mirror-workflow-lattice/v1"

VERDICT_CLEAN = "CLEAN"
VERDICT_HARDENING_ONLY = "HARDENING_ONLY"
VERDICT_REVIEW_REQUIRED = "REVIEW_REQUIRED"
VERDICT_PARSE_INCOMPLETE = "PARSE_INCOMPLETE"

EXIT_CODES: dict[str, int] = {
    VERDICT_CLEAN: 0,
    VERDICT_HARDENING_ONLY: 0,
    VERDICT_REVIEW_REQUIRED: 1,
    VERDICT_PARSE_INCOMPLETE: 2,
}

PERM_NONE = 0
PERM_READ = 1
PERM_WRITE = 2
PERM_LEVEL_BY_NAME: dict[str, int] = {
    "none": PERM_NONE,
    "read": PERM_READ,
    "write": PERM_WRITE,
}
PERM_NAME_BY_LEVEL: dict[int, str] = {
    PERM_NONE: "none",
    PERM_READ: "read",
    PERM_WRITE: "write",
}

KIND_IMPLICIT_DEFAULT = "IMPLICIT_DEFAULT"
KIND_EXPLICIT_MAP = "EXPLICIT_MAP"

NORMATIVE_NOTICE = (
    "独 ⊭: retained write scopes and workflow changes are disclosed for human "
    "judgment; lattice facts are never an approval."
)

STANDARD_DE30_OMISSIONS: tuple[dict[str, str], ...] = (
    {
        "code": "RUN_SHELL_BODIES_OPAQUE",
        "detail": (
            "run: shell bodies and inline scripts are outside static YAML "
            "permission-lattice visibility (B-INPUT)."
        ),
    },
    {
        "code": "EXTERNAL_ACTIONS_OPAQUE",
        "detail": (
            "External reusable workflows and composite actions referenced by "
            "uses: are not recursively parsed (B-INPUT)."
        ),
    },
    {
        "code": "RUNTIME_ORG_DEFAULTS_UNKNOWN",
        "detail": (
            "Effective permissions of IMPLICIT_DEFAULT depend on repository or "
            "organization default GITHUB_TOKEN settings outside workflow YAML "
            "(B-INPUT)."
        ),
    },
)

_SHA40_RE = re.compile(r"^[0-9a-fA-F]{40}$")
_DOCKER_DIGEST_RE = re.compile(r"@sha256:[0-9a-fA-F]{64}$")
_EMPTY_FLOW_MAP_RE = re.compile(r"^\{\s*\}$")
_BLOCK_HEADER_RE = re.compile(r"^([|>])([+-]?[1-9]?|[1-9]?[+-]?)$")
_ANCHOR_RE = re.compile(r"^&[A-Za-z0-9_-]+(?:\s|$)")
_ALIAS_RE = re.compile(r"^\*[A-Za-z0-9_-]+(?:\s|$)")
_TAG_RE = re.compile(r"^![!A-Za-z0-9_<>:-]*(?:\s|$)")
_WORKFLOW_EXTS = (".yml", ".yaml")
_GIT_FALLBACK_PATHS = (
    "/usr/bin/git",
    "/opt/homebrew/bin/git",
    "/usr/local/bin/git",
)
_COE_DISABLED = 0
_COE_CONDITIONAL = 1
_COE_UNCONDITIONAL = 2
_COE_UNKNOWN = 3
_MAX_EXPR_DEPTH = 32
_MAX_FLOW_DEPTH = 32
_FALSY_IF_TOKENS = frozenset(
    {
        "false",
        "0",
        "''",
        '""',
        "",
        "null",
        "~",
    }
)
_EXPRESSION_RE = re.compile(r"^\$\{\{(.*)\}\}$", re.DOTALL)
_ZIZMOR_IGNORE_RE = re.compile(
    r"\bzizmor\s*:\s*ignore\b(?:\s*\[([^\]\r\n]*)\]?)?",
    re.IGNORECASE,
)
_POUTINE_IGNORE_RE = re.compile(
    r"\bpoutine\s*:\s*ignore\b(?:\s*\[([^\]\r\n]*)\]?)?",
    re.IGNORECASE,
)
_CODEQL_SUPPRESS_RE = re.compile(
    r"\b(?:codeql|lgtm)\s*(?:\[([^\]\r\n]*)\]?|:\s*ignore\b(?:\s*\[([^\]\r\n]*)\]?)?)",
    re.IGNORECASE,
)
_ACTIONLINT_DISABLE_RE = re.compile(
    r"\bactionlint[-\s:]*disable(?:-(?:line|next-line|file))?\b(?:\s*\[([^\]\r\n]*)\]?|\s*=\s*([A-Za-z0-9_.,-]+))?",
    re.IGNORECASE,
)
_NOSEC_RE = re.compile(
    r"\bnosec\b(?:\s*:?\s*([A-Za-z]\d+(?:\s*,\s*[A-Za-z]\d+)*))?",
    re.IGNORECASE,
)


class WorkflowParseError(ValueError):
    """Structured fail-closed YAML subset parse limitation."""

    def __init__(self, line: int, code: str, detail: str) -> None:
        super().__init__(f"line {line} [{code}]: {detail}")
        self.line = line
        self.code = code
        self.detail = detail


@dataclass(frozen=True)
class PermissionSpec:
    kind: str  # IMPLICIT_DEFAULT | EXPLICIT_MAP
    shorthand: str | None  # None | "empty" | "read-all" | "write-all"
    default_level: int | None  # None for IMPLICIT_DEFAULT; 0/1/2 for EXPLICIT_MAP
    scopes: tuple[tuple[str, int], ...]  # sorted (scope_name, level_int)

    def scope_map(self) -> dict[str, int]:
        return dict(self.scopes)

    def canonical(self) -> tuple[str, int | None, tuple[tuple[str, int], ...]]:
        if self.kind == KIND_IMPLICIT_DEFAULT:
            return (KIND_IMPLICIT_DEFAULT, None, ())
        non_default = tuple(
            (k, v)
            for k, v in sorted(self.scopes)
            if v != self.default_level
        )
        return (KIND_EXPLICIT_MAP, self.default_level, non_default)

    def level_for(self, scope: str) -> int | None:
        if self.kind == KIND_IMPLICIT_DEFAULT:
            return None
        return self.scope_map().get(scope, self.default_level)

    def write_scopes(self) -> list[str]:
        if self.kind == KIND_IMPLICIT_DEFAULT:
            return []
        if self.default_level == PERM_WRITE:
            return ["* (write-all)"]
        return sorted(k for k, v in self.scopes if v == PERM_WRITE)

    def to_dict(self) -> dict[str, Any]:
        if self.kind == KIND_IMPLICIT_DEFAULT:
            return {
                "kind": KIND_IMPLICIT_DEFAULT,
                "shorthand": None,
                "default_level": None,
                "scopes": {},
            }
        return {
            "kind": KIND_EXPLICIT_MAP,
            "shorthand": self.shorthand,
            "default_level": (
                PERM_NAME_BY_LEVEL[self.default_level]
                if self.default_level is not None
                else None
            ),
            "scopes": {
                k: PERM_NAME_BY_LEVEL[v]
                for k, v in sorted(self.scopes)
            },
        }


IMPLICIT_PERMISSIONS = PermissionSpec(
    kind=KIND_IMPLICIT_DEFAULT,
    shorthand=None,
    default_level=None,
    scopes=(),
)


@dataclass(frozen=True)
class StepInfo:
    step_id: str | None
    name: str | None
    uses: str | None
    if_expr: Any
    continue_on_error: Any
    has_if: bool
    has_continue_on_error: bool


@dataclass(frozen=True)
class JobInfo:
    job_id: str
    permissions: PermissionSpec | None  # None means inherit workflow.permissions
    uses: str | None
    if_expr: Any
    continue_on_error: Any
    has_if: bool
    has_continue_on_error: bool
    steps: tuple[StepInfo, ...]


@dataclass(frozen=True)
class SuppressionDirective:
    line: int
    tool: str
    rule: str
    raw_comment: str


@dataclass(frozen=True)
class WorkflowInfo:
    path: str
    permissions: PermissionSpec
    triggers: tuple[str, ...]
    jobs: dict[str, JobInfo]


def _resolve_git_binary() -> str:
    found = shutil.which("git")
    if found:
        return found
    for candidate in _GIT_FALLBACK_PATHS:
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    raise OSError("git executable not found in PATH or standard locations")


def _extract_yaml_comment(text: str) -> tuple[str, str | None]:
    """Split a YAML line into (code_without_comment, comment_body_or_none) outside quotes."""
    in_single = False
    in_double = False
    flow_depth = 0
    at_token_start = True
    idx = 0
    length = len(text)
    while idx < length:
        ch = text[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and text[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\":
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            prev = text[idx - 1] if idx > 0 else " "
            if ch == "#" and (idx == 0 or prev.isspace()):
                return text[:idx].rstrip(), text[idx + 1 :].strip()
            if ch.isspace():
                idx += 1
                continue
            if ch == "'" and at_token_start:
                in_single = True
                at_token_start = False
            elif ch == '"' and at_token_start:
                in_double = True
                at_token_start = False
            elif ch in "{[" and (at_token_start or flow_depth > 0):
                flow_depth += 1
                at_token_start = True
            elif ch in "}]" and flow_depth > 0:
                flow_depth -= 1
                at_token_start = False
            elif ch == "," and flow_depth > 0:
                at_token_start = True
            elif ch == ":" and (
                idx + 1 == length or text[idx + 1].isspace() or flow_depth > 0
            ):
                at_token_start = True
            elif ch == "-" and at_token_start and (
                idx + 1 == length or text[idx + 1].isspace()
            ):
                at_token_start = True
            else:
                at_token_start = False
        idx += 1
    return text.rstrip(), None


def _strip_inline_comment(text: str) -> str:
    """Strip YAML trailing comment `# ...` outside quotes."""
    code_part, _ = _extract_yaml_comment(text)
    return code_part


def _split_suppression_rules(raw_rules: str | None) -> tuple[str, ...]:
    if raw_rules is None:
        return ("*",)
    tokens = [tok.strip().lower() for tok in raw_rules.split(",") if tok.strip()]
    return tuple(tokens) if tokens else ("*",)


def _parse_comment_suppressions(line_no: int, comment: str) -> list[SuppressionDirective]:
    raw_comment = f"#{comment}" if comment and not comment.startswith(" ") else f"# {comment}"
    raw_comment = raw_comment.strip()
    directives: list[SuppressionDirective] = []
    for tool, pattern in (
        ("zizmor", _ZIZMOR_IGNORE_RE),
        ("poutine", _POUTINE_IGNORE_RE),
        ("codeql", _CODEQL_SUPPRESS_RE),
        ("actionlint", _ACTIONLINT_DISABLE_RE),
        ("nosec", _NOSEC_RE),
    ):
        for match in pattern.finditer(comment):
            raw_rules = next((g for g in match.groups() if g is not None), None)
            for rule in _split_suppression_rules(raw_rules):
                directives.append(
                    SuppressionDirective(
                        line=line_no,
                        tool=tool,
                        rule=rule,
                        raw_comment=raw_comment,
                    )
                )
    return directives


def _block_scalar_header_info(code_part: str, base_indent: int) -> tuple[int, str] | None:
    """Return `(parent_indent, header)` when `code_part` opens a YAML block scalar.

    For sequence-mapping lines like `- run: |`, the block scalar's parent
    indentation is the column of `run`, matching `_parse_sequence`'s `item_col`
    rather than the column of `-`.
    """
    stripped = code_part.lstrip(" ")
    if not stripped:
        return None
    parent_indent = base_indent
    body = stripped
    if body.startswith("- "):
        after_dash = body[2:].lstrip(" ")
        item_col = base_indent + (len(body) - len(after_dash))
        if _BLOCK_HEADER_RE.match(after_dash):
            return (base_indent, after_dash)
        body = after_dash
        parent_indent = item_col
    entry = _split_mapping_entry_safe(body)
    if entry is not None:
        candidate = entry[1].strip()
        if _BLOCK_HEADER_RE.match(candidate):
            return (parent_indent, candidate)
    elif _BLOCK_HEADER_RE.match(body):
        return (base_indent, body)
    return None


def _extract_suppression_directives(content: str) -> tuple[SuppressionDirective, ...]:
    """Extract inline scanner-suppression directives from YAML comments only.

    Ignores `#` inside quoted strings and skips lines inside YAML block scalar
    bodies (`|` / `>`), while still scanning trailing comments on block header lines.
    """
    directives: list[SuppressionDirective] = []
    block_parent_indent: int | None = None
    block_content_indent: int | None = None
    raw_lines = content.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    for line_no, raw_line in enumerate(raw_lines, start=1):
        lead_ws = raw_line[: len(raw_line) - len(raw_line.lstrip(" \t"))]
        indent = len(lead_ws.replace("\t", "    "))
        if block_parent_indent is not None:
            if raw_line.strip() == "":
                continue
            if block_content_indent is None:
                if indent > block_parent_indent:
                    block_content_indent = indent
                    continue
                block_parent_indent = None
            elif indent >= block_content_indent:
                continue
            else:
                block_parent_indent = None
                block_content_indent = None

        code_part, comment_part = _extract_yaml_comment(raw_line)
        if comment_part is not None:
            directives.extend(_parse_comment_suppressions(line_no, comment_part))

        header_info = _block_scalar_header_info(code_part, indent)
        if header_info is not None:
            parent_indent, indicator = header_info
            match = _BLOCK_HEADER_RE.match(indicator)
            block_parent_indent = parent_indent
            block_content_indent = None
            if match is not None:
                digits = "".join(ch for ch in match.group(2) if ch.isdigit())
                if digits:
                    explicit = int(digits)
                    if explicit > 0:
                        block_content_indent = parent_indent + explicit
    return tuple(directives)


def _diff_suppression_directives(
    path: str,
    before_dirs: tuple[SuppressionDirective, ...],
    after_dirs: tuple[SuppressionDirective, ...],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    before_counts = Counter((d.tool, d.rule) for d in before_dirs)
    after_counts = Counter((d.tool, d.rule) for d in after_dirs)
    transitions: list[dict[str, Any]] = []
    findings: list[dict[str, Any]] = []

    seen_after: Counter[tuple[str, str]] = Counter()
    for d in after_dirs:
        key = (d.tool, d.rule)
        seen_after[key] += 1
        if seen_after[key] <= before_counts[key]:
            continue
        transitions.append(
            {
                "kind": "added",
                "workflow": path,
                "line": d.line,
                "tool": d.tool,
                "rule": d.rule,
                "raw_comment": d.raw_comment,
            }
        )
        findings.append(
            {
                "kind": "SUPPRESSION_ADDED",
                "severity": "adverse",
                "workflow": path,
                "job": None,
                "line": d.line,
                "tool": d.tool,
                "rule": d.rule,
                "raw_comment": d.raw_comment,
                "detail": f"Added {d.tool} suppression '{d.rule}' on line {d.line}.",
            }
        )

    seen_before: Counter[tuple[str, str]] = Counter()
    for d in before_dirs:
        key = (d.tool, d.rule)
        seen_before[key] += 1
        if seen_before[key] <= after_counts[key]:
            continue
        transitions.append(
            {
                "kind": "removed",
                "workflow": path,
                "line": d.line,
                "tool": d.tool,
                "rule": d.rule,
                "raw_comment": d.raw_comment,
            }
        )
        findings.append(
            {
                "kind": "SUPPRESSION_REMOVED",
                "severity": "info",
                "workflow": path,
                "job": None,
                "line": d.line,
                "tool": d.tool,
                "rule": d.rule,
                "raw_comment": d.raw_comment,
                "detail": f"Removed {d.tool} suppression '{d.rule}' from line {d.line}.",
            }
        )
    return transitions, findings


def _unquote_scalar(raw: str, line_no: int, _flow_depth: int = 0) -> Any:
    """Parse a YAML subset scalar value with fail-closed checks."""
    text = raw.strip()
    if text == "":
        return None
    if _ANCHOR_RE.match(text):
        raise WorkflowParseError(
            line_no,
            "YAML_ANCHOR_UNSUPPORTED",
            f"Unsupported YAML anchor in scalar: {text}",
        )
    if _ALIAS_RE.match(text):
        raise WorkflowParseError(
            line_no,
            "YAML_ALIAS_UNSUPPORTED",
            f"Unsupported YAML alias in scalar: {text}",
        )
    if _TAG_RE.match(text):
        raise WorkflowParseError(
            line_no,
            "YAML_TAG_UNSUPPORTED",
            f"Unsupported YAML tag in scalar: {text}",
        )
    if text[0] in ("|", ">") and not _BLOCK_HEADER_RE.match(text):
        raise WorkflowParseError(
            line_no,
            "INVALID_BLOCK_HEADER",
            f"Unsupported or invalid YAML block scalar header: {text}",
        )
    if text[0] == "'":
        if len(text) < 2 or not text.endswith("'"):
            raise WorkflowParseError(
                line_no,
                "MALFORMED_QUOTE",
                f"Unterminated single-quoted scalar: {text}",
            )
        decoded_sq = _parse_single_quoted_literal(text)
        if decoded_sq is None:
            raise WorkflowParseError(
                line_no,
                "MALFORMED_QUOTE",
                f"Invalid single-quoted scalar (unescaped quote or trailing content): {text}",
            )
        return decoded_sq
    if text[0] == '"':
        if len(text) < 2 or not text.endswith('"'):
            raise WorkflowParseError(
                line_no,
                "MALFORMED_QUOTE",
                f"Unterminated double-quoted scalar: {text}",
            )
        try:
            decoded = json.loads(text)
        except json.JSONDecodeError as exc:
            raise WorkflowParseError(
                line_no,
                "MALFORMED_QUOTE",
                f"Invalid double-quoted scalar: {exc}",
            ) from exc
        return decoded
    if _EMPTY_FLOW_MAP_RE.match(text):
        return {}
    if text.startswith("{"):
        return _parse_flow_mapping(text, line_no, _flow_depth=_flow_depth)
    if text.startswith("["):
        return _parse_flow_sequence(text, line_no, _flow_depth=_flow_depth)
    low = text.lower()
    if low == "true":
        return True
    if low == "false":
        return False
    if low in ("null", "~"):
        return None
    if re.fullmatch(r"-?[0-9]+", text):
        return int(text)
    return text


def _find_matching_flow_close(
    text: str,
    line_no: int,
    open_ch: str,
    close_ch: str,
    err_code: str,
) -> int:
    stack: list[str] = []
    in_single = False
    in_double = False
    idx = 0
    length = len(text)
    while idx < length:
        ch = text[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and text[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            prev = text[idx - 1] if idx > 0 else " "
            can_open_quote = idx == 0 or prev.isspace() or prev in "[:,{"
            if ch == "'" and can_open_quote:
                in_single = True
            elif ch == '"' and can_open_quote:
                in_double = True
            elif ch in "{[":
                stack.append(ch)
            elif ch in "}]":
                expected = "{" if ch == "}" else "["
                if not stack or stack[-1] != expected:
                    raise WorkflowParseError(
                        line_no,
                        err_code,
                        f"Mismatched '{ch}' in flow collection: {text}",
                    )
                stack.pop()
                if not stack:
                    if ch != close_ch:
                        raise WorkflowParseError(
                            line_no,
                            err_code,
                            f"Expected closing '{close_ch}' for '{open_ch}': {text}",
                        )
                    return idx
        idx += 1
    if in_single or in_double:
        raise WorkflowParseError(
            line_no,
            "MALFORMED_QUOTE",
            f"Unterminated quote inside flow collection: {text}",
        )
    raise WorkflowParseError(
        line_no,
        err_code,
        f"Unterminated flow collection: {text}",
    )


def _split_flow_items(
    inner: str,
    line_no: int,
    err_code: str,
    full_text: str,
) -> list[str]:
    if not inner:
        return []
    items: list[str] = []
    buf: list[str] = []
    in_single = False
    in_double = False
    stack: list[str] = []
    idx = 0
    length = len(inner)
    while idx < length:
        ch = inner[idx]
        if in_single:
            buf.append(ch)
            if ch == "'":
                if idx + 1 < length and inner[idx + 1] == "'":
                    buf.append("'")
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            buf.append(ch)
            if ch == "\\" and idx + 1 < length:
                buf.append(inner[idx + 1])
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            prev = inner[idx - 1] if idx > 0 else " "
            can_open_quote = idx == 0 or prev.isspace() or prev in "[:,{"
            if ch == "'" and can_open_quote:
                in_single = True
                buf.append(ch)
            elif ch == '"' and can_open_quote:
                in_double = True
                buf.append(ch)
            elif ch in "{[":
                stack.append(ch)
                buf.append(ch)
            elif ch in "}]":
                expected = "{" if ch == "}" else "["
                if not stack or stack[-1] != expected:
                    raise WorkflowParseError(
                        line_no,
                        err_code,
                        f"Unmatched '{ch}' in flow collection: {full_text}",
                    )
                stack.pop()
                buf.append(ch)
            elif ch == "," and not stack:
                part = "".join(buf).strip()
                if part == "":
                    raise WorkflowParseError(
                        line_no,
                        err_code,
                        f"Empty item in flow collection: {full_text}",
                    )
                items.append(part)
                buf = []
                idx += 1
                continue
            else:
                buf.append(ch)
        idx += 1
    if in_single or in_double or stack:
        raise WorkflowParseError(
            line_no,
            err_code,
            f"Unbalanced flow collection: {full_text}",
        )
    tail = "".join(buf).strip()
    if tail != "":
        items.append(tail)
    return items


def _split_flow_mapping_entry(entry: str, line_no: int, full_text: str) -> tuple[str, str]:
    in_single = False
    in_double = False
    stack: list[str] = []
    leading_quote_closed_at = -1
    started_with_quote = entry.startswith(("'", '"'))
    saw_quote_end = False
    idx = 0
    length = len(entry)
    while idx < length:
        ch = entry[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and entry[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
                if started_with_quote and not saw_quote_end:
                    leading_quote_closed_at = idx
                    saw_quote_end = True
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
                if started_with_quote and not saw_quote_end:
                    leading_quote_closed_at = idx
                    saw_quote_end = True
        else:
            prev = entry[idx - 1] if idx > 0 else " "
            can_open_quote = idx == 0 or prev.isspace() or prev in "[:,{"
            if ch == "'" and can_open_quote:
                in_single = True
            elif ch == '"' and can_open_quote:
                in_double = True
            elif ch in "{[":
                stack.append(ch)
            elif ch in "}]":
                expected = "{" if ch == "}" else "["
                if not stack or stack[-1] != expected:
                    raise WorkflowParseError(
                        line_no,
                        "MALFORMED_FLOW_MAPPING",
                        f"Unmatched '{ch}' in flow mapping entry: {full_text}",
                    )
                stack.pop()
            elif ch == ":" and not stack:
                after_quoted_key = (
                    leading_quote_closed_at >= 0
                    and entry[leading_quote_closed_at + 1 : idx].strip() == ""
                )
                if idx + 1 == length or entry[idx + 1].isspace() or after_quoted_key:
                    raw_key = entry[:idx].strip()
                    if not raw_key:
                        raise WorkflowParseError(
                            line_no,
                            "MALFORMED_FLOW_MAPPING",
                            f"Empty key in flow mapping entry: {full_text}",
                        )
                    return (raw_key, entry[idx + 1 :].strip())
        idx += 1
    raise WorkflowParseError(
        line_no,
        "MALFORMED_FLOW_MAPPING",
        f"Expected 'key: value' in flow mapping entry: {entry}",
    )


def _parse_flow_mapping(text: str, line_no: int, _flow_depth: int = 0) -> dict[str, Any]:
    if _flow_depth > _MAX_FLOW_DEPTH:
        raise WorkflowParseError(
            line_no,
            "FLOW_DEPTH_EXCEEDED",
            f"Flow collection nesting depth exceeds {_MAX_FLOW_DEPTH}.",
        )
    close_idx = _find_matching_flow_close(text, line_no, "{", "}", "MALFORMED_FLOW_MAPPING")
    if close_idx != len(text) - 1:
        raise WorkflowParseError(
            line_no,
            "MALFORMED_FLOW_MAPPING",
            f"Unexpected trailing content after flow mapping: {text}",
        )
    inner = text[1:-1].strip()
    if not inner:
        return {}
    raw_items = _split_flow_items(inner, line_no, "MALFORMED_FLOW_MAPPING", text)
    mapping: dict[str, Any] = {}
    for raw_entry in raw_items:
        raw_key, raw_val = _split_flow_mapping_entry(raw_entry, line_no, text)
        if _ANCHOR_RE.match(raw_key) or _ALIAS_RE.match(raw_key):
            raise WorkflowParseError(
                line_no,
                "YAML_ANCHOR_OR_ALIAS_UNSUPPORTED",
                f"Unsupported anchor/alias key in flow mapping: {raw_key}",
            )
        key_val = _unquote_scalar(raw_key, line_no, _flow_depth=_flow_depth + 1)
        if isinstance(key_val, (dict, list)):
            raise WorkflowParseError(
                line_no,
                "MALFORMED_FLOW_MAPPING",
                f"Unsupported complex key in flow mapping: {raw_key}",
            )
        if key_val == "<<":
            raise WorkflowParseError(
                line_no,
                "YAML_MERGE_KEY_UNSUPPORTED",
                "Unsupported YAML merge key '<<'.",
            )
        key_str = str(key_val) if key_val is not None else "null"
        if raw_key == "on":
            key_str = "on"
        if key_str in mapping:
            raise WorkflowParseError(
                line_no,
                "DUPLICATE_KEY",
                f"Duplicate mapping key '{key_str}' in flow mapping.",
            )
        val = None if raw_val == "" else _unquote_scalar(raw_val, line_no, _flow_depth=_flow_depth + 1)
        mapping[key_str] = val
    return mapping


def _parse_flow_sequence(text: str, line_no: int, _flow_depth: int = 0) -> list[Any]:
    if _flow_depth > _MAX_FLOW_DEPTH:
        raise WorkflowParseError(
            line_no,
            "FLOW_DEPTH_EXCEEDED",
            f"Flow collection nesting depth exceeds {_MAX_FLOW_DEPTH}.",
        )
    close_idx = _find_matching_flow_close(text, line_no, "[", "]", "MALFORMED_FLOW_SEQUENCE")
    if close_idx != len(text) - 1:
        raise WorkflowParseError(
            line_no,
            "MALFORMED_FLOW_SEQUENCE",
            f"Unexpected trailing content after flow sequence: {text}",
        )
    inner = text[1:-1].strip()
    if not inner:
        return []
    raw_items = _split_flow_items(inner, line_no, "MALFORMED_FLOW_SEQUENCE", text)
    return [_unquote_scalar(part, line_no, _flow_depth=_flow_depth + 1) for part in raw_items]


def _split_mapping_entry(content: str, line_no: int) -> tuple[str, str] | None:
    """Split `key: value` respecting quotes and flow collections; return None if not a mapping entry."""
    in_single = False
    in_double = False
    flow_stack: list[str] = []
    idx = 0
    length = len(content)
    while idx < length:
        ch = content[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and content[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            prev = content[idx - 1] if idx > 0 else " "
            can_open_quote = idx == 0 or prev.isspace() or prev in "[:,{"
            if ch == "'" and can_open_quote:
                in_single = True
            elif ch == '"' and can_open_quote:
                in_double = True
            elif ch in "{[":
                flow_stack.append(ch)
            elif ch in "}]":
                expected = "{" if ch == "}" else "["
                if flow_stack and flow_stack[-1] == expected:
                    flow_stack.pop()
            elif (
                ch == ":"
                and not flow_stack
                and (idx + 1 == length or content[idx + 1].isspace())
            ):
                raw_key = content[:idx].strip()
                if not raw_key:
                    raise WorkflowParseError(
                        line_no,
                        "MALFORMED_MAPPING",
                        f"Empty mapping key: {content}",
                    )
                if _ANCHOR_RE.match(raw_key) or _ALIAS_RE.match(raw_key):
                    raise WorkflowParseError(
                        line_no,
                        "YAML_ANCHOR_OR_ALIAS_UNSUPPORTED",
                        f"Unsupported anchor/alias key: {raw_key}",
                    )
                key_val = _unquote_scalar(raw_key, line_no)
                if key_val == "<<":
                    raise WorkflowParseError(
                        line_no,
                        "YAML_MERGE_KEY_UNSUPPORTED",
                        "Unsupported YAML merge key '<<'.",
                    )
                key_str = str(key_val) if key_val is not None else "null"
                if raw_key == "on":
                    key_str = "on"
                return (key_str, content[idx + 1:].strip())
        idx += 1
    return None


@dataclass(frozen=True)
class _Line:
    number: int
    indent: int
    content: str
    in_block_scalar: bool = False


def _scan_flow_delimiters(
    text: str,
    stack: list[str],
    line_no: int,
    *,
    joining: bool,
) -> tuple[bool, bool, bool]:
    """Update `stack` for unquoted `{`, `}`, `[`, `]` in `text`.

    Returns `(in_single, in_double, saw_flow_open)`.
    """
    in_single = False
    in_double = False
    saw_flow_open = joining or bool(stack)
    idx = 0
    length = len(text)
    while idx < length:
        ch = text[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and text[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            prev = text[idx - 1] if idx > 0 else " "
            can_open_quote = idx == 0 or prev.isspace() or prev in "[:,{"
            if ch == "'" and can_open_quote:
                in_single = True
            elif ch == '"' and can_open_quote:
                in_double = True
            elif ch in "{[":
                stack.append(ch)
                saw_flow_open = True
            elif ch in "}]":
                err_code = "MALFORMED_FLOW_MAPPING" if ch == "}" else "MALFORMED_FLOW_SEQUENCE"
                expected = "{" if ch == "}" else "["
                if not stack:
                    if saw_flow_open:
                        raise WorkflowParseError(
                            line_no,
                            err_code,
                            f"Unmatched '{ch}' in flow collection: {text}",
                        )
                elif stack[-1] != expected:
                    mismatch_code = (
                        "MALFORMED_FLOW_MAPPING"
                        if stack[-1] == "{"
                        else "MALFORMED_FLOW_SEQUENCE"
                    )
                    raise WorkflowParseError(
                        line_no,
                        mismatch_code,
                        f"Mismatched '{ch}' closing '{stack[-1]}': {text}",
                    )
                else:
                    stack.pop()
        idx += 1
    return (in_single, in_double, saw_flow_open)


def _join_multiline_flow_lines(lines: list[_Line]) -> list[_Line]:
    joined: list[_Line] = []
    idx = 0
    total = len(lines)
    while idx < total:
        line = lines[idx]
        if line.in_block_scalar:
            joined.append(line)
            idx += 1
            continue
        stack: list[str] = []
        in_single, in_double, _ = _scan_flow_delimiters(
            line.content, stack, line.number, joining=False
        )
        if not stack:
            joined.append(line)
            idx += 1
            continue
        if in_single or in_double:
            raise WorkflowParseError(
                line.number,
                "MALFORMED_QUOTE",
                f"Unterminated quote inside flow collection: {line.content}",
            )
        parts = [line.content]
        idx += 1
        while idx < total and stack:
            nxt = lines[idx]
            if nxt.in_block_scalar:
                err_code = (
                    "MALFORMED_FLOW_MAPPING"
                    if stack[0] == "{"
                    else "MALFORMED_FLOW_SEQUENCE"
                )
                raise WorkflowParseError(
                    line.number,
                    err_code,
                    "Unexpected block scalar inside unclosed flow collection.",
                )
            in_single, in_double, _ = _scan_flow_delimiters(
                nxt.content, stack, nxt.number, joining=True
            )
            if in_single or in_double:
                raise WorkflowParseError(
                    nxt.number,
                    "MALFORMED_QUOTE",
                    f"Unterminated quote inside flow collection: {nxt.content}",
                )
            parts.append(nxt.content)
            idx += 1
        if stack:
            err_code = (
                "MALFORMED_FLOW_MAPPING"
                if stack[0] == "{"
                else "MALFORMED_FLOW_SEQUENCE"
            )
            raise WorkflowParseError(
                line.number,
                err_code,
                f"Unterminated multi-line flow collection: {line.content}",
            )
        joined.append(_Line(line.number, line.indent, " ".join(parts)))
    return joined


def _preprocess_lines(text: str) -> list[_Line]:
    if text.startswith("\ufeff"):
        text = text[1:]
    raw_lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    result: list[_Line] = []
    doc_started = False
    doc_ended = False
    block_parent_indent: int | None = None
    block_content_indent: int | None = None

    for line_no, raw in enumerate(raw_lines, start=1):
        # If currently consuming a literal/folded block scalar, skip YAML checks
        # for lines indented strictly deeper than the parent key.
        if block_parent_indent is not None:
            if raw.strip() == "":
                result.append(_Line(line_no, block_parent_indent + 1, "", in_block_scalar=True))
                continue
            lead_ws = raw[: len(raw) - len(raw.lstrip(" \t"))]
            # Expand tabs conservatively when comparing block scalar depth only
            # to decide whether the block ended; content itself is opaque.
            raw_indent = len(lead_ws.replace("\t", "    "))
            if block_content_indent is not None:
                if raw_indent >= block_content_indent:
                    result.append(
                        _Line(
                            line_no,
                            block_content_indent,
                            raw[block_content_indent:] if len(raw) >= block_content_indent else "",
                            in_block_scalar=True,
                        )
                    )
                    continue
                block_parent_indent = None
                block_content_indent = None
            elif raw_indent > block_parent_indent:
                block_content_indent = raw_indent
                result.append(
                    _Line(line_no, block_content_indent, raw[len(lead_ws):], in_block_scalar=True)
                )
                continue
            else:
                block_parent_indent = None
                block_content_indent = None

        stripped_full = raw.strip()
        if stripped_full == "" or stripped_full.startswith("#"):
            continue
        lead_len = len(raw) - len(raw.lstrip(" \t"))
        lead = raw[:lead_len]
        if "\t" in lead:
            raise WorkflowParseError(
                line_no,
                "TAB_INDENTATION_UNSUPPORTED",
                "Tab characters in YAML indentation are unsupported.",
            )
        indent = lead_len
        if indent == 0 and (
            stripped_full == "---"
            or stripped_full.startswith("--- ")
            or stripped_full.startswith("---\t")
        ):
            if doc_started:
                raise WorkflowParseError(
                    line_no,
                    "MULTI_DOCUMENT_UNSUPPORTED",
                    "Multiple YAML documents in one workflow file are unsupported.",
                )
            doc_started = True
            rest = stripped_full[3:].strip()
            if rest and not rest.startswith("#"):
                raise WorkflowParseError(
                    line_no,
                    "MALFORMED_DOC_MARKER",
                    f"Unsupported inline content after '---': {stripped_full}",
                )
            continue
        if indent == 0 and (stripped_full == "..." or stripped_full.startswith("... ")):
            doc_ended = True
            continue
        if doc_ended:
            raise WorkflowParseError(
                line_no,
                "MULTI_DOCUMENT_UNSUPPORTED",
                "Content after YAML document end marker '...' is unsupported.",
            )
        doc_started = True
        cleaned = _strip_inline_comment(raw[indent:])
        if cleaned == "":
            continue
        if "\t" in cleaned:
            # Check if tab is strictly outside quotes (e.g. `key:\tvalue`).
            if _has_unquoted_tab(cleaned):
                raise WorkflowParseError(
                    line_no,
                    "TAB_SEPARATOR_UNSUPPORTED",
                    "Unquoted tab separator in YAML line is unsupported.",
                )
        result.append(_Line(line_no, indent, cleaned))
        # Detect block scalar header at end of mapping entry or sequence item.
        header_info = _block_scalar_header_info(cleaned, indent)
        if header_info is not None:
            parent_indent, header = header_info
            match = _BLOCK_HEADER_RE.match(header)
            block_parent_indent = parent_indent
            block_content_indent = None
            if match is not None:
                digits = "".join(ch for ch in match.group(2) if ch.isdigit())
                if digits:
                    explicit = int(digits)
                    if explicit > 0:
                        block_content_indent = parent_indent + explicit

    return _join_multiline_flow_lines(result)


def _has_unquoted_tab(content: str) -> bool:
    in_single = False
    in_double = False
    idx = 0
    while idx < len(content):
        ch = content[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < len(content) and content[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < len(content):
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
            elif ch == '"':
                in_double = True
            elif ch == "\t":
                return True
        idx += 1
    return False


def _split_mapping_entry_safe(content: str) -> tuple[str, str] | None:
    try:
        return _split_mapping_entry(content, 0)
    except WorkflowParseError:
        return None


def _parse_block_scalar(lines: list[_Line], start_idx: int, parent_indent: int) -> tuple[str, int]:
    """Consume lines belonging to a block scalar (opaque text)."""
    chunks: list[str] = []
    idx = start_idx
    while idx < len(lines) and lines[idx].indent > parent_indent:
        chunks.append(lines[idx].content)
        idx += 1
    return ("\n".join(chunks).strip(), idx)


def _parse_node(lines: list[_Line], idx: int, min_indent: int) -> tuple[Any, int]:
    if idx >= len(lines):
        return (None, idx)
    line = lines[idx]
    if line.indent < min_indent:
        return (None, idx)
    if line.content == "-" or line.content.startswith("- "):
        return _parse_sequence(lines, idx, line.indent)
    entry = _split_mapping_entry(line.content, line.number)
    if entry is not None:
        return _parse_mapping(lines, idx, line.indent)
    # Single standalone scalar value (e.g. `on:` -> not mapping, just value).
    val = _unquote_scalar(line.content, line.number)
    return (val, idx + 1)


def _parse_mapping(lines: list[_Line], start_idx: int, base_indent: int) -> tuple[dict[str, Any], int]:
    mapping: dict[str, Any] = {}
    idx = start_idx
    while idx < len(lines):
        line = lines[idx]
        if line.indent < base_indent:
            break
        if line.indent > base_indent:
            raise WorkflowParseError(
                line.number,
                "INVALID_INDENTATION",
                f"Unexpected deeper indentation at line {line.number}: {line.content}",
            )
        if line.content == "-" or line.content.startswith("- "):
            raise WorkflowParseError(
                line.number,
                "UNEXPECTED_SEQUENCE",
                f"Unexpected sequence item inside mapping: {line.content}",
            )
        entry = _split_mapping_entry(line.content, line.number)
        if entry is None:
            raise WorkflowParseError(
                line.number,
                "MALFORMED_MAPPING",
                f"Expected 'key: value' mapping entry: {line.content}",
            )
        key, rest = entry
        if key in mapping:
            raise WorkflowParseError(
                line.number,
                "DUPLICATE_KEY",
                f"Duplicate mapping key '{key}'.",
            )
        idx += 1
        if rest == "":
            if idx < len(lines) and (
                lines[idx].indent > base_indent
                or (
                    lines[idx].indent == base_indent
                    and (lines[idx].content == "-" or lines[idx].content.startswith("- "))
                )
            ):
                child_min = lines[idx].indent
                value, idx = _parse_node(lines, idx, child_min)
            else:
                value = None
        elif _BLOCK_HEADER_RE.match(rest):
            value, idx = _parse_block_scalar(lines, idx, base_indent)
        else:
            value = _unquote_scalar(rest, line.number)
        mapping[key] = value
    return (mapping, idx)


def _parse_sequence(
    lines: list[_Line],
    start_idx: int,
    base_indent: int,
    _depth: int = 0,
) -> tuple[list[Any], int]:
    if _depth > _MAX_FLOW_DEPTH:
        line_no = lines[start_idx].number if start_idx < len(lines) else 0
        raise WorkflowParseError(
            line_no,
            "FLOW_DEPTH_EXCEEDED",
            f"Block sequence nesting depth exceeds {_MAX_FLOW_DEPTH}.",
        )
    items: list[Any] = []
    idx = start_idx
    while idx < len(lines):
        line = lines[idx]
        if line.indent < base_indent:
            break
        if line.indent > base_indent:
            raise WorkflowParseError(
                line.number,
                "INVALID_INDENTATION",
                f"Unexpected deeper indentation inside sequence: {line.content}",
            )
        if not (line.content == "-" or line.content.startswith("- ")):
            break
        rest = "" if line.content == "-" else line.content[2:].lstrip()
        item_col = base_indent + (len(line.content) - len(rest))
        idx += 1
        if rest == "":
            if idx < len(lines) and lines[idx].indent > base_indent:
                value, idx = _parse_node(lines, idx, lines[idx].indent)
            else:
                value = None
            items.append(value)
            continue
        if rest == "-" or rest.startswith("- "):
            nested_lines = [_Line(line.number, item_col, rest)] + lines[idx:]
            value, consumed = _parse_sequence(
                nested_lines, 0, item_col, _depth=_depth + 1
            )
            idx += consumed - 1
            items.append(value)
            continue
        if _BLOCK_HEADER_RE.match(rest):
            value, idx = _parse_block_scalar(lines, idx, base_indent)
            items.append(value)
            continue
        entry = _split_mapping_entry(rest, line.number)
        if entry is not None:
            key, val_rest = entry
            item_map: dict[str, Any] = {}
            if val_rest == "":
                if idx < len(lines) and (
                    lines[idx].indent > item_col
                    or (
                        lines[idx].indent == item_col
                        and (lines[idx].content == "-" or lines[idx].content.startswith("- "))
                    )
                ):
                    child_val, idx = _parse_node(lines, idx, lines[idx].indent)
                else:
                    child_val = None
            elif _BLOCK_HEADER_RE.match(val_rest):
                child_val, idx = _parse_block_scalar(lines, idx, item_col)
            else:
                child_val = _unquote_scalar(val_rest, line.number)
            item_map[key] = child_val
            # Continue parsing sibling keys aligned with `item_col`.
            while idx < len(lines) and lines[idx].indent == item_col:
                sib = lines[idx]
                if sib.content == "-" or sib.content.startswith("- "):
                    break
                sib_entry = _split_mapping_entry(sib.content, sib.number)
                if sib_entry is None:
                    raise WorkflowParseError(
                        sib.number,
                        "MALFORMED_MAPPING",
                        f"Expected 'key: value' inside sequence mapping: {sib.content}",
                    )
                s_key, s_rest = sib_entry
                if s_key in item_map:
                    raise WorkflowParseError(
                        sib.number,
                        "DUPLICATE_KEY",
                        f"Duplicate mapping key '{s_key}' inside sequence item.",
                    )
                idx += 1
                if s_rest == "":
                    if idx < len(lines) and (
                        lines[idx].indent > item_col
                        or (
                            lines[idx].indent == item_col
                            and (lines[idx].content == "-" or lines[idx].content.startswith("- "))
                        )
                    ):
                        s_val, idx = _parse_node(lines, idx, lines[idx].indent)
                    else:
                        s_val = None
                elif _BLOCK_HEADER_RE.match(s_rest):
                    s_val, idx = _parse_block_scalar(lines, idx, item_col)
                else:
                    s_val = _unquote_scalar(s_rest, sib.number)
                item_map[s_key] = s_val
            if idx < len(lines) and lines[idx].indent > item_col:
                raise WorkflowParseError(
                    lines[idx].number,
                    "INVALID_INDENTATION",
                    f"Unexpected indentation after sequence item: {lines[idx].content}",
                )
            items.append(item_map)
        else:
            value = _unquote_scalar(rest, line.number)
            items.append(value)
    return (items, idx)


def _parse_yaml_subset(text: str) -> dict[str, Any]:
    lines = _preprocess_lines(text)
    if not lines:
        return {}
    if lines[0].indent != 0:
        raise WorkflowParseError(
            lines[0].number,
            "INVALID_INDENTATION",
            "Top-level YAML workflow document must start at column 0.",
        )
    doc, idx = _parse_mapping(lines, 0, 0)
    if idx < len(lines):
        raise WorkflowParseError(
            lines[idx].number,
            "TRAILING_CONTENT",
            f"Unexpected trailing YAML content: {lines[idx].content}",
        )
    return doc


def _parse_permissions(raw: Any, location: str) -> PermissionSpec:
    if isinstance(raw, str):
        low = raw.strip().lower()
        if low == "read-all":
            return PermissionSpec(
                kind=KIND_EXPLICIT_MAP,
                shorthand="read-all",
                default_level=PERM_READ,
                scopes=(),
            )
        if low == "write-all":
            return PermissionSpec(
                kind=KIND_EXPLICIT_MAP,
                shorthand="write-all",
                default_level=PERM_WRITE,
                scopes=(),
            )
        raise WorkflowParseError(
            0,
            "INVALID_PERMISSIONS_VALUE",
            f"Unsupported permissions string '{raw}' at {location}.",
        )
    if isinstance(raw, dict):
        if not raw:
            return PermissionSpec(
                kind=KIND_EXPLICIT_MAP,
                shorthand="empty",
                default_level=PERM_NONE,
                scopes=(),
            )
        parsed_scopes: list[tuple[str, int]] = []
        for scope_name, scope_val in raw.items():
            if not isinstance(scope_val, str):
                raise WorkflowParseError(
                    0,
                    "INVALID_PERMISSION_SCOPE_LEVEL",
                    f"Non-string level for scope '{scope_name}' at {location}: {scope_val!r}",
                )
            level = PERM_LEVEL_BY_NAME.get(scope_val.strip().lower())
            if level is None:
                raise WorkflowParseError(
                    0,
                    "INVALID_PERMISSION_SCOPE_LEVEL",
                    f"Unknown level '{scope_val}' for scope '{scope_name}' at {location}.",
                )
            parsed_scopes.append((str(scope_name).strip(), level))
        return PermissionSpec(
            kind=KIND_EXPLICIT_MAP,
            shorthand=None,
            default_level=PERM_NONE,
            scopes=tuple(sorted(parsed_scopes)),
        )
    raise WorkflowParseError(
        0,
        "INVALID_PERMISSIONS_VALUE",
        f"Unsupported permissions value at {location}: {raw!r}",
    )


def _extract_triggers(raw_on: Any) -> tuple[str, ...]:
    if raw_on is None:
        return ()
    if isinstance(raw_on, str):
        name = raw_on.strip().lower()
        if not name:
            raise WorkflowParseError(
                0,
                "INVALID_ON_TRIGGER",
                "Empty string in 'on:' trigger.",
            )
        return (name,)
    if isinstance(raw_on, list):
        names: list[str] = []
        for item in raw_on:
            if not isinstance(item, str) or not item.strip():
                raise WorkflowParseError(
                    0,
                    "INVALID_ON_TRIGGER",
                    f"Non-string or empty item in 'on:' trigger list: {item!r}",
                )
            names.append(item.strip().lower())
        return tuple(sorted(set(names)))
    if isinstance(raw_on, dict):
        return tuple(sorted(str(k).strip().lower() for k in raw_on.keys()))
    raise WorkflowParseError(
        0,
        "INVALID_ON_TRIGGER",
        f"Unsupported 'on:' trigger structure: {raw_on!r}",
    )


def _parse_workflow(path: str, content: str) -> WorkflowInfo:
    doc = _parse_yaml_subset(content)
    wf_perms = (
        _parse_permissions(doc["permissions"], f"{path}:permissions")
        if "permissions" in doc
        else IMPLICIT_PERMISSIONS
    )
    triggers = _extract_triggers(doc.get("on")) if "on" in doc else ()
    raw_jobs = doc.get("jobs")
    jobs: dict[str, JobInfo] = {}
    if raw_jobs is not None:
        if not isinstance(raw_jobs, dict):
            raise WorkflowParseError(
                0,
                "INVALID_JOBS_BLOCK",
                f"Expected mapping for 'jobs:' in {path}.",
            )
        for job_id, raw_job in raw_jobs.items():
            if not isinstance(raw_job, dict):
                raise WorkflowParseError(
                    0,
                    "INVALID_JOB_BLOCK",
                    f"Expected mapping for job '{job_id}' in {path}.",
                )
            job_perms = (
                _parse_permissions(
                    raw_job["permissions"],
                    f"{path}:jobs.{job_id}.permissions",
                )
                if "permissions" in raw_job
                else None
            )
            job_uses: str | None = None
            if "uses" in raw_job:
                raw_job_uses = raw_job["uses"]
                if not isinstance(raw_job_uses, str) or not raw_job_uses.strip():
                    raise WorkflowParseError(
                        0,
                        "INVALID_USES_VALUE",
                        f"Expected non-empty string for 'uses:' in {path}:jobs.{job_id}: {raw_job_uses!r}",
                    )
                job_uses = raw_job_uses.strip()
            steps: list[StepInfo] = []
            raw_steps = raw_job.get("steps")
            if raw_steps is not None:
                if not isinstance(raw_steps, list):
                    raise WorkflowParseError(
                        0,
                        "INVALID_STEPS_BLOCK",
                        f"Expected sequence for 'steps:' in {path}:jobs.{job_id}.",
                    )
                for raw_step in raw_steps:
                    if not isinstance(raw_step, dict):
                        raise WorkflowParseError(
                            0,
                            "INVALID_STEP_BLOCK",
                            f"Expected mapping for step in {path}:jobs.{job_id}.",
                        )
                    s_id = raw_step.get("id")
                    s_name = raw_step.get("name")
                    step_uses: str | None = None
                    if "uses" in raw_step:
                        s_uses = raw_step["uses"]
                        if not isinstance(s_uses, str) or not s_uses.strip():
                            raise WorkflowParseError(
                                0,
                                "INVALID_USES_VALUE",
                                f"Expected non-empty string for step 'uses:' in {path}:jobs.{job_id}: {s_uses!r}",
                            )
                        step_uses = s_uses.strip()
                    if "if" in raw_step:
                        _check_expr_depth(raw_step.get("if"), f"{path}:jobs.{job_id}.step.if")
                    if "continue-on-error" in raw_step:
                        _check_expr_depth(
                            raw_step.get("continue-on-error"),
                            f"{path}:jobs.{job_id}.step.continue-on-error",
                        )
                    steps.append(
                        StepInfo(
                            step_id=str(s_id) if isinstance(s_id, str) else None,
                            name=str(s_name) if isinstance(s_name, str) else None,
                            uses=step_uses,
                            if_expr=raw_step.get("if"),
                            continue_on_error=raw_step.get("continue-on-error"),
                            has_if="if" in raw_step,
                            has_continue_on_error="continue-on-error" in raw_step,
                        )
                    )
            if "if" in raw_job:
                _check_expr_depth(raw_job.get("if"), f"{path}:jobs.{job_id}.if")
            if "continue-on-error" in raw_job:
                _check_expr_depth(
                    raw_job.get("continue-on-error"),
                    f"{path}:jobs.{job_id}.continue-on-error",
                )
            jobs[str(job_id)] = JobInfo(
                job_id=str(job_id),
                permissions=job_perms,
                uses=job_uses,
                if_expr=raw_job.get("if"),
                continue_on_error=raw_job.get("continue-on-error"),
                has_if="if" in raw_job,
                has_continue_on_error="continue-on-error" in raw_job,
                steps=tuple(steps),
            )
    return WorkflowInfo(
        path=path,
        permissions=wf_perms,
        triggers=triggers,
        jobs=jobs,
    )


def _compare_permissions(
    before: PermissionSpec,
    after: PermissionSpec,
) -> dict[str, Any] | None:
    if before.canonical() == after.canonical():
        return None

    expanded_scopes: list[dict[str, str]] = []
    narrowed_scopes: list[dict[str, str]] = []
    retained_write_scopes = after.write_scopes()

    if before.kind == KIND_IMPLICIT_DEFAULT and after.kind == KIND_EXPLICIT_MAP:
        if after.default_level == PERM_WRITE:
            return {
                "transition": "PERMISSION_EXPANDED",
                "reason": "implicit_default_to_write_all",
                "expanded_scopes": [{"scope": "*", "before": "IMPLICIT_DEFAULT", "after": "write"}],
                "narrowed_scopes": [],
                "retained_write_scopes": retained_write_scopes,
            }
        return {
            "transition": "HARDENING_NARROWED",
            "reason": "implicit_default_to_explicit_map",
            "expanded_scopes": [],
            "narrowed_scopes": [],
            "retained_write_scopes": retained_write_scopes,
        }

    if before.kind == KIND_EXPLICIT_MAP and after.kind == KIND_IMPLICIT_DEFAULT:
        return {
            "transition": "PERMISSION_EXPANDED",
            "reason": "explicit_map_to_implicit_default",
            "expanded_scopes": [{"scope": "*", "before": "EXPLICIT_MAP", "after": "IMPLICIT_DEFAULT"}],
            "narrowed_scopes": [],
            "retained_write_scopes": [],
        }

    # Both EXPLICIT_MAP
    b_def = before.default_level if before.default_level is not None else PERM_NONE
    a_def = after.default_level if after.default_level is not None else PERM_NONE
    if a_def > b_def:
        expanded_scopes.append(
            {
                "scope": "* (default)",
                "before": PERM_NAME_BY_LEVEL[b_def],
                "after": PERM_NAME_BY_LEVEL[a_def],
            }
        )
    elif a_def < b_def:
        narrowed_scopes.append(
            {
                "scope": "* (default)",
                "before": PERM_NAME_BY_LEVEL[b_def],
                "after": PERM_NAME_BY_LEVEL[a_def],
            }
        )

    all_scopes = sorted(set(before.scope_map()) | set(after.scope_map()))
    for scope in all_scopes:
        b_lvl = before.scope_map().get(scope, b_def)
        a_lvl = after.scope_map().get(scope, a_def)
        if a_lvl > b_lvl:
            expanded_scopes.append(
                {
                    "scope": scope,
                    "before": PERM_NAME_BY_LEVEL[b_lvl],
                    "after": PERM_NAME_BY_LEVEL[a_lvl],
                }
            )
        elif a_lvl < b_lvl:
            narrowed_scopes.append(
                {
                    "scope": scope,
                    "before": PERM_NAME_BY_LEVEL[b_lvl],
                    "after": PERM_NAME_BY_LEVEL[a_lvl],
                }
            )

    if expanded_scopes:
        reason = "read_all_to_write_all" if (
            before.shorthand == "read-all" and after.shorthand == "write-all"
        ) else "explicit_scope_expanded"
        return {
            "transition": "PERMISSION_EXPANDED",
            "reason": reason,
            "expanded_scopes": expanded_scopes,
            "narrowed_scopes": narrowed_scopes,
            "retained_write_scopes": retained_write_scopes,
        }
    return {
        "transition": "HARDENING_NARROWED",
        "reason": "explicit_scope_narrowed",
        "expanded_scopes": [],
        "narrowed_scopes": narrowed_scopes,
        "retained_write_scopes": retained_write_scopes,
    }


def _classify_unpinned_uses(uses: str) -> str | None:
    """Return unpinned reason if `uses` is not local `./` or 40-hex SHA pinned."""
    ref = uses.strip()
    if not ref:
        return None
    if ref.startswith("./"):
        return None
    if ref.startswith("docker://"):
        if _DOCKER_DIGEST_RE.search(ref):
            return None
        return "docker_image_unpinned"
    if "@" not in ref:
        return "missing_ref_pin"
    _, pin = ref.rsplit("@", 1)
    if _SHA40_RE.match(pin):
        return None
    return "non_sha40_ref"


def _parse_single_quoted_literal(text: str) -> str | None:
    if len(text) < 2 or not (text.startswith("'") and text.endswith("'")):
        return None
    inner = text[1:-1]
    idx = 0
    out: list[str] = []
    while idx < len(inner):
        ch = inner[idx]
        if ch == "'":
            if idx + 1 < len(inner) and inner[idx + 1] == "'":
                out.append("'")
                idx += 2
                continue
            return None
        out.append(ch)
        idx += 1
    return "".join(out)


def _strip_outer_parens(expr: str) -> str:
    text = expr.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        in_single = False
        in_double = False
        wraps_all = True
        idx = 0
        length = len(text)
        while idx < length:
            ch = text[idx]
            if in_single:
                if ch == "'":
                    if idx + 1 < length and text[idx + 1] == "'":
                        idx += 2
                        continue
                    in_single = False
            elif in_double:
                if ch == "\\" and idx + 1 < length:
                    idx += 2
                    continue
                if ch == '"':
                    in_double = False
            else:
                if ch == "'":
                    in_single = True
                elif ch == '"':
                    in_double = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and idx < length - 1:
                        wraps_all = False
                        break
            idx += 1
        if not wraps_all or depth != 0 or in_single or in_double:
            break
        text = text[1:-1].strip()
    return text


def _split_top_level_op(expr: str, op: str) -> list[str]:
    parts: list[str] = []
    start = 0
    depth = 0
    in_single = False
    in_double = False
    idx = 0
    length = len(expr)
    op_len = len(op)
    while idx < length:
        ch = expr[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and expr[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
            elif ch == '"':
                in_double = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    return [expr]
            elif depth == 0 and expr[idx : idx + op_len] == op:
                parts.append(expr[start:idx].strip())
                idx += op_len
                start = idx
                continue
        idx += 1
    if in_single or in_double or depth != 0:
        return [expr]
    parts.append(expr[start:].strip())
    return parts


def _check_expr_depth(val: Any, location: str) -> None:
    """Fail closed when `if:` or `continue-on-error:` exceeds `_MAX_EXPR_DEPTH`."""
    if not isinstance(val, str):
        return
    token = val.strip()
    expr_match = _EXPRESSION_RE.match(token)
    expr = expr_match.group(1).strip() if expr_match else token
    paren_depth = 0
    max_paren = 0
    bang_run = 0
    max_bang = 0
    in_single = False
    in_double = False
    idx = 0
    length = len(expr)
    while idx < length:
        ch = expr[idx]
        if in_single:
            if ch == "'":
                if idx + 1 < length and expr[idx + 1] == "'":
                    idx += 2
                    continue
                in_single = False
        elif in_double:
            if ch == "\\" and idx + 1 < length:
                idx += 2
                continue
            if ch == '"':
                in_double = False
        else:
            if ch == "'":
                in_single = True
                bang_run = 0
            elif ch == '"':
                in_double = True
                bang_run = 0
            elif ch == "!":
                bang_run += 1
                if bang_run > max_bang:
                    max_bang = bang_run
            elif ch == "(":
                paren_depth += 1
                if paren_depth > max_paren:
                    max_paren = paren_depth
                bang_run = 0
            elif ch == ")":
                paren_depth -= 1
                bang_run = 0
            elif not ch.isspace():
                bang_run = 0
        idx += 1
    if max_paren > _MAX_EXPR_DEPTH or max_bang > _MAX_EXPR_DEPTH:
        raise WorkflowParseError(
            0,
            "EXPRESSION_DEPTH_EXCEEDED",
            f"Expression nesting/negation depth exceeds {_MAX_EXPR_DEPTH} at {location}.",
        )
    _check_expr_combined_depth(expr, location, 0)


def _check_expr_combined_depth(expr: str, location: str, _depth: int) -> None:
    """Enforce `_MAX_EXPR_DEPTH` across combined `!`, parens, `&&`, and `||` without short-circuiting."""
    if _depth > _MAX_EXPR_DEPTH:
        raise WorkflowParseError(
            0,
            "EXPRESSION_DEPTH_EXCEEDED",
            f"Combined expression depth exceeds {_MAX_EXPR_DEPTH} at {location}.",
        )
    text = _strip_outer_parens(expr)
    if not text:
        return
    or_parts = _split_top_level_op(text, "||")
    if len(or_parts) > 1:
        for part in or_parts:
            _check_expr_combined_depth(part, location, _depth + 1)
        return
    and_parts = _split_top_level_op(text, "&&")
    if len(and_parts) > 1:
        for part in and_parts:
            _check_expr_combined_depth(part, location, _depth + 1)
        return
    if text.startswith("!"):
        _check_expr_combined_depth(text[1:], location, _depth + 1)


def _is_const_truthy_expr(expr: str, _depth: int = 0) -> bool:
    if _depth > _MAX_EXPR_DEPTH:
        raise WorkflowParseError(
            0,
            "EXPRESSION_DEPTH_EXCEEDED",
            f"Expression evaluation depth exceeds {_MAX_EXPR_DEPTH}.",
        )
    text = _strip_outer_parens(expr)
    if not text:
        return False
    or_parts = _split_top_level_op(text, "||")
    if len(or_parts) > 1:
        return any(_is_const_truthy_expr(p, _depth + 1) for p in or_parts)
    and_parts = _split_top_level_op(text, "&&")
    if len(and_parts) > 1:
        return all(_is_const_truthy_expr(p, _depth + 1) for p in and_parts)
    if text.startswith("!"):
        return _is_const_falsy_expr(text[1:], _depth + 1)
    low = text.lower()
    if low == "true" or low == "always()":
        return True
    if low in _FALSY_IF_TOKENS:
        return False
    if re.fullmatch(r"-?[0-9]+", text):
        return int(text) != 0
    sq = _parse_single_quoted_literal(text)
    if sq is not None:
        return len(sq) > 0
    if text.startswith('"') and text.endswith('"'):
        try:
            decoded = json.loads(text)
        except json.JSONDecodeError:
            return False
        if isinstance(decoded, str):
            return len(decoded) > 0
    return False


def _is_const_falsy_expr(expr: str, _depth: int = 0) -> bool:
    if _depth > _MAX_EXPR_DEPTH:
        raise WorkflowParseError(
            0,
            "EXPRESSION_DEPTH_EXCEEDED",
            f"Expression evaluation depth exceeds {_MAX_EXPR_DEPTH}.",
        )
    text = _strip_outer_parens(expr)
    if text == "":
        return True
    or_parts = _split_top_level_op(text, "||")
    if len(or_parts) > 1:
        return all(_is_const_falsy_expr(p, _depth + 1) for p in or_parts)
    and_parts = _split_top_level_op(text, "&&")
    if len(and_parts) > 1:
        return any(_is_const_falsy_expr(p, _depth + 1) for p in and_parts)
    if text.startswith("!"):
        return _is_const_truthy_expr(text[1:], _depth + 1)
    low = text.lower()
    if low in _FALSY_IF_TOKENS:
        return True
    if low == "true" or low == "always()":
        return False
    if re.fullmatch(r"-?[0-9]+", text):
        return int(text) == 0
    sq = _parse_single_quoted_literal(text)
    if sq is not None:
        return len(sq) == 0
    if text.startswith('"') and text.endswith('"'):
        try:
            decoded = json.loads(text)
        except json.JSONDecodeError:
            return False
        if isinstance(decoded, str):
            return len(decoded) == 0
    return False


def _canonical_coe_expr(val: Any) -> str:
    if isinstance(val, str):
        token = val.strip()
        expr_match = _EXPRESSION_RE.match(token)
        if expr_match:
            return f"expr:{expr_match.group(1).strip()}"
        return f"raw:{token}"
    try:
        return "val:" + json.dumps(val, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    except (TypeError, ValueError):
        return f"repr:{val!r}"


def _classify_continue_on_error(present: bool, val: Any) -> int:
    if not present:
        return _COE_DISABLED
    if val is True:
        return _COE_UNCONDITIONAL
    if val is False or val is None:
        return _COE_DISABLED
    if isinstance(val, int) and not isinstance(val, bool):
        return _COE_UNCONDITIONAL if val != 0 else _COE_DISABLED
    if isinstance(val, str):
        token = val.strip()
        expr_match = _EXPRESSION_RE.match(token)
        inner = expr_match.group(1).strip() if expr_match else token
        if _is_const_falsy_expr(inner):
            return _COE_DISABLED
        if _is_const_truthy_expr(inner):
            return _COE_UNCONDITIONAL
        return _COE_UNKNOWN
    return _COE_UNKNOWN


def _coe_change_kind(
    before_level: int,
    before_val: Any,
    after_level: int,
    after_val: Any,
) -> str | None:
    """Return 'enabled' or 'changed_unknown' if the continue-on-error transition needs review."""
    if before_level == _COE_DISABLED and after_level in (
        _COE_CONDITIONAL,
        _COE_UNKNOWN,
        _COE_UNCONDITIONAL,
    ):
        return "enabled"
    if before_level in (_COE_CONDITIONAL, _COE_UNKNOWN) and after_level == _COE_UNCONDITIONAL:
        return "enabled"
    if before_level == _COE_UNKNOWN and after_level == _COE_UNKNOWN:
        if _canonical_coe_expr(before_val) != _canonical_coe_expr(after_val):
            return "changed_unknown"
    return None


def _coe_transition_detail(
    scope_label: str,
    before_level: int,
    after_level: int,
    after_val: Any,
    before_val: Any = None,
) -> str:
    if before_level == _COE_UNKNOWN and after_level == _COE_UNKNOWN:
        return (
            f"{scope_label} changed continue-on-error between statically "
            f"incomparable/unknown expressions ({before_val!r} -> {after_val!r}); "
            "review required."
        )
    if after_level in (_COE_CONDITIONAL, _COE_UNKNOWN):
        return (
            f"{scope_label} set conditional continue-on-error: {after_val!r} "
            "(static truthiness unknown)."
        )
    if before_level in (_COE_CONDITIONAL, _COE_UNKNOWN) and after_level == _COE_UNCONDITIONAL:
        return (
            f"{scope_label} upgraded continue-on-error from conditional to "
            f"unconditional true ({after_val!r})."
        )
    return f"{scope_label} enabled continue-on-error: true."


def _is_falsy_if(present: bool, val: Any) -> bool:
    if not present:
        return False
    if val is False or val is None:
        return True
    if isinstance(val, int) and not isinstance(val, bool):
        return val == 0
    if isinstance(val, str):
        token = val.strip()
        expr_match = _EXPRESSION_RE.match(token)
        if expr_match:
            return _is_const_falsy_expr(expr_match.group(1).strip())
        return _is_const_falsy_expr(token)
    return False


def _collect_workflow_uses(wf: WorkflowInfo) -> list[tuple[str, str, str | None, str]]:
    """Return list of `(scope_type, job_id, step_name, uses)`."""
    out: list[tuple[str, str, str | None, str]] = []
    for job_id, job in sorted(wf.jobs.items()):
        if job.uses:
            out.append(("job", job_id, None, job.uses))
        for step in job.steps:
            if step.uses:
                out.append(("step", job_id, step.name or step.step_id, step.uses))
    return out


def _check_step_gate_weakening(
    path: str,
    job_id: str,
    before_steps: tuple[StepInfo, ...],
    after_steps: tuple[StepInfo, ...],
) -> list[dict[str, Any]]:
    events: list[dict[str, Any]] = []

    def _unique_key_map(steps: tuple[StepInfo, ...], attr: str) -> dict[str, int]:
        counts = Counter(
            getattr(s, attr) for s in steps if getattr(s, attr) is not None
        )
        return {
            getattr(s, attr): idx
            for idx, s in enumerate(steps)
            if getattr(s, attr) is not None and counts[getattr(s, attr)] == 1
        }

    matched_b: set[int] = set()
    matched_a: set[int] = set()

    for attr in ("step_id", "name"):
        b_map = _unique_key_map(before_steps, attr)
        a_map = _unique_key_map(after_steps, attr)
        for key in sorted(set(b_map) & set(a_map)):
            bi = b_map[key]
            ai = a_map[key]
            if bi in matched_b or ai in matched_a:
                continue
            matched_b.add(bi)
            matched_a.add(ai)
            bs = before_steps[bi]
            as_ = after_steps[ai]
            label = as_.name or as_.step_id or f"step[{ai}]"
            b_coe_lvl = _classify_continue_on_error(bs.has_continue_on_error, bs.continue_on_error)
            a_coe_lvl = _classify_continue_on_error(as_.has_continue_on_error, as_.continue_on_error)
            coe_change = _coe_change_kind(
                b_coe_lvl, bs.continue_on_error, a_coe_lvl, as_.continue_on_error
            )
            if coe_change is not None:
                ev_kind = (
                    "step_continue_on_error_changed_unknown"
                    if coe_change == "changed_unknown"
                    else "step_continue_on_error_enabled"
                )
                events.append(
                    {
                        "workflow": path,
                        "job": job_id,
                        "step_name": label,
                        "kind": ev_kind,
                        "before": bs.continue_on_error,
                        "after": as_.continue_on_error,
                        "before_level": b_coe_lvl,
                        "after_level": a_coe_lvl,
                    }
                )
            if (
                not _is_falsy_if(bs.has_if, bs.if_expr)
                and _is_falsy_if(as_.has_if, as_.if_expr)
            ):
                events.append(
                    {
                        "workflow": path,
                        "job": job_id,
                        "step_name": label,
                        "kind": "step_if_disabled",
                        "before": bs.if_expr,
                        "after": as_.if_expr,
                    }
                )

    unmatched_b = [s for i, s in enumerate(before_steps) if i not in matched_b]
    unmatched_a = [s for i, s in enumerate(after_steps) if i not in matched_a]

    b_levels = [_classify_continue_on_error(s.has_continue_on_error, s.continue_on_error) for s in unmatched_b]
    b_uncond = sum(1 for lvl in b_levels if lvl == _COE_UNCONDITIONAL)
    b_unknown_counts: Counter[str] = Counter()
    b_unknown_samples: dict[str, Any] = {}
    for s, lvl in zip(unmatched_b, b_levels):
        if lvl in (_COE_CONDITIONAL, _COE_UNKNOWN):
            canon = _canonical_coe_expr(s.continue_on_error)
            b_unknown_counts[canon] += 1
            b_unknown_samples.setdefault(canon, s.continue_on_error)

    a_uncond_steps: list[StepInfo] = []
    a_unknown_rem: list[StepInfo] = []
    for s in unmatched_a:
        lvl = _classify_continue_on_error(s.has_continue_on_error, s.continue_on_error)
        if lvl == _COE_UNCONDITIONAL:
            a_uncond_steps.append(s)
        elif lvl in (_COE_CONDITIONAL, _COE_UNKNOWN):
            canon = _canonical_coe_expr(s.continue_on_error)
            if b_unknown_counts[canon] > 0:
                b_unknown_counts[canon] -= 1
            else:
                a_unknown_rem.append(s)

    b_unknown_rem_total = sum(b_unknown_counts.values())
    b_uncond_surplus = max(0, b_uncond - len(a_uncond_steps))
    b_active = b_uncond + b_unknown_rem_total
    a_active = len(a_uncond_steps) + len(a_unknown_rem)

    uncond_excess = max(0, len(a_uncond_steps) - b_uncond)
    total_excess = max(0, a_active - b_active)

    if uncond_excess:
        for s in a_uncond_steps[b_uncond : b_uncond + uncond_excess]:
            before_lvl = _COE_UNKNOWN if total_excess < uncond_excess else _COE_DISABLED
            events.append(
                {
                    "workflow": path,
                    "job": job_id,
                    "step_name": s.name or s.step_id,
                    "kind": "step_continue_on_error_enabled",
                    "before": None,
                    "after": s.continue_on_error,
                    "before_level": before_lvl,
                    "after_level": _COE_UNCONDITIONAL,
                }
            )

    # Surplus unconditional true steps from before can absorb new unknown steps without weakening.
    absorbable_unknown = max(0, len(a_unknown_rem) - b_uncond_surplus)
    if absorbable_unknown:
        rem_b_samples: list[Any] = []
        for canon, cnt in sorted(b_unknown_counts.items()):
            for _ in range(cnt):
                rem_b_samples.append(b_unknown_samples[canon])
        for idx, s in enumerate(a_unknown_rem[-absorbable_unknown:]):
            if idx < len(rem_b_samples):
                events.append(
                    {
                        "workflow": path,
                        "job": job_id,
                        "step_name": s.name or s.step_id,
                        "kind": "step_continue_on_error_changed_unknown",
                        "before": rem_b_samples[idx],
                        "after": s.continue_on_error,
                        "before_level": _COE_UNKNOWN,
                        "after_level": _COE_UNKNOWN,
                    }
                )
            else:
                events.append(
                    {
                        "workflow": path,
                        "job": job_id,
                        "step_name": s.name or s.step_id,
                        "kind": "step_continue_on_error_enabled",
                        "before": None,
                        "after": s.continue_on_error,
                        "before_level": _COE_DISABLED,
                        "after_level": _COE_UNKNOWN,
                    }
                )

    b_falsy = sum(1 for s in unmatched_b if _is_falsy_if(s.has_if, s.if_expr))
    a_falsy_steps = [s for s in unmatched_a if _is_falsy_if(s.has_if, s.if_expr)]
    if len(a_falsy_steps) > b_falsy:
        for s in a_falsy_steps[b_falsy:]:
            events.append(
                {
                    "workflow": path,
                    "job": job_id,
                    "step_name": s.name or s.step_id,
                    "kind": "step_if_disabled",
                    "before": None,
                    "after": s.if_expr,
                }
            )
    return events


def _normalize_local_workflow_ref(uses: str | None) -> str | None:
    """Normalize a local reusable workflow `uses:` ref to `.github/workflows/...`.

    Returns `None` for external actions, refs carrying `@...`, docker refs,
    non-workflow local paths (e.g. `./.github/actions/...`), or traversal paths.
    """
    if not uses:
        return None
    ref = uses.strip()
    if not ref or "@" in ref or ref.startswith("docker://"):
        return None
    if ref.startswith("./"):
        candidate = ref[2:]
    elif ref.startswith(".github/workflows/"):
        candidate = ref
    else:
        return None
    norm = posixpath.normpath(candidate)
    if not norm.startswith(".github/workflows/"):
        return None
    if not _is_workflow_filename(norm):
        return None
    return norm


def compare_workflow_trees(
    before_files: dict[str, str],
    after_files: dict[str, str],
    *,
    mode: str = "in_memory",
    source_meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Compare full before/after GitHub Actions workflow trees."""
    before_paths = set(before_files)
    after_paths = set(after_files)
    all_paths = sorted(before_paths | after_paths)

    workflows_added = sorted(after_paths - before_paths)
    workflows_deleted = sorted(before_paths - after_paths)
    common_paths = before_paths & after_paths
    workflows_modified = sorted(
        path for path in common_paths if before_files[path] != after_files[path]
    )
    workflows_unchanged = sorted(
        path for path in common_paths if before_files[path] == after_files[path]
    )
    unchanged_set = set(workflows_unchanged)

    parse_limitations: list[dict[str, Any]] = []
    unchanged_parse_limitations: list[dict[str, Any]] = []
    unchanged_errors: dict[str, WorkflowParseError] = {}
    parsed_before: dict[str, WorkflowInfo] = {}
    parsed_after: dict[str, WorkflowInfo] = {}

    for path in workflows_deleted:
        try:
            parsed_before[path] = _parse_workflow(path, before_files[path])
        except WorkflowParseError as exc:
            parse_limitations.append(
                {
                    "side": "before",
                    "workflow": path,
                    "line": exc.line,
                    "code": exc.code,
                    "detail": exc.detail,
                }
            )

    for path in workflows_added:
        try:
            parsed_after[path] = _parse_workflow(path, after_files[path])
        except WorkflowParseError as exc:
            parse_limitations.append(
                {
                    "side": "after",
                    "workflow": path,
                    "line": exc.line,
                    "code": exc.code,
                    "detail": exc.detail,
                }
            )

    for path in workflows_modified:
        try:
            parsed_before[path] = _parse_workflow(path, before_files[path])
        except WorkflowParseError as exc:
            parse_limitations.append(
                {
                    "side": "before",
                    "workflow": path,
                    "line": exc.line,
                    "code": exc.code,
                    "detail": exc.detail,
                }
            )
        try:
            parsed_after[path] = _parse_workflow(path, after_files[path])
        except WorkflowParseError as exc:
            parse_limitations.append(
                {
                    "side": "after",
                    "workflow": path,
                    "line": exc.line,
                    "code": exc.code,
                    "detail": exc.detail,
                }
            )

    for path in workflows_unchanged:
        try:
            wf = _parse_workflow(path, after_files[path])
        except WorkflowParseError as exc:
            unchanged_errors[path] = exc
        else:
            parsed_before[path] = wf
            parsed_after[path] = wf

    # Promote any unchanged local reusable workflow transitively referenced via
    # `uses:` by a touched workflow into strict fail-closed parse checking.
    queue: list[WorkflowInfo] = []
    for path in workflows_deleted:
        wf_b = parsed_before.get(path)
        if wf_b is not None:
            queue.append(wf_b)
    for path in workflows_added:
        wf_a = parsed_after.get(path)
        if wf_a is not None:
            queue.append(wf_a)
    for path in workflows_modified:
        wf_b = parsed_before.get(path)
        if wf_b is not None:
            queue.append(wf_b)
        wf_a = parsed_after.get(path)
        if wf_a is not None:
            queue.append(wf_a)

    promoted_unchanged: set[str] = set()
    visited_unchanged: set[str] = set()
    while queue:
        wf = queue.pop()
        for _, _, _, uses in _collect_workflow_uses(wf):
            ref_path = _normalize_local_workflow_ref(uses)
            if ref_path is None or ref_path not in unchanged_set or ref_path in visited_unchanged:
                continue
            visited_unchanged.add(ref_path)
            promoted_unchanged.add(ref_path)
            ref_wf = parsed_after.get(ref_path)
            if ref_wf is not None:
                queue.append(ref_wf)

    for path in sorted(unchanged_errors):
        exc = unchanged_errors[path]
        entry = {
            "side": "unchanged",
            "workflow": path,
            "line": exc.line,
            "code": exc.code,
            "detail": exc.detail,
        }
        if path in promoted_unchanged:
            parse_limitations.append(entry)
        else:
            unchanged_parse_limitations.append(entry)

    permission_transitions: list[dict[str, Any]] = []
    job_transitions: list[dict[str, Any]] = []
    trigger_transitions: list[dict[str, Any]] = []
    new_unpinned_actions: list[dict[str, Any]] = []
    gate_weakening_events: list[dict[str, Any]] = []
    suppression_transitions: list[dict[str, Any]] = []
    findings: list[dict[str, Any]] = []

    for lim in parse_limitations:
        findings.append(
            {
                "kind": "PARSE_LIMITATION",
                "severity": "limitation",
                "workflow": lim["workflow"],
                "job": None,
                "side": lim["side"],
                "line": lim["line"],
                "code": lim["code"],
                "detail": lim["detail"],
            }
        )

    for path in workflows_deleted:
        wf_b = parsed_before.get(path)
        job_names = sorted(wf_b.jobs) if wf_b is not None else []
        findings.append(
            {
                "kind": "WORKFLOW_DELETED",
                "severity": "adverse",
                "workflow": path,
                "job": None,
                "deleted_jobs": job_names,
                "detail": f"Workflow '{path}' was deleted.",
            }
        )
        sup_trans, sup_findings = _diff_suppression_directives(
            path,
            _extract_suppression_directives(before_files[path]),
            (),
        )
        suppression_transitions.extend(sup_trans)
        findings.extend(sup_findings)

    for path in workflows_added:
        wf_a = parsed_after.get(path)
        job_names = sorted(wf_a.jobs) if wf_a is not None else []
        findings.append(
            {
                "kind": "WORKFLOW_ADDED",
                "severity": "info",
                "workflow": path,
                "job": None,
                "added_jobs": job_names,
                "permissions": wf_a.permissions.to_dict() if wf_a is not None else None,
                "triggers": list(wf_a.triggers) if wf_a is not None else [],
                "detail": f"Workflow '{path}' was added.",
            }
        )
        sup_trans, sup_findings = _diff_suppression_directives(
            path,
            (),
            _extract_suppression_directives(after_files[path]),
        )
        suppression_transitions.extend(sup_trans)
        findings.extend(sup_findings)
        if wf_a is None:
            continue
        wf_write_scopes = wf_a.permissions.write_scopes()
        if wf_a.permissions.default_level == PERM_WRITE:
            findings.append(
                {
                    "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                    "severity": "adverse",
                    "workflow": path,
                    "job": None,
                    "reason": "write_all_permissions",
                    "detail": f"Added workflow '{path}' sets permissions: write-all.",
                }
            )
        elif wf_write_scopes:
            findings.append(
                {
                    "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                    "severity": "adverse",
                    "workflow": path,
                    "job": None,
                    "reason": "explicit_write_permissions",
                    "write_scopes": wf_write_scopes,
                    "detail": (
                        f"Added workflow '{path}' grants explicit write permissions: "
                        f"{', '.join(wf_write_scopes)}."
                    ),
                }
            )
        if "pull_request_target" in wf_a.triggers and wf_a.permissions.kind == KIND_IMPLICIT_DEFAULT:
            findings.append(
                {
                    "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                    "severity": "adverse",
                    "workflow": path,
                    "job": None,
                    "reason": "pull_request_target_with_implicit_default",
                    "detail": (
                        f"Added workflow '{path}' uses pull_request_target with "
                        "IMPLICIT_DEFAULT permissions."
                    ),
                }
            )
        if "workflow_run" in wf_a.triggers and wf_a.permissions.kind == KIND_IMPLICIT_DEFAULT:
            findings.append(
                {
                    "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                    "severity": "adverse",
                    "workflow": path,
                    "job": None,
                    "reason": "workflow_run_with_implicit_default",
                    "detail": (
                        f"Added workflow '{path}' uses workflow_run with "
                        "IMPLICIT_DEFAULT permissions."
                    ),
                }
            )
        for job_id, job_a in sorted(wf_a.jobs.items()):
            eff_a = job_a.permissions if job_a.permissions is not None else wf_a.permissions
            if eff_a.default_level == PERM_WRITE and wf_a.permissions.default_level != PERM_WRITE:
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "reason": "write_all_permissions",
                        "detail": f"Added job '{job_id}' in '{path}' sets permissions: write-all.",
                    }
                )
            elif (
                job_a.permissions is not None
                and wf_a.permissions.default_level != PERM_WRITE
            ):
                new_job_writes = [
                    scope for scope in eff_a.write_scopes() if scope not in wf_write_scopes
                ]
                if new_job_writes:
                    findings.append(
                        {
                            "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                            "severity": "adverse",
                            "workflow": path,
                            "job": job_id,
                            "reason": "explicit_write_permissions",
                            "write_scopes": new_job_writes,
                            "detail": (
                                f"Added job '{job_id}' in '{path}' grants explicit write "
                                f"permissions: {', '.join(new_job_writes)}."
                            ),
                        }
                    )
        for scope_type, job_id, step_name, uses in _collect_workflow_uses(wf_a):
            reason = _classify_unpinned_uses(uses)
            if reason is not None:
                ev = {
                    "workflow": path,
                    "scope_type": scope_type,
                    "job": job_id,
                    "step_name": step_name,
                    "uses": uses,
                    "reason": reason,
                }
                new_unpinned_actions.append(ev)
                findings.append(
                    {
                        "kind": "NEW_UNPINNED_ACTION",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "step_name": step_name,
                        "uses": uses,
                        "reason": reason,
                        "detail": f"New unpinned action '{uses}' ({reason}).",
                    }
                )

    for path in workflows_modified:
        sup_trans, sup_findings = _diff_suppression_directives(
            path,
            _extract_suppression_directives(before_files[path]),
            _extract_suppression_directives(after_files[path]),
        )
        suppression_transitions.extend(sup_trans)
        findings.extend(sup_findings)
        wf_b = parsed_before.get(path)
        wf_a = parsed_after.get(path)
        if wf_b is None or wf_a is None:
            continue

        # 1. Trigger diff
        added_triggers = sorted(set(wf_a.triggers) - set(wf_b.triggers))
        removed_triggers = sorted(set(wf_b.triggers) - set(wf_a.triggers))
        if added_triggers or removed_triggers:
            trigger_transitions.append(
                {
                    "workflow": path,
                    "added_triggers": added_triggers,
                    "removed_triggers": removed_triggers,
                }
            )
        if "pull_request_target" in added_triggers:
            findings.append(
                {
                    "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                    "severity": "adverse",
                    "workflow": path,
                    "job": None,
                    "reason": "pull_request_target_added",
                    "detail": f"Workflow '{path}' added pull_request_target trigger.",
                }
            )
        if "workflow_run" in added_triggers:
            if wf_a.permissions.kind == KIND_IMPLICIT_DEFAULT:
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": None,
                        "reason": "workflow_run_added_with_implicit_default",
                        "detail": (
                            f"Workflow '{path}' added workflow_run trigger with "
                            "IMPLICIT_DEFAULT permissions."
                        ),
                    }
                )
            else:
                eff_writes: set[str] = set(wf_a.permissions.write_scopes())
                for j_a in wf_a.jobs.values():
                    eff_p = j_a.permissions if j_a.permissions is not None else wf_a.permissions
                    eff_writes.update(eff_p.write_scopes())
                if eff_writes:
                    sorted_writes = sorted(eff_writes)
                    findings.append(
                        {
                            "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                            "severity": "adverse",
                            "workflow": path,
                            "job": None,
                            "reason": "workflow_run_added_with_write_permissions",
                            "write_scopes": sorted_writes,
                            "detail": (
                                f"Workflow '{path}' added workflow_run trigger with write "
                                f"permissions: {', '.join(sorted_writes)}."
                            ),
                        }
                    )

        # 2. Workflow-level permissions transition
        wf_delta = _compare_permissions(wf_b.permissions, wf_a.permissions)
        if wf_delta is not None:
            rec = {
                "workflow": path,
                "scope_type": "workflow",
                "job": None,
                "before": wf_b.permissions.to_dict(),
                "after": wf_a.permissions.to_dict(),
                **wf_delta,
            }
            permission_transitions.append(rec)
            severity = "adverse" if wf_delta["transition"] == "PERMISSION_EXPANDED" else "info"
            findings.append(
                {
                    "kind": wf_delta["transition"],
                    "severity": severity,
                    "workflow": path,
                    "job": None,
                    "scope_type": "workflow",
                    "reason": wf_delta["reason"],
                    "expanded_scopes": wf_delta["expanded_scopes"],
                    "narrowed_scopes": wf_delta["narrowed_scopes"],
                    "retained_write_scopes": wf_delta["retained_write_scopes"],
                    "detail": (
                        f"Workflow permissions {wf_delta['transition']} ({wf_delta['reason']})."
                    ),
                }
            )

        # 3. Job inventory diff
        b_jobs = set(wf_b.jobs)
        a_jobs = set(wf_a.jobs)
        added_jobs = sorted(a_jobs - b_jobs)
        deleted_jobs = sorted(b_jobs - a_jobs)
        if added_jobs or deleted_jobs:
            job_transitions.append(
                {
                    "workflow": path,
                    "added_jobs": added_jobs,
                    "deleted_jobs": deleted_jobs,
                }
            )
        for job_id in deleted_jobs:
            findings.append(
                {
                    "kind": "JOB_DELETED",
                    "severity": "adverse",
                    "workflow": path,
                    "job": job_id,
                    "detail": f"Job '{job_id}' was deleted from '{path}'.",
                }
            )
        for job_id in added_jobs:
            job_a = wf_a.jobs[job_id]
            eff_a = job_a.permissions if job_a.permissions is not None else wf_a.permissions
            findings.append(
                {
                    "kind": "JOB_ADDED",
                    "severity": "info",
                    "workflow": path,
                    "job": job_id,
                    "permissions": eff_a.to_dict(),
                    "detail": f"Job '{job_id}' was added to '{path}'.",
                }
            )
            added_job_writes = eff_a.write_scopes()
            if eff_a.default_level == PERM_WRITE:
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "reason": "write_all_permissions",
                        "detail": f"Added job '{job_id}' in '{path}' has write-all permissions.",
                    }
                )
            elif added_job_writes:
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "reason": "explicit_write_permissions",
                        "write_scopes": added_job_writes,
                        "detail": (
                            f"Added job '{job_id}' in '{path}' grants explicit write "
                            f"permissions: {', '.join(added_job_writes)}."
                        ),
                    }
                )
            elif (
                "pull_request_target" in wf_a.triggers
                and eff_a.kind == KIND_IMPLICIT_DEFAULT
            ):
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "reason": "pull_request_target_with_implicit_default",
                        "detail": (
                            f"Added job '{job_id}' in '{path}' runs under "
                            "pull_request_target with IMPLICIT_DEFAULT permissions."
                        ),
                    }
                )
            elif (
                "workflow_run" in wf_a.triggers
                and eff_a.kind == KIND_IMPLICIT_DEFAULT
            ):
                findings.append(
                    {
                        "kind": "NEW_HIGH_PRIVILEGE_SURFACE",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "reason": "workflow_run_with_implicit_default",
                        "detail": (
                            f"Added job '{job_id}' in '{path}' runs under "
                            "workflow_run with IMPLICIT_DEFAULT permissions."
                        ),
                    }
                )

        # 4. Effective per-job permission & gate diff for existing jobs
        for job_id in sorted(b_jobs & a_jobs):
            job_b = wf_b.jobs[job_id]
            job_a = wf_a.jobs[job_id]
            if job_b.permissions is not None or job_a.permissions is not None:
                eff_b = job_b.permissions if job_b.permissions is not None else wf_b.permissions
                eff_a = job_a.permissions if job_a.permissions is not None else wf_a.permissions
                j_delta = _compare_permissions(eff_b, eff_a)
                if j_delta is not None:
                    rec = {
                        "workflow": path,
                        "scope_type": "job",
                        "job": job_id,
                        "before": eff_b.to_dict(),
                        "after": eff_a.to_dict(),
                        **j_delta,
                    }
                    permission_transitions.append(rec)
                    severity = (
                        "adverse" if j_delta["transition"] == "PERMISSION_EXPANDED" else "info"
                    )
                    findings.append(
                        {
                            "kind": j_delta["transition"],
                            "severity": severity,
                            "workflow": path,
                            "job": job_id,
                            "scope_type": "job",
                            "reason": j_delta["reason"],
                            "expanded_scopes": j_delta["expanded_scopes"],
                            "narrowed_scopes": j_delta["narrowed_scopes"],
                            "retained_write_scopes": j_delta["retained_write_scopes"],
                            "detail": (
                                f"Effective permissions for job '{job_id}' "
                                f"{j_delta['transition']} ({j_delta['reason']})."
                            ),
                        }
                    )
            b_job_coe = _classify_continue_on_error(job_b.has_continue_on_error, job_b.continue_on_error)
            a_job_coe = _classify_continue_on_error(job_a.has_continue_on_error, job_a.continue_on_error)
            job_coe_change = _coe_change_kind(
                b_job_coe, job_b.continue_on_error, a_job_coe, job_a.continue_on_error
            )
            if job_coe_change is not None:
                ev_kind = (
                    "job_continue_on_error_changed_unknown"
                    if job_coe_change == "changed_unknown"
                    else "job_continue_on_error_enabled"
                )
                ev = {
                    "workflow": path,
                    "job": job_id,
                    "step_name": None,
                    "kind": ev_kind,
                    "before": job_b.continue_on_error,
                    "after": job_a.continue_on_error,
                    "before_level": b_job_coe,
                    "after_level": a_job_coe,
                }
                gate_weakening_events.append(ev)
                findings.append(
                    {
                        "kind": "GATE_WEAKENED",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "step_name": None,
                        "reason": ev["kind"],
                        "detail": _coe_transition_detail(
                            f"Job '{job_id}'",
                            b_job_coe,
                            a_job_coe,
                            job_a.continue_on_error,
                            job_b.continue_on_error,
                        ),
                    }
                )
            if (
                not _is_falsy_if(job_b.has_if, job_b.if_expr)
                and _is_falsy_if(job_a.has_if, job_a.if_expr)
            ):
                ev = {
                    "workflow": path,
                    "job": job_id,
                    "step_name": None,
                    "kind": "job_if_disabled",
                    "before": job_b.if_expr,
                    "after": job_a.if_expr,
                }
                gate_weakening_events.append(ev)
                findings.append(
                    {
                        "kind": "GATE_WEAKENED",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "step_name": None,
                        "reason": ev["kind"],
                        "detail": f"Job '{job_id}' set falsy if condition: {job_a.if_expr!r}.",
                    }
                )
            for ev in _check_step_gate_weakening(path, job_id, job_b.steps, job_a.steps):
                gate_weakening_events.append(ev)
                if ev["kind"] in (
                    "step_continue_on_error_enabled",
                    "step_continue_on_error_changed_unknown",
                ):
                    step_detail = _coe_transition_detail(
                        f"Step '{ev['step_name']}' in job '{job_id}'",
                        ev.get("before_level", _COE_DISABLED),
                        ev.get("after_level", _COE_UNCONDITIONAL),
                        ev.get("after"),
                        ev.get("before"),
                    )
                else:
                    step_detail = f"Step '{ev['step_name']}' in job '{job_id}': {ev['kind']}."
                findings.append(
                    {
                        "kind": "GATE_WEAKENED",
                        "severity": "adverse",
                        "workflow": path,
                        "job": job_id,
                        "step_name": ev["step_name"],
                        "reason": ev["kind"],
                        "detail": step_detail,
                    }
                )

        # 5. Unpinned uses: diff (multiset excess ignores unchanged pre-existing uses:)
        before_unpinned = Counter(
            uses
            for _, _, _, uses in _collect_workflow_uses(wf_b)
            if _classify_unpinned_uses(uses) is not None
        )
        seen_after = Counter()
        for scope_type, job_id, step_name, uses in _collect_workflow_uses(wf_a):
            reason = _classify_unpinned_uses(uses)
            if reason is None:
                continue
            seen_after[uses] += 1
            if seen_after[uses] <= before_unpinned[uses]:
                continue
            ev = {
                "workflow": path,
                "scope_type": scope_type,
                "job": job_id,
                "step_name": step_name,
                "uses": uses,
                "reason": reason,
            }
            new_unpinned_actions.append(ev)
            findings.append(
                {
                    "kind": "NEW_UNPINNED_ACTION",
                    "severity": "adverse",
                    "workflow": path,
                    "job": job_id,
                    "step_name": step_name,
                    "uses": uses,
                    "reason": reason,
                    "detail": f"New unpinned action '{uses}' ({reason}).",
                }
            )

    adverse_count = sum(1 for f in findings if f["severity"] == "adverse")
    hardening_count = sum(1 for f in findings if f["kind"] == "HARDENING_NARROWED")
    limitation_count = len(parse_limitations)

    if limitation_count > 0:
        verdict = VERDICT_PARSE_INCOMPLETE
    elif adverse_count > 0:
        verdict = VERDICT_REVIEW_REQUIRED
    elif hardening_count > 0:
        verdict = VERDICT_HARDENING_ONLY
    else:
        verdict = VERDICT_CLEAN

    de30_omissions = list(STANDARD_DE30_OMISSIONS) + [
        {
            "code": f"PARSE_LIMITATION:{lim['code']}",
            "workflow": lim["workflow"],
            "side": lim["side"],
            "line": lim["line"],
            "detail": lim["detail"],
        }
        for lim in parse_limitations
    ]
    if unchanged_parse_limitations:
        de30_omissions.append(
            {
                "code": "UNCHANGED_PARSE_LIMITATIONS_EXCLUDED",
                "count": len(unchanged_parse_limitations),
                "workflows": sorted(
                    {lim["workflow"] for lim in unchanged_parse_limitations}
                ),
                "detail": (
                    f"{len(unchanged_parse_limitations)} unreferenced byte-identical "
                    "unchanged workflow file(s) had parse limitations recorded under "
                    "facts.unchanged_parse_limitations and excluded from blocking verdict (B-INPUT)."
                ),
            }
        )

    report: dict[str, Any] = {
        "schema": SCHEMA_VERSION,
        "mode": mode,
        "source": source_meta or {},
        "verdict": verdict,
        "exit_code": EXIT_CODES[verdict],
        "normative_notice": NORMATIVE_NOTICE,
        "summary": {
            "workflows_examined": len(all_paths),
            "adverse_findings": adverse_count,
            "hardening_transitions": hardening_count,
            "parse_limitations": limitation_count,
            "unchanged_parse_limitations": len(unchanged_parse_limitations),
        },
        "facts": {
            "workflows_before_count": len(before_paths),
            "workflows_after_count": len(after_paths),
            "workflows_added": workflows_added,
            "workflows_deleted": workflows_deleted,
            "workflows_modified": workflows_modified,
            "workflows_unchanged": workflows_unchanged,
            "permission_transitions": permission_transitions,
            "job_transitions": job_transitions,
            "trigger_transitions": trigger_transitions,
            "new_unpinned_actions": new_unpinned_actions,
            "gate_weakening_events": gate_weakening_events,
            "suppression_transitions": suppression_transitions,
            "parse_limitations": parse_limitations,
            "unchanged_parse_limitations": unchanged_parse_limitations,
        },
        "findings": findings,
        "de30_omissions": de30_omissions,
    }
    return report


def _is_workflow_filename(rel_path: str) -> bool:
    low = rel_path.lower()
    return any(low.endswith(ext) for ext in _WORKFLOW_EXTS)


def _load_git_workflow_tree(
    git_bin: str,
    repo_root: Path,
    rev: str,
) -> tuple[dict[str, str], list[dict[str, Any]]]:
    verify = subprocess.run(
        [git_bin, "-C", str(repo_root), "rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if verify.returncode != 0:
        raise ValueError(f"Unknown git revision: {rev}")
    ls_proc = subprocess.run(
        [git_bin, "-C", str(repo_root), "ls-tree", "-r", "--name-only", "-z", rev, "--", ".github/workflows"],
        capture_output=True,
        check=False,
    )
    if ls_proc.returncode != 0:
        stderr = ls_proc.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"git ls-tree failed for {rev}: {stderr}")
    raw_paths = [
        item.decode("utf-8", errors="strict")
        for item in ls_proc.stdout.split(b"\x00")
        if item
    ]
    files: dict[str, str] = {}
    decode_errors: list[dict[str, Any]] = []
    for rel_path in sorted(raw_paths):
        if not _is_workflow_filename(rel_path):
            continue
        show_proc = subprocess.run(
            [git_bin, "-C", str(repo_root), "show", f"{rev}:{rel_path}"],
            capture_output=True,
            check=False,
        )
        if show_proc.returncode != 0:
            stderr = show_proc.stderr.decode("utf-8", errors="replace").strip()
            decode_errors.append(
                {
                    "workflow": rel_path,
                    "line": 0,
                    "code": "GIT_SHOW_FAILED",
                    "detail": stderr or f"git show failed for {rev}:{rel_path}",
                }
            )
            continue
        try:
            files[rel_path] = show_proc.stdout.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            decode_errors.append(
                {
                    "workflow": rel_path,
                    "line": 0,
                    "code": "UTF8_DECODE_ERROR",
                    "detail": f"Workflow file is not valid UTF-8: {exc}",
                }
            )
    return (files, decode_errors)


def compare_git_range(
    rev_range: str,
    *,
    repo_root: str | Path = ".",
) -> dict[str, Any]:
    if "\x00" in rev_range or "..." in rev_range or rev_range.count("..") != 1:
        raise ValueError(f"Expected <base>..<head> revision range, got: {rev_range!r}")
    base_rev, head_rev = rev_range.split("..", 1)
    if not base_rev or not head_rev or base_rev.startswith("-") or head_rev.startswith("-"):
        raise ValueError(f"Invalid revision range endpoints: {rev_range!r}")
    git_bin = _resolve_git_binary()
    root_path = Path(repo_root).resolve()
    before_files, before_errs = _load_git_workflow_tree(git_bin, root_path, base_rev)
    after_files, after_errs = _load_git_workflow_tree(git_bin, root_path, head_rev)
    report = compare_workflow_trees(
        before_files,
        after_files,
        mode="git_range",
        source_meta={
            "range": rev_range,
            "base": base_rev,
            "head": head_rev,
        },
    )
    if before_errs or after_errs:
        _attach_io_limitations(report, before_errs, after_errs)
    return report


def _load_dir_workflow_tree(root: Path) -> tuple[dict[str, str], list[dict[str, Any]]]:
    if root.is_symlink():
        return (
            {},
            [
                {
                    "workflow": root.name,
                    "line": 0,
                    "code": "SYMLINK_UNSUPPORTED",
                    "detail": f"Workflow root directory is a symlink: {root.name}",
                }
            ],
        )
    if not root.is_dir():
        raise ValueError(f"Directory does not exist: {root}")
    gh_dir = root / ".github"
    if gh_dir.is_symlink():
        return (
            {},
            [
                {
                    "workflow": ".github",
                    "line": 0,
                    "code": "SYMLINK_UNSUPPORTED",
                    "detail": "'.github' directory is a symlink and is refused.",
                }
            ],
        )
    wf_dir = gh_dir / "workflows"
    if wf_dir.is_symlink():
        return (
            {},
            [
                {
                    "workflow": ".github/workflows",
                    "line": 0,
                    "code": "SYMLINK_UNSUPPORTED",
                    "detail": "'.github/workflows' directory is a symlink and is refused.",
                }
            ],
        )
    root_resolved = root.resolve()
    scan_dir = wf_dir if wf_dir.is_dir() else root
    scan_resolved = scan_dir.resolve()
    use_prefix = scan_dir == wf_dir
    files: dict[str, str] = {}
    errors: list[dict[str, Any]] = []
    try:
        scan_resolved.relative_to(root_resolved)
    except ValueError as exc:
        return (
            {},
            [
                {
                    "workflow": ".github/workflows" if use_prefix else root.name,
                    "line": 0,
                    "code": "PATH_ESCAPE",
                    "detail": f"Workflow scan directory escapes root directory: {exc}",
                }
            ],
        )

    def _on_walk_error(exc: OSError) -> None:
        raw_target = getattr(exc, "filename", None)
        if raw_target:
            try:
                rel_err = Path(raw_target).relative_to(scan_dir).as_posix()
                if rel_err == ".":
                    wf_key = ".github/workflows" if use_prefix else root.name
                else:
                    wf_key = f".github/workflows/{rel_err}" if use_prefix else rel_err
            except ValueError:
                wf_key = Path(raw_target).name
        else:
            wf_key = ".github/workflows" if use_prefix else root.name
        errors.append(
            {
                "workflow": wf_key,
                "line": 0,
                "code": "READ_ERROR",
                "detail": f"Cannot enumerate workflow directory '{wf_key}': {exc}",
            }
        )

    for dirpath, dirnames, filenames in os.walk(
        scan_dir, followlinks=False, onerror=_on_walk_error
    ):
        dp = Path(dirpath)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dpath = dp / dname
            rel_dir = dpath.relative_to(scan_dir).as_posix()
            key_dir = f".github/workflows/{rel_dir}" if use_prefix else rel_dir
            if dpath.is_symlink():
                errors.append(
                    {
                        "workflow": key_dir,
                        "line": 0,
                        "code": "SYMLINK_UNSUPPORTED",
                        "detail": f"Refusing symlinked directory inside workflow tree: {key_dir}",
                    }
                )
                continue
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            entry = dp / fname
            rel = entry.relative_to(scan_dir).as_posix()
            if not _is_workflow_filename(rel):
                continue
            key = f".github/workflows/{rel}" if use_prefix else rel
            if entry.is_symlink():
                errors.append(
                    {
                        "workflow": key,
                        "line": 0,
                        "code": "SYMLINK_UNSUPPORTED",
                        "detail": f"Refusing symlinked workflow file: {key}",
                    }
                )
                continue
            if not entry.is_file():
                continue
            try:
                resolved = entry.resolve()
                resolved.relative_to(scan_resolved)
                resolved.relative_to(root_resolved)
            except (OSError, ValueError) as exc:
                errors.append(
                    {
                        "workflow": key,
                        "line": 0,
                        "code": "PATH_ESCAPE",
                        "detail": f"Workflow path escapes root directory: {exc}",
                    }
                )
                continue
            try:
                files[key] = resolved.read_bytes().decode("utf-8", errors="strict")
            except (OSError, UnicodeDecodeError) as exc:
                errors.append(
                    {
                        "workflow": key,
                        "line": 0,
                        "code": "READ_ERROR",
                        "detail": str(exc),
                    }
                )
    return (files, errors)


def compare_workflow_dirs(
    before_dir: str | Path,
    after_dir: str | Path,
) -> dict[str, Any]:
    before_path = Path(before_dir)
    after_path = Path(after_dir)
    before_files, before_errs = _load_dir_workflow_tree(before_path)
    after_files, after_errs = _load_dir_workflow_tree(after_path)
    report = compare_workflow_trees(
        before_files,
        after_files,
        mode="dir_diff",
        source_meta={
            "before_dir": before_path.name,
            "after_dir": after_path.name,
        },
    )
    if before_errs or after_errs:
        _attach_io_limitations(report, before_errs, after_errs)
    return report


def _attach_io_limitations(
    report: dict[str, Any],
    before_errs: list[dict[str, Any]],
    after_errs: list[dict[str, Any]],
) -> None:
    for side, errs in (("before", before_errs), ("after", after_errs)):
        for err in errs:
            lim = {"side": side, **err}
            report["facts"]["parse_limitations"].append(lim)
            report["findings"].append(
                {
                    "kind": "PARSE_LIMITATION",
                    "severity": "limitation",
                    "workflow": err["workflow"],
                    "job": None,
                    "side": side,
                    "line": err["line"],
                    "code": err["code"],
                    "detail": err["detail"],
                }
            )
            report["de30_omissions"].append(
                {
                    "code": f"PARSE_LIMITATION:{err['code']}",
                    "workflow": err["workflow"],
                    "side": side,
                    "line": err["line"],
                    "detail": err["detail"],
                }
            )
    report["summary"]["parse_limitations"] = len(report["facts"]["parse_limitations"])
    report["verdict"] = VERDICT_PARSE_INCOMPLETE
    report["exit_code"] = EXIT_CODES[VERDICT_PARSE_INCOMPLETE]


def format_report_text(report: dict[str, Any]) -> str:
    summary = report["summary"]
    lines = [
        (
            f"[workflow-lattice] verdict={report['verdict']} "
            f"workflows={summary['workflows_examined']} "
            f"adverse={summary['adverse_findings']} "
            f"hardening={summary['hardening_transitions']} "
            f"limitations={summary['parse_limitations']}"
        )
    ]
    for finding in report["findings"]:
        job_part = f" job={finding['job']}" if finding.get("job") else ""
        retained = finding.get("retained_write_scopes") or []
        retained_part = f" retained_write={retained}" if retained else ""
        lines.append(
            f"  - [{finding['severity']}] {finding['kind']} "
            f"{finding['workflow']}{job_part}: {finding['detail']}{retained_part}"
        )
    lines.append(f"  ({report['normative_notice']})")
    return "\n".join(lines)


def _build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="workflow-lattice",
        description=(
            "Full-tree GitHub Actions permission-lattice & workflow-inventory diff "
            f"({SCHEMA_VERSION})."
        ),
        epilog=(
            "Exit codes: 0 = CLEAN/HARDENING_ONLY; 1 = REVIEW_REQUIRED; "
            "2 = PARSE_INCOMPLETE or input error."
        ),
    )
    parser.add_argument(
        "--range",
        dest="rev_range",
        default=None,
        help="Git revision range <base>..<head> (reads full workflow files via git ls-tree + git show).",
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="Repository root path for --range (default: .).",
    )
    parser.add_argument(
        "--before-dir",
        default=None,
        help="Before workflow directory tree (used with --after-dir).",
    )
    parser.add_argument(
        "--after-dir",
        default=None,
        help="After workflow directory tree (used with --before-dir).",
    )
    parser.add_argument("--json", action="store_true", dest="as_json")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_cli_parser()
    args = parser.parse_args(argv)
    try:
        has_range = args.rev_range is not None
        has_dirs = args.before_dir is not None or args.after_dir is not None
        if has_range and has_dirs:
            raise ValueError("Choose either --range or --before-dir/--after-dir, not both.")
        if has_range:
            report = compare_git_range(args.rev_range, repo_root=args.repo_root)
        elif args.before_dir is not None and args.after_dir is not None:
            report = compare_workflow_dirs(args.before_dir, args.after_dir)
        else:
            raise ValueError("Provide --range <base>..<head> or both --before-dir and --after-dir.")
    except (ValueError, OSError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2
    if args.as_json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(format_report_text(report))
    return int(report["exit_code"])


__all__ = [
    "EXIT_CODES",
    "IMPLICIT_PERMISSIONS",
    "KIND_EXPLICIT_MAP",
    "KIND_IMPLICIT_DEFAULT",
    "NORMATIVE_NOTICE",
    "PERM_LEVEL_BY_NAME",
    "PERM_NAME_BY_LEVEL",
    "PERM_NONE",
    "PERM_READ",
    "PERM_WRITE",
    "PermissionSpec",
    "SCHEMA_VERSION",
    "STANDARD_DE30_OMISSIONS",
    "VERDICT_CLEAN",
    "VERDICT_HARDENING_ONLY",
    "VERDICT_PARSE_INCOMPLETE",
    "VERDICT_REVIEW_REQUIRED",
    "WorkflowParseError",
    "compare_git_range",
    "compare_workflow_dirs",
    "compare_workflow_trees",
    "format_report_text",
    "main",
]


if __name__ == "__main__":
    raise SystemExit(main())
