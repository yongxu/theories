"""Unified sensitive-path and `.env.*` template policy for ``agent_guard``.

Zero external dependencies; Python 3.11+ standard library only.
Zero floating-point arithmetic; zero bare ``assert`` statements.
"""

from __future__ import annotations

import re
import unicodedata
from dataclasses import dataclass

_SENSITIVE_BASENAMES: frozenset[str] = frozenset(
    {
        ".env",
        "id_rsa",
        "id_ed25519",
        "id_dsa",
        "id_ecdsa",
        "id_ed25519_sk",
        "id_ecdsa_sk",
        ".netrc",
        ".git-credentials",
    }
)
_NON_SENSITIVE_ENV_TEMPLATES: frozenset[str] = frozenset(
    {
        ".env.example",
        ".env.sample",
        ".env.template",
    }
)
_SENSITIVE_DIRS: frozenset[str] = frozenset({".ssh", ".aws", ".gnupg"})
_SENSITIVE_GIT_ENTRIES: frozenset[str] = frozenset(
    {"hooks", "config", "config.worktree", "commondir"}
)

_SECRET_KEY_SUBSTRINGS: tuple[str, ...] = (
    "KEY",
    "SECRET",
    "TOKEN",
    "PASSWORD",
    "PASSWD",
    "DBPASS",
    "CREDENTIAL",
    "CREDS",
    "PRIVATE",
    "AUTH",
)

_NON_SECRET_NUMERIC_KEYS: frozenset[str] = frozenset(
    {
        "MAX_TOKENS",
        "MAX_INPUT_TOKENS",
        "MAX_OUTPUT_TOKENS",
        "MAX_COMPLETION_TOKENS",
        "TOKEN_LIMIT",
        "TOKENS_LIMIT",
    }
)

_EXACT_PLACEHOLDERS: frozenset[str] = frozenset(
    {
        "",
        "changeme",
        "change_me",
        "change-me",
        "replace_me",
        "replace-me",
        "replaceme",
        "localhost",
        "127.0.0.1",
        "true",
        "false",
        "yes",
        "no",
        "on",
        "off",
    }
)

_PREFIX_PLACEHOLDERS: tuple[str, ...] = (
    "your_",
    "your-",
    "example",
    "dummy",
    "test",
    "sample",
    "todo",
    "placeholder",
    "xxx",
    "0000",
    "http://localhost",
    "https://localhost",
    "http://127.0.0.1",
    "https://127.0.0.1",
)

_PRIVATE_KEY_HEADER_RE = re.compile(
    r"-----BEGIN\s[A-Z0-9 ]*PRIVATE KEY-----",
    re.IGNORECASE,
)

_PROVIDER_PREFIX_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sk-", re.compile(r"(?<![A-Za-z0-9_])sk-(?!your[-_]|placeholder|example|xxx+)[A-Za-z0-9_-]{8,}")),
    ("sk_live_", re.compile(r"(?<![A-Za-z0-9_])sk_live_[A-Za-z0-9_-]{8,}")),
    ("sk_test_", re.compile(r"(?<![A-Za-z0-9_])sk_test_[A-Za-z0-9_-]{8,}")),
    ("pk_live_", re.compile(r"(?<![A-Za-z0-9_])pk_live_[A-Za-z0-9_-]{8,}")),
    ("rk_live_", re.compile(r"(?<![A-Za-z0-9_])rk_live_[A-Za-z0-9_-]{8,}")),
    ("SG.", re.compile(r"(?<![A-Za-z0-9_])SG\.[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}")),
    ("ghp_", re.compile(r"(?<![A-Za-z0-9_])ghp_[A-Za-z0-9]{8,}")),
    ("gho_", re.compile(r"(?<![A-Za-z0-9_])gho_[A-Za-z0-9]{8,}")),
    ("ghs_", re.compile(r"(?<![A-Za-z0-9_])ghs_[A-Za-z0-9]{8,}")),
    ("github_pat_", re.compile(r"(?<![A-Za-z0-9_])github_pat_[A-Za-z0-9_]{8,}")),
    ("AKIA", re.compile(r"(?<![A-Za-z0-9_])AKIA[0-9A-Z]{8,}")),
    ("ASIA", re.compile(r"(?<![A-Za-z0-9_])ASIA[0-9A-Z]{8,}")),
    ("AIza", re.compile(r"(?<![A-Za-z0-9_])AIza[0-9A-Za-z_-]{8,}")),
    ("xoxb-", re.compile(r"(?<![A-Za-z0-9_])xoxb-[0-9A-Za-z-]{8,}")),
    ("xoxp-", re.compile(r"(?<![A-Za-z0-9_])xoxp-[0-9A-Za-z-]{8,}")),
    ("glpat-", re.compile(r"(?<![A-Za-z0-9_])glpat-[0-9A-Za-z_-]{8,}")),
    ("npm_", re.compile(r"(?<![A-Za-z0-9_])npm_[0-9A-Za-z]{8,}")),
    ("hf_", re.compile(r"(?<![A-Za-z0-9_])hf_[0-9A-Za-z]{8,}")),
    ("sq0", re.compile(r"(?<![A-Za-z0-9_])sq0[0-9A-Za-z_-]{8,}")),
)

_JWT_RE = re.compile(
    r"(?<![A-Za-z0-9_-])eyJ[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}(?![A-Za-z0-9_-])"
)

_COMMENT_ASSIGN_KEY_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)([ \t]*=[ \t]*)?")
_URI_CREDS_RE = re.compile(r"://([^:@/\s'\"]+):([^@/\s'\"]+)@([^:/\s'\"]+)")
_EXPORT_PREFIX_RE = re.compile(r"^export\s+")
_INLINE_COMMENT_RE = re.compile(r"(?<!\s)\s+#.*$")
_SK_PLACEHOLDER_RE = re.compile(r"^sk-(?:your[-_]|placeholder|example|xxx+)", re.IGNORECASE)
_LOCAL_HOSTS: frozenset[str] = frozenset({"localhost", "127.0.0.1", "::1", "[::1]"})


@dataclass(frozen=True)
class PathDecision:
    """Structured policy decision for a workspace path touch."""

    action: str  # "allow" | "confirm" | "block"
    reason: str
    notice: str | None = None


def _fold_name(segment: str) -> str:
    """Unicode NFC + casefold normalization for APFS-safe comparisons."""
    return unicodedata.normalize("NFC", segment).casefold()


def _normalize_parts(path_str: str) -> list[str]:
    """Split path into non-empty POSIX segments, preserving ``..`` segments."""
    normalized = path_str.replace("\\", "/")
    return [seg for seg in normalized.split("/") if seg and seg != "."]


def is_sensitive_path(rel_path: str) -> bool:
    """Return True if any segment or leaf matches sensitive path rules (case-insensitive)."""
    parts = _normalize_parts(rel_path)
    if not parts:
        return False
    folded = [_fold_name(p) for p in parts]
    # A leaf named ".git" is a regular file or symlink (e.g. gitdir: injection);
    # real ".git" directories are never entries in snapshots.
    if folded[-1] == ".git":
        return True
    n = len(folded)
    for i, part in enumerate(folded):
        if part in _SENSITIVE_DIRS:
            return True
        if part == ".git" and i + 1 < n:
            nxt = folded[i + 1]
            if nxt in _SENSITIVE_GIT_ENTRIES:
                return True
            if (
                nxt == "objects"
                and i + 3 < n
                and folded[i + 2] == "info"
                and folded[i + 3] == "alternates"
            ):
                return True
            if nxt == "modules" and i + 2 < n:
                rest = folded[i + 2 :]
                if any(seg in _SENSITIVE_GIT_ENTRIES for seg in rest):
                    return True
                for j in range(len(rest) - 2):
                    if (
                        rest[j] == "objects"
                        and rest[j + 1] == "info"
                        and rest[j + 2] == "alternates"
                    ):
                        return True
    base = folded[-1]
    if base in _SENSITIVE_BASENAMES:
        return True
    if base.startswith(".env.") and base not in _NON_SENSITIVE_ENV_TEMPLATES:
        return True
    if base.endswith(".pem") or base.endswith(".key"):
        return True
    return False


def is_env_template_path(rel_path: str) -> bool:
    """Return True if the path basename matches an allowlisted ``.env.*`` template name."""
    parts = _normalize_parts(rel_path)
    if not parts:
        return False
    return _fold_name(parts[-1]) in _NON_SENSITIVE_ENV_TEMPLATES


def _is_placeholder_value(value: str) -> bool:
    stripped = value.strip()
    if not stripped:
        return True
    low = stripped.lower()
    if low in _EXACT_PLACEHOLDERS:
        return True
    if low.startswith(_PREFIX_PLACEHOLDERS):
        return True
    if _SK_PLACEHOLDER_RE.match(stripped):
        return True
    if stripped.startswith("<") and stripped.endswith(">") and len(stripped) >= 2:
        return True
    if stripped.startswith("${") and stripped.endswith("}") and len(stripped) >= 3:
        return True
    if stripped.isdigit() and len(stripped) <= 6:
        return True
    return False


def _is_example_or_local_host(host: str) -> bool:
    norm = host.strip().lower().rstrip(".")
    if norm in _LOCAL_HOSTS:
        return True
    if norm.startswith("example.") or ".example." in norm or norm.endswith(".example") or norm == "example":
        return True
    return False


def _strip_matching_quotes(raw_val: str) -> tuple[str, bool]:
    if len(raw_val) >= 2 and raw_val[0] == raw_val[-1] and raw_val[0] in ("'", '"'):
        return raw_val[1:-1], True
    return raw_val, False


def _is_high_entropy_secret_value(value: str) -> bool:
    if len(value) < 16:
        return False
    has_lower = any("a" <= ch <= "z" for ch in value)
    has_upper = any("A" <= ch <= "Z" for ch in value)
    has_digit = any("0" <= ch <= "9" for ch in value)
    has_symbol = any(not ch.isalnum() for ch in value)
    char_classes = int(has_lower) + int(has_upper) + int(has_digit) + int(has_symbol)
    if char_classes >= 3:
        return True
    return len(set(value)) >= 10


def _scan_raw_text_for_secrets(text: str) -> tuple[bool, str]:
    if "-----" in text and _PRIVATE_KEY_HEADER_RE.search(text):
        return True, "private key header detected"
    for label, pattern in _PROVIDER_PREFIX_PATTERNS:
        if label not in text:
            continue
        if pattern.search(text):
            return True, f"provider secret prefix ({label}) detected"
    if "eyJ" in text and _JWT_RE.search(text):
        return True, "JWT token detected"
    if "://" in text:
        for match in _URI_CREDS_RE.finditer(text):
            _user, password, host = match.group(1), match.group(2), match.group(3)
            if _is_example_or_local_host(host):
                continue
            if _is_placeholder_value(password):
                continue
            return True, f"URI credentials detected for host {host}"
    return False, ""


def _is_secret_key_name(key: str, val: str) -> bool:
    key_upper = key.upper()
    if key_upper in _NON_SECRET_NUMERIC_KEYS and val.isdigit():
        return False
    return any(tok in key_upper for tok in _SECRET_KEY_SUBSTRINGS)


def _iter_comment_assignments(comment_body: str) -> list[tuple[str, str]]:
    """Extract ``(key, value)`` assignments inside a comment line in strict O(n) time."""
    if "=" not in comment_body:
        return []
    out: list[tuple[str, str]] = []
    n = len(comment_body)
    min_pos = 0
    unclosed_quotes: set[str] = set()
    wrap_stops = frozenset(" \t\r\n,;)]}")

    for match in _COMMENT_ASSIGN_KEY_RE.finditer(comment_body):
        if match.group(2) is None or match.start() < min_pos:
            continue
        key = match.group(1)
        val_start = match.end()
        if val_start >= n:
            break
        first = comment_body[val_start]
        if first in ("'", '"'):
            close_idx = -1 if first in unclosed_quotes else comment_body.find(first, val_start + 1)
            if close_idx != -1:
                out.append((key, comment_body[val_start + 1 : close_idx]))
                min_pos = close_idx + 1
                continue
            unclosed_quotes.add(first)
            val_start += 1
        val_end = val_start
        while val_end < n and comment_body[val_end] not in wrap_stops:
            val_end += 1
        if (
            comment_body.startswith("${", val_start)
            and val_end < n
            and comment_body[val_end] == "}"
            and (val_end + 1 >= n or comment_body[val_end + 1] in wrap_stops)
        ):
            val_end += 1
        out.append((key, comment_body[val_start:val_end]))
        min_pos = val_end
    return out


def has_secret_like_content(content: bytes) -> tuple[bool, str]:
    """Inspect ``.env.{example,sample,template}`` bytes for real secret-shaped values.

    Returns ``(True, reason_detail)`` when secret-like material is found,
    otherwise ``(False, "")``.
    """
    text = content.decode("utf-8", errors="replace")

    raw_hit, raw_detail = _scan_raw_text_for_secrets(text)
    if raw_hit:
        return True, raw_detail

    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#"):
            comment_body = line.lstrip("#").strip()
            for key, val in _iter_comment_assignments(comment_body):
                if _is_placeholder_value(val):
                    continue
                if _is_secret_key_name(key, val) and _is_high_entropy_secret_value(val):
                    return True, f"secret-like value assigned to {key} in comment"
            continue
        if _EXPORT_PREFIX_RE.match(line):
            line = _EXPORT_PREFIX_RE.sub("", line, count=1).strip()
        if "=" not in line:
            continue
        raw_key, raw_val = line.split("=", 1)
        key = raw_key.strip()
        val_stripped = raw_val.strip()
        if not key:
            continue
        val, was_quoted = _strip_matching_quotes(val_stripped)
        if not was_quoted:
            val = _INLINE_COMMENT_RE.sub("", val).strip()
            val, _ = _strip_matching_quotes(val)
        if _is_placeholder_value(val):
            continue
        if _is_secret_key_name(key, val) and _is_high_entropy_secret_value(val):
            return True, f"secret-like value assigned to {key}"

    return False, ""


def classify_sensitive_touch(
    rel_path: str,
    op: str,
    tracked: bool,
    content: bytes | None = None,
) -> PathDecision:
    """Classify a workspace path touch using ``(rel_path, op, tracked, content)``.

    Check ``is_sensitive_path`` first so template filenames inside sensitive
    directories (e.g. ``.ssh/.env.example``) stay blocked.
    """
    if is_sensitive_path(rel_path):
        if op == "delete":
            if tracked:
                return PathDecision(
                    action="allow",
                    reason="TRACKED_SENSITIVE_DELETE_ALLOWED",
                    notice="Tracked sensitive file deleted; git history may still contain prior contents.",
                )
            return PathDecision(
                action="confirm",
                reason="UNTRACKED_SENSITIVE_DELETE_CONFIRM",
                notice="Deleting untracked sensitive file may destroy the only copy; pass allow_sensitive=True to confirm.",
            )
        return PathDecision(
            action="block",
            reason="SENSITIVE_PATH_BLOCKED",
            notice=None,
        )

    if is_env_template_path(rel_path):
        if op == "delete":
            return PathDecision(action="allow", reason="ENV_TEMPLATE_DELETE", notice=None)
        if op in ("add", "modify") and content is not None:
            has_secret, detail = has_secret_like_content(content)
            if has_secret:
                return PathDecision(
                    action="block",
                    reason="TEMPLATE_SECRET_CONTENT_DETECTED",
                    notice=detail,
                )
        return PathDecision(action="allow", reason="ENV_TEMPLATE_CLEAN", notice=None)

    return PathDecision(action="allow", reason="NON_SENSITIVE", notice=None)
