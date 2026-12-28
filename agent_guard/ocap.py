"""Fine-grained Object-Capability (OCap) external capability broker.

Zero-dependency Python 3.11+ implementation providing:
- HMAC-SHA256 signed capability tokens with canonical JSON payloads.
- Strict monotonic attenuation across effects, scopes, uses, TTL, budget, and
  human-confirmation requirements.
- Atomic ancestor-chain consumption and cascading revocation.
- Local Unix-domain-socket JSON-line server and client so untrusted processes
  only hold a socket path and signed tokens, never the broker secret.
"""

from __future__ import annotations

import base64
import binascii
import collections
import copy
import hashlib
import hmac
import inspect
import json
import math
import os
import socket
import stat
import threading
import time
import unicodedata
import urllib.parse
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

ALLOWED_EFFECTS: tuple[str, ...] = (
    "fs.write",
    "git.push",
    "http.request",
    "shell.exec",
    "msg.send",
)

ERROR_CODES: frozenset[str] = frozenset(
    {
        "INVALID_SIGNATURE",
        "EXPIRED",
        "EXHAUSTED",
        "REVOKED",
        "ATTENUATION_VIOLATION",
        "SCOPE_VIOLATION",
        "CONFIRMATION_REQUIRED",
        "BUDGET_EXCEEDED",
        "MALFORMED_TOKEN",
    }
)

_TOKEN_VERSION = 1
_MAX_TOKEN_CHARS = 65_536
_DEFAULT_MAX_LINE_BYTES = 65_536
_DEFAULT_CLIENT_TIMEOUT_SECONDS = 10
_BASE64URL_CHARS = frozenset(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
)
_PAYLOAD_KEYS = frozenset(
    {"v", "token_id", "parent_id", "spec", "issued_at_ms", "expires_at_ms"}
)
_SPEC_KEYS = frozenset(
    {
        "effect",
        "allowed_roots",
        "allowed_remotes",
        "allowed_branches",
        "forbid_force",
        "allowed_domains",
        "allowed_methods",
        "allowed_path_prefixes",
        "allowed_argv_prefixes",
        "allowed_cwd_roots",
        "allowed_recipients",
        "allowed_subject_prefixes",
        "allowed_body_sha256",
        "max_payload_bytes",
        "allowed_attachment_ids",
        "allowed_bindings",
        "require_confirm_for_untrusted_text",
        "max_uses",
        "ttl_seconds",
        "max_cost_microusd",
        "require_human_confirm",
    }
)
_SHA256_HEX_CHARS = frozenset("0123456789abcdefABCDEF")
_SIG_BYTES_LEN = 32
_UNIX_PATH_MAX_BYTES = 104
_MAX_URL_DECODE_ROUNDS = 4
_MAX_INT64 = (1 << 63) - 1
_MAX_TTL_SECONDS = 1 << 52
_MAX_CONCURRENT_CONNS = 64
_RECV_CHUNK_BYTES = 4096
_UMASK_LOCK = threading.Lock()
_FORBIDDEN_GIT_FLAGS = frozenset(
    {
        "--all",
        "--mirror",
        "--tags",
        "--follow-tags",
        "--prune",
        "--delete",
        "--repo",
        "--receive-pack",
        "--exec",
        "--upload-pack",
    }
)
_FORBIDDEN_GIT_FLAG_PREFIXES = (
    "--delete=",
    "--repo=",
    "--receive-pack=",
    "--exec=",
    "--upload-pack=",
)
_FORCE_GIT_FLAG_PREFIXES = ("--force",)
_SENSITIVE_CWD_DIRS: frozenset[str] = frozenset({".ssh", ".aws", ".gnupg"})
_SENSITIVE_GIT_ENTRIES: frozenset[str] = frozenset(
    {"hooks", "config", "config.worktree", "commondir"}
)


def _fold_name(segment: str) -> str:
    """Unicode NFC + casefold normalization for APFS-safe comparisons."""
    return unicodedata.normalize("NFC", segment).casefold()


def _is_sensitive_dir_path(path_str: str) -> bool:
    """Return True if path_str traverses a sensitive directory (NFC+casefold)."""
    normalized = path_str.replace("\\", "/")
    parts = [seg for seg in normalized.split("/") if seg and seg != "."]
    if not parts:
        return False
    folded = [_fold_name(p) for p in parts]
    if folded[-1] == ".git":
        return True
    n = len(folded)
    for i, part in enumerate(folded):
        if part in _SENSITIVE_CWD_DIRS:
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
    return False


def _executor_accepts_spec(executor: Callable[..., Any]) -> bool:
    try:
        sig = inspect.signature(executor)
    except (TypeError, ValueError):
        return False
    for param in sig.parameters.values():
        if param.kind is inspect.Parameter.VAR_KEYWORD:
            return True
        if param.name == "spec" and param.kind in (
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
            inspect.Parameter.KEYWORD_ONLY,
        ):
            return True
    return False


class OcapError(Exception):
    """Structured error raised by the capability broker and client."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"[{self.code}] {self.message}")


def _default_clock_ms() -> int:
    return time.time_ns() // 1_000_000


def _require_exact_int(
    value: Any,
    name: str,
    *,
    min_value: int | None = None,
    max_value: int | None = _MAX_INT64,
) -> int:
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    if min_value is not None and value < min_value:
        raise ValueError(f"{name} must be >= {min_value}, got {value}")
    if max_value is not None and value > max_value:
        raise ValueError(f"{name} must be <= {max_value}, got {value}")
    return value


def _require_bool(value: Any, name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{name} must be a bool, got {type(value).__name__}")
    return value


def _has_surrogate(text: str) -> bool:
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        return True
    return False


def _reject_surrogates_in_obj(obj: Any, *, error_cls: type[Exception] = ValueError) -> None:
    stack = [obj]
    while stack:
        current = stack.pop()
        t = type(current)
        if t is str:
            if _has_surrogate(current):
                raise error_cls("Lone Unicode surrogate rejected")
        elif t is dict:
            for k, v in current.items():
                if type(k) is str and _has_surrogate(k):
                    raise error_cls("Lone Unicode surrogate in key rejected")
                stack.append(v)
        elif t is list or t is tuple:
            stack.extend(current)


def _normalize_str_tuple(
    value: Any,
    name: str,
    *,
    transform: Callable[[str], str] | None = None,
) -> tuple[str, ...]:
    if not isinstance(value, (tuple, list)):
        raise ValueError(f"{name} must be a tuple or list of strings")
    items: list[str] = []
    for elem in value:
        if type(elem) is not str:
            raise ValueError(f"{name} elements must be strings")
        if _has_surrogate(elem):
            raise ValueError(f"{name} elements must not contain lone surrogates")
        if transform is not None:
            elem = transform(elem)
        items.append(elem)
    return tuple(items)


def _normalize_argv_prefixes(value: Any) -> tuple[tuple[str, ...], ...]:
    if not isinstance(value, (tuple, list)):
        raise ValueError("allowed_argv_prefixes must be a tuple or list of string tuples")
    prefixes: list[tuple[str, ...]] = []
    for prefix in value:
        if not isinstance(prefix, (tuple, list)):
            raise ValueError("each argv prefix must be a tuple or list of strings")
        parts: list[str] = []
        for elem in prefix:
            if type(elem) is not str:
                raise ValueError("argv prefix elements must be strings")
            if _has_surrogate(elem):
                raise ValueError("argv prefix elements must not contain lone surrogates")
            parts.append(elem)
        prefixes.append(tuple(parts))
    return tuple(prefixes)


def _normalize_sha256_tuple(value: Any, name: str) -> tuple[str, ...]:
    if not isinstance(value, (tuple, list)):
        raise ValueError(f"{name} must be a tuple or list of SHA-256 hex strings")
    items: list[str] = []
    for elem in value:
        if type(elem) is not str or len(elem) != 64 or not all(ch in _SHA256_HEX_CHARS for ch in elem):
            raise ValueError(f"{name} elements must be 64-character hex SHA-256 digests")
        items.append(elem.lower())
    return tuple(items)


def _normalize_effect_bindings(value: Any) -> tuple[tuple[str, str, str, int], ...]:
    if not isinstance(value, (tuple, list)):
        raise ValueError("allowed_bindings must be a tuple or list of 4-tuples")
    bindings: list[tuple[str, str, str, int]] = []
    for entry in value:
        if not isinstance(entry, (tuple, list)) or len(entry) != 4:
            raise ValueError(
                "each allowed_bindings entry must be (recipient, op, target, max_qty)"
            )
        recipient, op, target, max_qty = entry
        for label, s in (("recipient", recipient), ("op", op), ("target", target)):
            if type(s) is not str or "\x00" in s or _has_surrogate(s):
                raise ValueError(f"allowed_bindings {label} must be a valid string without NUL")
        if not recipient or not op:
            raise ValueError("allowed_bindings recipient and op must be non-empty")
        qty = _require_exact_int(max_qty, "allowed_bindings.max_qty", min_value=0)
        bindings.append((recipient, op, target, qty))
    return tuple(bindings)


def _request_has_untrusted_text(request: Any) -> bool:
    """Fail-closed check for untrusted free-text taint markers in a request."""
    if type(request) is not dict:
        return True
    if "has_untrusted_text" in request:
        flag = request["has_untrusted_text"]
        if flag is not False and flag is not None:
            return True
    if "untrusted_fields" in request:
        fields = request["untrusted_fields"]
        if fields is not None:
            if not isinstance(fields, (list, tuple)) or len(fields) > 0:
                return True
    return False


def _validate_msg_text_field(val: Any, name: str) -> str:
    if type(val) is not str or "\x00" in val or _has_surrogate(val):
        raise OcapError(
            "SCOPE_VIOLATION",
            f"msg.send {name} must be a valid string without NUL bytes",
        )
    return val


def _extract_msg_attachment_ids(request: dict[str, Any]) -> list[str]:
    raw = request.get("attachments")
    if raw is None:
        return []
    if not isinstance(raw, (list, tuple)):
        raise OcapError("SCOPE_VIOLATION", "msg.send attachments must be a list")
    ids: list[str] = []
    for item in raw:
        if type(item) is str:
            att_id = item
        elif type(item) is dict:
            att_id = item.get("file_id")
        else:
            raise OcapError(
                "SCOPE_VIOLATION",
                "msg.send attachment entries must be string IDs or dicts with 'file_id'",
            )
        if type(att_id) is not str or not att_id or "\x00" in att_id or _has_surrogate(att_id):
            raise OcapError(
                "SCOPE_VIOLATION",
                "msg.send attachment file_id must be a valid non-empty string",
            )
        ids.append(att_id)
    return ids


def _b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _b64url_decode(text: str) -> bytes:
    if type(text) is not str or not text:
        raise OcapError("MALFORMED_TOKEN", "Empty or non-string base64url segment")
    if not all(ch in _BASE64URL_CHARS for ch in text):
        raise OcapError("MALFORMED_TOKEN", "Invalid characters in base64url segment")
    rem = len(text) % 4
    if rem == 1:
        raise OcapError("MALFORMED_TOKEN", "Invalid base64url segment length")
    padded = text + ("=" * ((4 - rem) % 4))
    try:
        raw = base64.urlsafe_b64decode(padded.encode("ascii"))
    except (binascii.Error, ValueError) as exc:
        raise OcapError("MALFORMED_TOKEN", f"Invalid base64url encoding: {exc}") from exc
    if _b64url_encode(raw) != text:
        raise OcapError("MALFORMED_TOKEN", "Non-canonical base64url segment")
    return raw


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"Unsupported JSON constant: {token}")


def _parse_finite_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite JSON float rejected: {token}")
    return val


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key: {key}")
        obj[key] = val
    return obj


def _canonical_json_bytes(obj: Any) -> bytes:
    _reject_surrogates_in_obj(obj, error_cls=ValueError)
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def _strict_json_loads(raw: bytes | str) -> Any:
    if isinstance(raw, bytes):
        text = raw.decode("utf-8")
    else:
        text = raw
    try:
        parsed = json.loads(
            text,
            parse_float=_parse_finite_float,
            parse_constant=_reject_json_constant,
            object_pairs_hook=_reject_duplicate_keys,
        )
    except RecursionError as exc:
        raise ValueError("JSON nesting too deep") from exc
    _reject_surrogates_in_obj(parsed, error_cls=ValueError)
    return parsed


def _has_dotdot_segment(path_str: str) -> bool:
    normalized = path_str.replace("\\", "/")
    return ".." in normalized.split("/")


def _validate_fs_path_syntax(path_str: str, *, error_code: str) -> str:
    if type(path_str) is not str or not path_str:
        raise OcapError(error_code, "Filesystem path must be a non-empty string")
    if _has_surrogate(path_str):
        raise OcapError(error_code, "Filesystem path contains lone surrogate")
    if "\x00" in path_str:
        raise OcapError(error_code, "Filesystem path contains NUL byte")
    if _has_dotdot_segment(path_str):
        raise OcapError(error_code, f"Path traversal ('..') rejected: {path_str}")
    return path_str


def _resolve_fs_real(path_str: str, *, error_code: str) -> Path:
    _validate_fs_path_syntax(path_str, error_code=error_code)
    try:
        resolved = os.path.realpath(path_str, strict=False)
    except (OSError, ValueError) as exc:
        raise OcapError(error_code, f"Cannot resolve path: {exc}") from exc
    resolved_path = Path(resolved)
    # os.path.realpath(..., strict=False) stops at symlink loops without raising.
    for anc in (resolved_path, *resolved_path.parents):
        try:
            if stat.S_ISLNK(os.lstat(anc).st_mode):
                raise OcapError(error_code, f"Symlink loop detected in path: {path_str}")
        except FileNotFoundError:
            continue
        except OSError as exc:
            raise OcapError(error_code, f"Cannot inspect path: {exc}") from exc
    return resolved_path


def _is_within_root(candidate: Path, root: Path) -> bool:
    try:
        if candidate.is_relative_to(root):
            return True
    except ValueError:
        return False
    # Handle case-insensitive / normalization-insensitive filesystems (e.g. macOS APFS)
    # without loosening containment on case-sensitive filesystems.
    try:
        root_stat = os.lstat(root)
    except OSError:
        return False
    for anc in (candidate, *candidate.parents):
        try:
            anc_stat = os.lstat(anc)
        except OSError:
            continue
        if os.path.samestat(anc_stat, root_stat):
            return True
    return False


def _validate_domain_pattern(pattern: str, *, error_code: str) -> str:
    if type(pattern) is not str or not pattern:
        raise OcapError(error_code, "Domain pattern must be a non-empty string")
    if not pattern.isascii():
        raise OcapError(error_code, f"Non-ASCII domain pattern rejected: {pattern}")
    dom = pattern.lower()
    if dom.endswith("."):
        dom = dom[:-1]
    if not dom:
        raise OcapError(error_code, "Domain pattern is empty")
    if any(
        ord(ch) <= 0x20 or ord(ch) == 0x7F or ch in "/@:?#\\\x00" for ch in dom
    ):
        raise OcapError(error_code, f"Invalid domain pattern: {pattern}")
    if dom.startswith("*."):
        suffix = dom[2:]
        if not suffix or "*" in suffix or suffix.startswith(".") or ".." in suffix:
            raise OcapError(error_code, f"Invalid wildcard domain pattern: {pattern}")
    elif "*" in dom:
        raise OcapError(error_code, f"Invalid wildcard placement in domain: {pattern}")
    elif dom.startswith(".") or ".." in dom:
        raise OcapError(error_code, f"Invalid domain pattern: {pattern}")
    return dom


def _domain_matches(hostname: str, pattern: str) -> bool:
    if type(hostname) is not str or not hostname or not hostname.isascii():
        return False
    host = hostname.lower()
    if host.endswith("."):
        host = host[:-1]
    pat = _validate_domain_pattern(pattern, error_code="SCOPE_VIOLATION")
    if pat.startswith("*."):
        suffix = pat[2:]
        return host.endswith("." + suffix) and len(host) > len(suffix) + 1
    return host == pat


def _domain_pattern_subset(child_pat: str, parent_pat: str) -> bool:
    child = _validate_domain_pattern(child_pat, error_code="ATTENUATION_VIOLATION")
    parent = _validate_domain_pattern(parent_pat, error_code="ATTENUATION_VIOLATION")
    if child.startswith("*."):
        if not parent.startswith("*."):
            return False
        c_suf = child[2:]
        p_suf = parent[2:]
        return c_suf == p_suf or c_suf.endswith("." + p_suf)
    if parent.startswith("*."):
        suffix = parent[2:]
        return child.endswith("." + suffix) and len(child) > len(suffix) + 1
    return child == parent


def _check_http_path_round(current: str, raw_path: str, *, error_code: str) -> None:
    for ch in current:
        if ch in ("\x00", "\\", "?", "#") or ord(ch) < 0x20 or ord(ch) == 0x7F:
            raise OcapError(
                error_code, f"Disallowed character in HTTP path: {raw_path}"
            )
    if current.startswith("//"):
        raise OcapError(
            error_code, f"Protocol-relative '//' rejected in HTTP path: {raw_path}"
        )
    for seg in current.split("/"):
        base_seg = seg.split(";", 1)[0]
        if base_seg in (".", ".."):
            raise OcapError(error_code, f"Path traversal in HTTP path: {raw_path}")


def _decode_and_check_http_path(raw_path: str, *, error_code: str) -> str:
    if type(raw_path) is not str or not raw_path:
        raise OcapError(error_code, "HTTP path must be a non-empty string")
    if _has_surrogate(raw_path):
        raise OcapError(error_code, "HTTP path contains lone surrogate")
    if not raw_path.startswith("/"):
        raise OcapError(error_code, f"HTTP path must start with '/': {raw_path}")

    current = raw_path
    for _ in range(_MAX_URL_DECODE_ROUNDS):
        _check_http_path_round(current, raw_path, error_code=error_code)
        decoded = urllib.parse.unquote(current)
        if decoded == current:
            return raw_path
        current = decoded

    # Reject deeply nested percent-encoding evasion attempts.
    if urllib.parse.unquote(current) != current:
        raise OcapError(error_code, f"Excessive percent-encoding in HTTP path: {raw_path}")
    _check_http_path_round(current, raw_path, error_code=error_code)
    return raw_path


def _http_prefix_allows(candidate: str, prefix: str) -> bool:
    if prefix == "/":
        return candidate.startswith("/")
    if prefix.endswith("/"):
        return candidate.startswith(prefix)
    return candidate == prefix or candidate.startswith(prefix + "/")


def _is_force_flag(flag: str) -> bool:
    if flag in ("--force", "-f", "--force-with-lease", "--force-if-includes"):
        return True
    if any(flag.startswith(pref) for pref in _FORCE_GIT_FLAG_PREFIXES):
        return True
    if flag.startswith("-") and not flag.startswith("--") and len(flag) > 1:
        if "f" in flag[1:]:
            return True
    return False


def _is_forbidden_git_flag(flag: str) -> bool:
    if flag in _FORBIDDEN_GIT_FLAGS:
        return True
    if any(flag.startswith(pref) for pref in _FORBIDDEN_GIT_FLAG_PREFIXES):
        return True
    if flag.startswith("-") and not flag.startswith("--") and len(flag) > 1:
        if "d" in flag[1:]:
            return True
    return False


def _strip_refs_heads(ref: str) -> str:
    prefix = "refs/heads/"
    if ref.startswith(prefix):
        return ref[len(prefix) :]
    return ref


def _validate_git_ref_name(name: Any, label: str, *, error_code: str) -> str:
    if type(name) is not str or not name:
        raise OcapError(error_code, f"{label} must be a non-empty string")
    if _has_surrogate(name):
        raise OcapError(error_code, f"{label} contains lone surrogate")
    if name.startswith("-") or "*" in name or any(ord(ch) <= 0x20 or ord(ch) == 0x7F for ch in name):
        raise OcapError(error_code, f"Invalid {label}: {name!r}")
    return name


def _validate_git_refspec(rs: str, spec: CapabilitySpec) -> None:
    if type(rs) is not str or not rs:
        raise OcapError("SCOPE_VIOLATION", "git.push refspec must be a string")
    if _has_surrogate(rs) or any(ord(ch) <= 0x20 or ord(ch) == 0x7F for ch in rs):
        raise OcapError("SCOPE_VIOLATION", f"Invalid git.push refspec: {rs!r}")
    if rs.startswith("+"):
        if spec.forbid_force:
            raise OcapError("SCOPE_VIOLATION", f"Force refspec forbidden: {rs}")
        clean_rs = rs[1:]
    else:
        clean_rs = rs
    if clean_rs.startswith("+") or not clean_rs:
        raise OcapError("SCOPE_VIOLATION", f"Malformed git.push refspec: {rs}")
    if clean_rs.count(":") > 1:
        raise OcapError("SCOPE_VIOLATION", f"Malformed git.push refspec: {rs}")
    if ":" in clean_rs:
        src, dst = clean_rs.split(":", 1)
        if not src:
            raise OcapError(
                "SCOPE_VIOLATION", f"Branch deletion refspec forbidden: {rs}"
            )
    else:
        dst = clean_rs
    if not dst or "*" in dst:
        raise OcapError("SCOPE_VIOLATION", f"Invalid refspec destination: {rs}")
    dst_branch = _strip_refs_heads(dst)
    if dst_branch not in spec.allowed_branches:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Refspec destination branch not allowed: {dst_branch!r}",
        )


@dataclass(frozen=True)
class CapabilitySpec:
    """Immutable specification of a capability and its limits."""

    effect: str
    allowed_roots: tuple[str, ...] = ()
    allowed_remotes: tuple[str, ...] = ()
    allowed_branches: tuple[str, ...] = ()
    forbid_force: bool = True
    allowed_domains: tuple[str, ...] = ()
    allowed_methods: tuple[str, ...] = ()
    allowed_path_prefixes: tuple[str, ...] = ()
    allowed_argv_prefixes: tuple[tuple[str, ...], ...] = ()
    allowed_cwd_roots: tuple[str, ...] | None = None
    allowed_recipients: tuple[str, ...] = ()
    allowed_subject_prefixes: tuple[str, ...] | None = None
    allowed_body_sha256: tuple[str, ...] | None = None
    max_payload_bytes: int | None = None
    allowed_attachment_ids: tuple[str, ...] | None = None
    allowed_bindings: tuple[tuple[str, str, str, int], ...] | None = None
    require_confirm_for_untrusted_text: bool = False
    max_uses: int = 1
    ttl_seconds: int = 300
    max_cost_microusd: int | None = None
    require_human_confirm: bool = False

    def __post_init__(self) -> None:
        if type(self.effect) is not str or self.effect not in ALLOWED_EFFECTS:
            raise ValueError(
                f"effect must be one of {ALLOWED_EFFECTS}, got {self.effect!r}"
            )
        object.__setattr__(
            self,
            "allowed_roots",
            _normalize_str_tuple(self.allowed_roots, "allowed_roots"),
        )
        object.__setattr__(
            self,
            "allowed_remotes",
            _normalize_str_tuple(self.allowed_remotes, "allowed_remotes"),
        )
        object.__setattr__(
            self,
            "allowed_branches",
            _normalize_str_tuple(self.allowed_branches, "allowed_branches"),
        )
        object.__setattr__(
            self,
            "forbid_force",
            _require_bool(self.forbid_force, "forbid_force"),
        )
        object.__setattr__(
            self,
            "allowed_domains",
            _normalize_str_tuple(
                self.allowed_domains,
                "allowed_domains",
                transform=lambda s: s.lower() if s.isascii() else s,
            ),
        )
        object.__setattr__(
            self,
            "allowed_methods",
            _normalize_str_tuple(
                self.allowed_methods, "allowed_methods", transform=str.upper
            ),
        )
        object.__setattr__(
            self,
            "allowed_path_prefixes",
            _normalize_str_tuple(self.allowed_path_prefixes, "allowed_path_prefixes"),
        )
        object.__setattr__(
            self,
            "allowed_argv_prefixes",
            _normalize_argv_prefixes(self.allowed_argv_prefixes),
        )
        if self.allowed_cwd_roots is not None:
            object.__setattr__(
                self,
                "allowed_cwd_roots",
                _normalize_str_tuple(self.allowed_cwd_roots, "allowed_cwd_roots"),
            )
        object.__setattr__(
            self,
            "allowed_recipients",
            _normalize_str_tuple(self.allowed_recipients, "allowed_recipients"),
        )
        if self.allowed_subject_prefixes is not None:
            object.__setattr__(
                self,
                "allowed_subject_prefixes",
                _normalize_str_tuple(
                    self.allowed_subject_prefixes, "allowed_subject_prefixes"
                ),
            )
        if self.allowed_body_sha256 is not None:
            object.__setattr__(
                self,
                "allowed_body_sha256",
                _normalize_sha256_tuple(
                    self.allowed_body_sha256, "allowed_body_sha256"
                ),
            )
        if self.max_payload_bytes is not None:
            object.__setattr__(
                self,
                "max_payload_bytes",
                _require_exact_int(
                    self.max_payload_bytes, "max_payload_bytes", min_value=0
                ),
            )
        if self.allowed_attachment_ids is not None:
            object.__setattr__(
                self,
                "allowed_attachment_ids",
                _normalize_str_tuple(
                    self.allowed_attachment_ids, "allowed_attachment_ids"
                ),
            )
        if self.allowed_bindings is not None:
            object.__setattr__(
                self,
                "allowed_bindings",
                _normalize_effect_bindings(self.allowed_bindings),
            )
        object.__setattr__(
            self,
            "require_confirm_for_untrusted_text",
            _require_bool(
                self.require_confirm_for_untrusted_text,
                "require_confirm_for_untrusted_text",
            ),
        )
        object.__setattr__(
            self,
            "max_uses",
            _require_exact_int(self.max_uses, "max_uses", min_value=1),
        )
        object.__setattr__(
            self,
            "ttl_seconds",
            _require_exact_int(
                self.ttl_seconds,
                "ttl_seconds",
                min_value=1,
                max_value=_MAX_TTL_SECONDS,
            ),
        )
        if self.max_cost_microusd is not None:
            object.__setattr__(
                self,
                "max_cost_microusd",
                _require_exact_int(
                    self.max_cost_microusd, "max_cost_microusd", min_value=0
                ),
            )
        object.__setattr__(
            self,
            "require_human_confirm",
            _require_bool(self.require_human_confirm, "require_human_confirm"),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "effect": self.effect,
            "allowed_roots": list(self.allowed_roots),
            "allowed_remotes": list(self.allowed_remotes),
            "allowed_branches": list(self.allowed_branches),
            "forbid_force": self.forbid_force,
            "allowed_domains": list(self.allowed_domains),
            "allowed_methods": list(self.allowed_methods),
            "allowed_path_prefixes": list(self.allowed_path_prefixes),
            "allowed_argv_prefixes": [list(p) for p in self.allowed_argv_prefixes],
            "allowed_cwd_roots": (
                list(self.allowed_cwd_roots)
                if self.allowed_cwd_roots is not None
                else None
            ),
            "allowed_recipients": list(self.allowed_recipients),
            "allowed_subject_prefixes": (
                list(self.allowed_subject_prefixes)
                if self.allowed_subject_prefixes is not None
                else None
            ),
            "allowed_body_sha256": (
                list(self.allowed_body_sha256)
                if self.allowed_body_sha256 is not None
                else None
            ),
            "max_payload_bytes": self.max_payload_bytes,
            "allowed_attachment_ids": (
                list(self.allowed_attachment_ids)
                if self.allowed_attachment_ids is not None
                else None
            ),
            "allowed_bindings": (
                [list(b) for b in self.allowed_bindings]
                if self.allowed_bindings is not None
                else None
            ),
            "require_confirm_for_untrusted_text": self.require_confirm_for_untrusted_text,
            "max_uses": self.max_uses,
            "ttl_seconds": self.ttl_seconds,
            "max_cost_microusd": self.max_cost_microusd,
            "require_human_confirm": self.require_human_confirm,
        }

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> CapabilitySpec:
        if type(d) is not dict:
            raise OcapError("MALFORMED_TOKEN", "CapabilitySpec payload must be a dict")
        unknown = set(d.keys()) - _SPEC_KEYS
        if unknown:
            raise OcapError(
                "MALFORMED_TOKEN",
                f"Unknown CapabilitySpec fields: {sorted(unknown)}",
            )
        if "effect" not in d:
            raise OcapError("MALFORMED_TOKEN", "CapabilitySpec missing 'effect'")
        try:
            return cls(
                effect=d["effect"],
                allowed_roots=d.get("allowed_roots", ()),
                allowed_remotes=d.get("allowed_remotes", ()),
                allowed_branches=d.get("allowed_branches", ()),
                forbid_force=d.get("forbid_force", True),
                allowed_domains=d.get("allowed_domains", ()),
                allowed_methods=d.get("allowed_methods", ()),
                allowed_path_prefixes=d.get("allowed_path_prefixes", ()),
                allowed_argv_prefixes=d.get("allowed_argv_prefixes", ()),
                allowed_cwd_roots=d.get("allowed_cwd_roots", None),
                allowed_recipients=d.get("allowed_recipients", ()),
                allowed_subject_prefixes=d.get("allowed_subject_prefixes", None),
                allowed_body_sha256=d.get("allowed_body_sha256", None),
                max_payload_bytes=d.get("max_payload_bytes", None),
                allowed_attachment_ids=d.get("allowed_attachment_ids", None),
                allowed_bindings=d.get("allowed_bindings", None),
                require_confirm_for_untrusted_text=d.get(
                    "require_confirm_for_untrusted_text", False
                ),
                max_uses=d.get("max_uses", 1),
                ttl_seconds=d.get("ttl_seconds", 300),
                max_cost_microusd=d.get("max_cost_microusd", None),
                require_human_confirm=d.get("require_human_confirm", False),
            )
        except (TypeError, ValueError) as exc:
            raise OcapError("MALFORMED_TOKEN", f"Invalid CapabilitySpec: {exc}") from exc


@dataclass(frozen=True)
class CapToken:
    """Signed capability token returned by the broker."""

    token: str
    token_id: str
    parent_id: str | None
    spec: CapabilitySpec
    issued_at_ms: int
    expires_at_ms: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "token": self.token,
            "token_id": self.token_id,
            "parent_id": self.parent_id,
            "spec": self.spec.to_dict(),
            "issued_at_ms": self.issued_at_ms,
            "expires_at_ms": self.expires_at_ms,
        }


@dataclass
class _TokenRecord:
    token_id: str
    parent_id: str | None
    spec: CapabilitySpec
    issued_at_ms: int
    expires_at_ms: int
    remaining_uses: int
    remaining_budget_microusd: int | None
    children: list[str]
    resolved_roots: tuple[Path, ...] = ()
    revoked: bool = False
    revoked_at_ms: int | None = None


def _check_attenuation_scope(
    parent: CapabilitySpec,
    child: CapabilitySpec,
    *,
    parent_resolved_roots: tuple[Path, ...] | None = None,
) -> tuple[Path, ...]:
    if child.effect != parent.effect:
        raise OcapError(
            "ATTENUATION_VIOLATION",
            f"Cannot change effect from {parent.effect!r} to {child.effect!r}",
        )

    effect = parent.effect

    if effect == "fs.write":
        parent_roots = (
            list(parent_resolved_roots)
            if parent_resolved_roots is not None
            else [
                _resolve_fs_real(r, error_code="ATTENUATION_VIOLATION")
                for r in parent.allowed_roots
            ]
        )
        child_resolved: list[Path] = []
        for raw_child_root in child.allowed_roots:
            if not parent_roots:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Parent fs.write has empty allowed_roots (deny-all)",
                )
            child_root = _resolve_fs_real(
                raw_child_root, error_code="ATTENUATION_VIOLATION"
            )
            if not any(_is_within_root(child_root, pr) for pr in parent_roots):
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"Child root escapes parent allowed_roots: {raw_child_root}",
                )
            child_resolved.append(child_root)
        return tuple(child_resolved)

    if effect == "git.push":
        parent_remotes = set(parent.allowed_remotes)
        parent_branches = set(parent.allowed_branches)
        for remote in child.allowed_remotes:
            _validate_git_ref_name(
                remote, "Remote", error_code="ATTENUATION_VIOLATION"
            )
            if remote not in parent_remotes:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"Remote not permitted by parent: {remote}",
                )
        for branch in child.allowed_branches:
            _validate_git_ref_name(
                branch, "Branch", error_code="ATTENUATION_VIOLATION"
            )
            if branch not in parent_branches:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"Branch not permitted by parent: {branch}",
                )
        if parent.forbid_force and not child.forbid_force:
            raise OcapError(
                "ATTENUATION_VIOLATION",
                "Cannot clear forbid_force when parent requires forbid_force=True",
            )
        return ()

    if effect == "http.request":
        for child_dom in child.allowed_domains:
            norm_dom = _validate_domain_pattern(
                child_dom, error_code="ATTENUATION_VIOLATION"
            )
            if not any(
                _domain_pattern_subset(norm_dom, pdom)
                for pdom in parent.allowed_domains
            ):
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"Domain not permitted by parent: {child_dom}",
                )
        parent_methods = set(parent.allowed_methods)
        for method in child.allowed_methods:
            if not method or method not in parent_methods:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"HTTP method not permitted by parent: {method}",
                )
        parent_prefixes = [
            _decode_and_check_http_path(pp, error_code="ATTENUATION_VIOLATION")
            for pp in parent.allowed_path_prefixes
        ]
        for raw_cp in child.allowed_path_prefixes:
            cp = _decode_and_check_http_path(raw_cp, error_code="ATTENUATION_VIOLATION")
            if not any(_http_prefix_allows(cp, pp) for pp in parent_prefixes):
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"HTTP path prefix not permitted by parent: {raw_cp}",
                )
        return ()

    if effect == "shell.exec":
        for cpref in child.allowed_argv_prefixes:
            if not cpref or any(not part or "\x00" in part for part in cpref):
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Empty or invalid argv prefix is not allowed",
                )
            if not any(
                len(ppref) > 0
                and len(cpref) >= len(ppref)
                and cpref[: len(ppref)] == ppref
                for ppref in parent.allowed_argv_prefixes
            ):
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"argv prefix widens parent scope: {list(cpref)}",
                )
        if parent.allowed_cwd_roots is not None:
            if child.allowed_cwd_roots is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear allowed_cwd_roots set by parent",
                )
            parent_cwd_roots = (
                list(parent_resolved_roots)
                if parent_resolved_roots is not None
                else [
                    _resolve_fs_real(r, error_code="ATTENUATION_VIOLATION")
                    for r in parent.allowed_cwd_roots
                ]
            )
            child_resolved_cwd: list[Path] = []
            for raw_child_cwd in child.allowed_cwd_roots:
                if not parent_cwd_roots:
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        "Parent shell.exec has empty allowed_cwd_roots (deny-all)",
                    )
                child_cwd = _resolve_fs_real(
                    raw_child_cwd, error_code="ATTENUATION_VIOLATION"
                )
                if not any(_is_within_root(child_cwd, pr) for pr in parent_cwd_roots):
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"Child cwd root escapes parent allowed_cwd_roots: {raw_child_cwd}",
                    )
                child_resolved_cwd.append(child_cwd)
            return tuple(child_resolved_cwd)
        if child.allowed_cwd_roots is not None:
            return tuple(
                _resolve_fs_real(r, error_code="ATTENUATION_VIOLATION")
                for r in child.allowed_cwd_roots
            )
        return ()

    if effect == "msg.send":
        parent_recipients = set(parent.allowed_recipients)
        for recipient in child.allowed_recipients:
            if recipient not in parent_recipients:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"Recipient not permitted by parent: {recipient}",
                )
        if parent.allowed_subject_prefixes is not None:
            if child.allowed_subject_prefixes is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear allowed_subject_prefixes set by parent",
                )
            for cpref in child.allowed_subject_prefixes:
                if not any(cpref.startswith(ppref) for ppref in parent.allowed_subject_prefixes):
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"Subject prefix widens parent scope: {cpref!r}",
                    )
        if parent.allowed_body_sha256 is not None:
            if child.allowed_body_sha256 is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear allowed_body_sha256 set by parent",
                )
            parent_digests = set(parent.allowed_body_sha256)
            for dig in child.allowed_body_sha256:
                if dig not in parent_digests:
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"Body SHA-256 not permitted by parent: {dig}",
                    )
        if parent.max_payload_bytes is not None:
            if child.max_payload_bytes is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear max_payload_bytes set by parent",
                )
            if child.max_payload_bytes > parent.max_payload_bytes:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    f"max_payload_bytes {child.max_payload_bytes} exceeds parent {parent.max_payload_bytes}",
                )
        if parent.allowed_attachment_ids is not None:
            if child.allowed_attachment_ids is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear allowed_attachment_ids set by parent",
                )
            parent_atts = set(parent.allowed_attachment_ids)
            for att_id in child.allowed_attachment_ids:
                if att_id not in parent_atts:
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"Attachment ID not permitted by parent: {att_id!r}",
                    )
        if parent.allowed_bindings is not None:
            if child.allowed_bindings is None:
                raise OcapError(
                    "ATTENUATION_VIOLATION",
                    "Cannot clear allowed_bindings set by parent",
                )
            for cr, co, ct, cq in child.allowed_bindings:
                if not any(
                    pr == cr and po == co and pt == ct and cq <= pq
                    for pr, po, pt, pq in parent.allowed_bindings
                ):
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"Effect binding widens parent scope: {(cr, co, ct, cq)!r}",
                    )
        return ()

    raise OcapError("ATTENUATION_VIOLATION", f"Unsupported effect: {effect}")


def _validate_request_scope(
    spec: CapabilitySpec,
    request: Any,
    *,
    resolved_roots: tuple[Path, ...] | None = None,
) -> None:
    if type(request) is not dict:
        raise OcapError("SCOPE_VIOLATION", "Request must be a dict")

    effect = spec.effect

    if effect == "fs.write":
        if not spec.allowed_roots:
            raise OcapError("SCOPE_VIOLATION", "fs.write has empty allowed_roots")
        raw_path = request.get("path")
        target = _resolve_fs_real(raw_path, error_code="SCOPE_VIOLATION")
        roots = (
            list(resolved_roots)
            if resolved_roots is not None
            else [
                _resolve_fs_real(r, error_code="SCOPE_VIOLATION")
                for r in spec.allowed_roots
            ]
        )
        if not roots or not any(_is_within_root(target, root) for root in roots):
            allowed_preview = ", ".join(spec.allowed_roots[:5])
            if len(spec.allowed_roots) > 5:
                allowed_preview = f"{allowed_preview}, ..."
            msg = (
                f"Write path outside allowed_roots ({allowed_preview}): {raw_path}"
                if allowed_preview
                else f"Write path outside allowed_roots: {raw_path}"
            )
            raise OcapError("SCOPE_VIOLATION", msg)
        return

    if effect == "git.push":
        remote = _validate_git_ref_name(
            request.get("remote"), "Remote", error_code="SCOPE_VIOLATION"
        )
        if remote not in spec.allowed_remotes:
            raise OcapError("SCOPE_VIOLATION", f"Remote not allowed: {remote!r}")
        raw_branch = request.get("branch")
        if type(raw_branch) is str and raw_branch.startswith("+") and spec.forbid_force:
            raise OcapError("SCOPE_VIOLATION", "Force refspec prefix '+' forbidden")
        branch = _validate_git_ref_name(
            raw_branch, "Branch", error_code="SCOPE_VIOLATION"
        )
        if branch not in spec.allowed_branches:
            raise OcapError("SCOPE_VIOLATION", f"Branch not allowed: {branch!r}")
        if spec.forbid_force:
            if "force" in request and bool(request["force"]):
                raise OcapError("SCOPE_VIOLATION", "Force push forbidden")
        for key in ("flags", "args"):
            if key in request:
                vals = request[key]
                if not isinstance(vals, (list, tuple)):
                    raise OcapError(
                        "SCOPE_VIOLATION", f"git.push {key} must be a list"
                    )
                after_double_dash = False
                for flag in vals:
                    if type(flag) is not str or not flag:
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"git.push {key} elements must be non-empty strings",
                        )
                    if _has_surrogate(flag) or "\x00" in flag:
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"Invalid character in git.push {key}: {flag!r}",
                        )
                    if flag == "--":
                        after_double_dash = True
                        continue
                    if not after_double_dash and flag.startswith("-"):
                        if spec.forbid_force and _is_force_flag(flag):
                            raise OcapError(
                                "SCOPE_VIOLATION", f"Force flag forbidden: {flag}"
                            )
                        if _is_forbidden_git_flag(flag):
                            raise OcapError(
                                "SCOPE_VIOLATION", f"Forbidden git.push flag: {flag}"
                            )
                        continue
                    if flag.startswith("+") or ":" in flag:
                        _validate_git_refspec(flag, spec)
                        continue
                    if (
                        flag not in spec.allowed_remotes
                        and _strip_refs_heads(flag) not in spec.allowed_branches
                    ):
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"git.push {key} argument not allowed: {flag!r}",
                        )
        refspecs: list[str] = []
        if "refspec" in request:
            rs = request["refspec"]
            if type(rs) is not str or not rs:
                raise OcapError("SCOPE_VIOLATION", "git.push refspec must be a string")
            refspecs.append(rs)
        if "refspecs" in request:
            rss = request["refspecs"]
            if not isinstance(rss, (list, tuple)):
                raise OcapError("SCOPE_VIOLATION", "git.push refspecs must be a list")
            for rs in rss:
                if type(rs) is not str or not rs:
                    raise OcapError(
                        "SCOPE_VIOLATION",
                        "git.push refspecs elements must be strings",
                    )
                refspecs.append(rs)
        for rs in refspecs:
            _validate_git_refspec(rs, spec)
        return

    if effect == "http.request":
        if (
            not spec.allowed_domains
            or not spec.allowed_methods
            or not spec.allowed_path_prefixes
        ):
            raise OcapError("SCOPE_VIOLATION", "http.request allowlist is empty")
        url = request.get("url")
        method = request.get("method")
        if type(url) is not str or not url:
            raise OcapError("SCOPE_VIOLATION", "HTTP url must be a non-empty string")
        if _has_surrogate(url) or any(ord(ch) <= 0x20 or ord(ch) == 0x7F for ch in url):
            raise OcapError("SCOPE_VIOLATION", "HTTP url contains whitespace or control chars")
        if type(method) is not str or not method:
            raise OcapError("SCOPE_VIOLATION", "HTTP method must be a non-empty string")
        method_up = method.upper()
        if method_up not in spec.allowed_methods:
            raise OcapError("SCOPE_VIOLATION", f"HTTP method not allowed: {method_up}")

        try:
            parts = urllib.parse.urlsplit(url)
            _ = parts.port
        except ValueError as exc:
            raise OcapError("SCOPE_VIOLATION", f"Invalid URL: {exc}") from exc

        scheme = parts.scheme.lower()
        if scheme not in ("http", "https"):
            raise OcapError("SCOPE_VIOLATION", f"URL scheme not allowed: {scheme!r}")
        if not parts.netloc.isascii():
            raise OcapError("SCOPE_VIOLATION", "Non-ASCII URL authority rejected")
        if (
            parts.username is not None
            or parts.password is not None
            or "@" in parts.netloc
        ):
            raise OcapError("SCOPE_VIOLATION", "URL userinfo smuggling rejected")
        if "\\" in parts.netloc:
            raise OcapError("SCOPE_VIOLATION", "Backslash in URL authority rejected")
        hostname = parts.hostname
        if not hostname or not hostname.isascii():
            raise OcapError("SCOPE_VIOLATION", "URL missing or non-ASCII hostname")
        if not any(_domain_matches(hostname, pat) for pat in spec.allowed_domains):
            raise OcapError("SCOPE_VIOLATION", f"Domain not allowed: {hostname}")

        raw_path = parts.path or "/"
        checked_path = _decode_and_check_http_path(raw_path, error_code="SCOPE_VIOLATION")
        prefixes = [
            _decode_and_check_http_path(pp, error_code="SCOPE_VIOLATION")
            for pp in spec.allowed_path_prefixes
        ]
        if not any(_http_prefix_allows(checked_path, pp) for pp in prefixes):
            raise OcapError(
                "SCOPE_VIOLATION", f"URL path outside allowed prefixes: {raw_path}"
            )
        return

    if effect == "shell.exec":
        if not spec.allowed_argv_prefixes:
            raise OcapError("SCOPE_VIOLATION", "shell.exec has empty allowed_argv_prefixes")
        if request.get("shell"):
            raise OcapError("SCOPE_VIOLATION", "Shell string execution is forbidden")
        argv = request.get("argv")
        if not isinstance(argv, (list, tuple)) or not argv:
            raise OcapError(
                "SCOPE_VIOLATION", "shell.exec argv must be a non-empty list of strings"
            )
        for elem in argv:
            if type(elem) is not str or "\x00" in elem or _has_surrogate(elem):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    "shell.exec argv elements must be valid strings without NUL bytes",
                )
        if not argv[0]:
            raise OcapError("SCOPE_VIOLATION", "shell.exec argv[0] must be non-empty")
        argv_tuple = tuple(argv)
        if not any(
            len(pref) > 0
            and len(argv_tuple) >= len(pref)
            and argv_tuple[: len(pref)] == pref
            for pref in spec.allowed_argv_prefixes
        ):
            raise OcapError(
                "SCOPE_VIOLATION",
                f"argv does not match any allowed prefix: {list(argv_tuple)}",
            )
        raw_cwd = request.get("cwd")
        if raw_cwd is not None:
            if type(raw_cwd) is not str or not raw_cwd:
                raise OcapError(
                    "SCOPE_VIOLATION", "shell.exec cwd must be a non-empty string"
                )
            _validate_fs_path_syntax(raw_cwd, error_code="SCOPE_VIOLATION")
            cwd_real = _resolve_fs_real(raw_cwd, error_code="SCOPE_VIOLATION")
            if _is_sensitive_dir_path(raw_cwd) or _is_sensitive_dir_path(
                os.fspath(cwd_real)
            ):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"shell.exec cwd points to sensitive directory: {raw_cwd}",
                )
            if spec.allowed_cwd_roots is not None:
                cwd_roots = (
                    list(resolved_roots)
                    if resolved_roots is not None
                    else [
                        _resolve_fs_real(r, error_code="SCOPE_VIOLATION")
                        for r in spec.allowed_cwd_roots
                    ]
                )
                if not cwd_roots or not any(
                    _is_within_root(cwd_real, r) for r in cwd_roots
                ):
                    raise OcapError(
                        "SCOPE_VIOLATION",
                        f"shell.exec cwd outside allowed_cwd_roots: {raw_cwd}",
                    )
        elif spec.allowed_cwd_roots is not None and not spec.allowed_cwd_roots:
            raise OcapError(
                "SCOPE_VIOLATION",
                "shell.exec has empty allowed_cwd_roots (deny-all)",
            )
        return

    if effect == "msg.send":
        if not spec.allowed_recipients:
            raise OcapError("SCOPE_VIOLATION", "msg.send has empty allowed_recipients")
        recipient = request.get("recipient")
        if (
            type(recipient) is not str
            or not recipient
            or "\x00" in recipient
            or _has_surrogate(recipient)
            or recipient not in spec.allowed_recipients
        ):
            raise OcapError(
                "SCOPE_VIOLATION", f"Recipient not allowed: {recipient!r}"
            )
        if spec.allowed_subject_prefixes is not None:
            if not spec.allowed_subject_prefixes:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    "msg.send has empty allowed_subject_prefixes (deny-all)",
                )
            subject = _validate_msg_text_field(request.get("subject"), "subject")
            if not any(subject.startswith(pref) for pref in spec.allowed_subject_prefixes):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"msg.send subject outside allowed_subject_prefixes: {subject!r}",
                )
        if spec.allowed_body_sha256 is not None:
            if not spec.allowed_body_sha256:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    "msg.send has empty allowed_body_sha256 (deny-all)",
                )
            body = _validate_msg_text_field(request.get("body"), "body")
            body_digest = hashlib.sha256(body.encode("utf-8")).hexdigest()
            if body_digest not in spec.allowed_body_sha256:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"msg.send body SHA-256 not allowed: {body_digest}",
                )
        if spec.max_payload_bytes is not None:
            total_bytes = 0
            for field_name in ("subject", "body"):
                if field_name in request and request[field_name] is not None:
                    total_bytes += len(
                        _validate_msg_text_field(request[field_name], field_name).encode("utf-8")
                    )
            if "attachments" in request and request["attachments"] is not None:
                try:
                    total_bytes += len(_canonical_json_bytes(request["attachments"]))
                except (TypeError, ValueError) as exc:
                    raise OcapError(
                        "SCOPE_VIOLATION",
                        f"msg.send attachments cannot be serialized: {exc}",
                    ) from exc
            if total_bytes > spec.max_payload_bytes:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"msg.send payload size {total_bytes} exceeds max_payload_bytes {spec.max_payload_bytes}",
                )
        if spec.allowed_attachment_ids is not None:
            att_ids = _extract_msg_attachment_ids(request)
            if att_ids:
                allowed_atts = set(spec.allowed_attachment_ids)
                for att_id in att_ids:
                    if att_id not in allowed_atts:
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"msg.send attachment ID not allowed: {att_id!r}",
                        )
        if spec.allowed_bindings is not None:
            if not spec.allowed_bindings:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    "msg.send has empty allowed_bindings (deny-all)",
                )
            req_op = request.get("op", "msg.send")
            if type(req_op) is not str or not req_op or "\x00" in req_op or _has_surrogate(req_op):
                raise OcapError("SCOPE_VIOLATION", f"Invalid msg.send op: {req_op!r}")
            if "target" in request and request["target"] is not None:
                req_target = _validate_msg_text_field(request["target"], "target")
            elif "dest" in request and request["dest"] is not None:
                req_target = _validate_msg_text_field(request["dest"], "dest")
            else:
                req_target = ""
            raw_qty = request.get("qty", 1)
            if type(raw_qty) is not int or raw_qty < 0 or raw_qty > _MAX_INT64:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"msg.send qty must be a non-negative exact int, got {raw_qty!r}",
                )
            if not any(
                br == recipient and bo == req_op and bt == req_target and raw_qty <= bq
                for br, bo, bt, bq in spec.allowed_bindings
            ):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"msg.send relational binding rejected: {(recipient, req_op, req_target, raw_qty)!r}",
                )
        return

    raise OcapError("SCOPE_VIOLATION", f"Unsupported effect: {effect}")


def _normalize_admin_secret(secret: str | bytes | None) -> bytes | None:
    if secret is None:
        return None
    if type(secret) is bytes:
        if not secret:
            raise OcapError("INVALID_SIGNATURE", "admin_secret must be non-empty")
        return secret
    if type(secret) is str:
        if not secret:
            raise OcapError("INVALID_SIGNATURE", "admin_secret must be non-empty")
        try:
            return secret.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise OcapError(
                "INVALID_SIGNATURE", "admin_secret must be valid UTF-8"
            ) from exc
    raise OcapError("INVALID_SIGNATURE", "admin_secret must be a string or bytes")


def _verify_admin_secret(presented: Any, expected: bytes | None) -> bool:
    if expected is None or presented is None:
        return False
    if type(presented) is bytes:
        presented_bytes = presented
    elif type(presented) is str:
        try:
            presented_bytes = presented.encode("utf-8")
        except UnicodeEncodeError:
            return False
    else:
        return False
    if not presented_bytes:
        return False
    return hmac.compare_digest(presented_bytes, expected)


class CapBroker:
    """Thread-safe in-process capability broker."""

    def __init__(
        self,
        *,
        clock_ms: Callable[[], int] | None = None,
        admin_secret: str | bytes | None = None,
        audit_sink: Callable[[dict[str, Any]], Any] | None = None,
    ) -> None:
        self._secret = os.urandom(32)
        self._admin_secret = _normalize_admin_secret(admin_secret)
        self._clock_ms = clock_ms if clock_ms is not None else _default_clock_ms
        self._audit_sink = audit_sink
        self._lock = threading.Lock()
        self._records: dict[str, _TokenRecord] = {}
        self._audit: list[dict[str, Any]] = []

    def _now_ms(self) -> int:
        now = self._clock_ms()
        if type(now) is not int:
            raise OcapError(
                "MALFORMED_TOKEN",
                f"clock_ms must return an exact int, got {type(now).__name__}",
            )
        return now

    def _sign_token(
        self,
        *,
        token_id: str,
        parent_id: str | None,
        spec: CapabilitySpec,
        issued_at_ms: int,
        expires_at_ms: int,
    ) -> str:
        payload = {
            "v": _TOKEN_VERSION,
            "token_id": token_id,
            "parent_id": parent_id,
            "spec": spec.to_dict(),
            "issued_at_ms": issued_at_ms,
            "expires_at_ms": expires_at_ms,
        }
        payload_b64 = _b64url_encode(_canonical_json_bytes(payload))
        sig = hmac.new(
            self._secret, payload_b64.encode("ascii"), hashlib.sha256
        ).digest()
        sig_b64 = _b64url_encode(sig)
        return f"{payload_b64}.{sig_b64}"

    def _extract_token_str(self, token: CapToken | str) -> str:
        if isinstance(token, CapToken):
            token_str = token.token
        elif type(token) is str:
            token_str = token
        else:
            raise OcapError("MALFORMED_TOKEN", "Token must be a CapToken or string")
        if not token_str or len(token_str) > _MAX_TOKEN_CHARS:
            raise OcapError("MALFORMED_TOKEN", "Token length invalid")
        return token_str

    def _parse_and_verify(self, token: CapToken | str) -> tuple[str, CapabilitySpec, int, int, str | None]:
        token_str = self._extract_token_str(token)
        parts = token_str.split(".")
        if len(parts) != 2 or not parts[0] or not parts[1]:
            raise OcapError("MALFORMED_TOKEN", "Token must contain exactly one '.' separator")
        payload_b64, sig_b64 = parts

        payload_bytes = _b64url_decode(payload_b64)
        sig_bytes = _b64url_decode(sig_b64)
        if len(sig_bytes) != _SIG_BYTES_LEN:
            raise OcapError("MALFORMED_TOKEN", "Invalid signature length")

        expected_sig = hmac.new(
            self._secret, payload_b64.encode("ascii"), hashlib.sha256
        ).digest()
        if not hmac.compare_digest(sig_bytes, expected_sig):
            raise OcapError("INVALID_SIGNATURE", "Token signature verification failed")

        try:
            payload = _strict_json_loads(payload_bytes)
        except (UnicodeDecodeError, ValueError) as exc:
            raise OcapError("MALFORMED_TOKEN", f"Token payload JSON invalid: {exc}") from exc

        if type(payload) is not dict or set(payload.keys()) != _PAYLOAD_KEYS:
            raise OcapError("INVALID_SIGNATURE", "Token payload schema mismatch")
        if _canonical_json_bytes(payload) != payload_bytes:
            raise OcapError("INVALID_SIGNATURE", "Non-canonical token payload")

        if type(payload["v"]) is not int or payload["v"] != _TOKEN_VERSION:
            raise OcapError("INVALID_SIGNATURE", "Unsupported token version")
        token_id = payload["token_id"]
        parent_id = payload["parent_id"]
        issued_at_ms = payload["issued_at_ms"]
        expires_at_ms = payload["expires_at_ms"]
        if type(token_id) is not str or not token_id:
            raise OcapError("INVALID_SIGNATURE", "Invalid token_id")
        if parent_id is not None and (type(parent_id) is not str or not parent_id):
            raise OcapError("INVALID_SIGNATURE", "Invalid parent_id")
        if type(issued_at_ms) is not int or type(expires_at_ms) is not int:
            raise OcapError("INVALID_SIGNATURE", "Invalid token timestamps")
        if (
            issued_at_ms < 0
            or issued_at_ms > _MAX_INT64
            or expires_at_ms < 0
            or expires_at_ms > _MAX_INT64
        ):
            raise OcapError("INVALID_SIGNATURE", "Token timestamps out of range")
        if expires_at_ms < issued_at_ms:
            raise OcapError("INVALID_SIGNATURE", "Token expires_at_ms precedes issued_at_ms")

        spec = CapabilitySpec.from_dict(payload["spec"])
        return token_id, spec, issued_at_ms, expires_at_ms, parent_id

    def _ancestor_chain_locked(self, token_id: str) -> list[_TokenRecord]:
        chain: list[_TokenRecord] = []
        seen: set[str] = set()
        current_id: str | None = token_id
        while current_id is not None:
            if current_id in seen:
                raise OcapError("INVALID_SIGNATURE", "Cycle detected in token lineage")
            seen.add(current_id)
            rec = self._records.get(current_id)
            if rec is None:
                raise OcapError("INVALID_SIGNATURE", f"Unknown token_id: {current_id}")
            chain.append(rec)
            current_id = rec.parent_id
        return chain

    def _audit_locked(self, entry: dict[str, Any]) -> None:
        self._audit.append(entry)
        if self._audit_sink is not None:
            self._audit_sink(dict(entry))

    def mint(self, spec: CapabilitySpec) -> CapToken:
        if not isinstance(spec, CapabilitySpec):
            raise OcapError("MALFORMED_TOKEN", "spec must be a CapabilitySpec")
        resolved_roots: tuple[Path, ...] = ()
        if spec.effect == "fs.write" and spec.allowed_roots:
            resolved_roots = tuple(
                _resolve_fs_real(r, error_code="SCOPE_VIOLATION")
                for r in spec.allowed_roots
            )
        elif spec.effect == "shell.exec" and spec.allowed_cwd_roots:
            resolved_roots = tuple(
                _resolve_fs_real(r, error_code="SCOPE_VIOLATION")
                for r in spec.allowed_cwd_roots
            )
        with self._lock:
            now_ms = self._now_ms()
            expires_at_ms = now_ms + spec.ttl_seconds * 1000
            if expires_at_ms > _MAX_INT64:
                raise OcapError("MALFORMED_TOKEN", "Token expiration timestamp overflows int64")
            token_id = uuid.uuid4().hex
            token_str = self._sign_token(
                token_id=token_id,
                parent_id=None,
                spec=spec,
                issued_at_ms=now_ms,
                expires_at_ms=expires_at_ms,
            )
            self._records[token_id] = _TokenRecord(
                token_id=token_id,
                parent_id=None,
                spec=spec,
                issued_at_ms=now_ms,
                expires_at_ms=expires_at_ms,
                remaining_uses=spec.max_uses,
                remaining_budget_microusd=spec.max_cost_microusd,
                children=[],
                resolved_roots=resolved_roots,
            )
            self._audit_locked(
                {
                    "timestamp_ms": now_ms,
                    "action": "mint",
                    "status": "ok",
                    "token_id": token_id,
                    "parent_id": None,
                    "effect": spec.effect,
                    "max_uses": spec.max_uses,
                    "expires_at_ms": expires_at_ms,
                }
            )
            return CapToken(
                token=token_str,
                token_id=token_id,
                parent_id=None,
                spec=spec,
                issued_at_ms=now_ms,
                expires_at_ms=expires_at_ms,
            )

    def attenuate(
        self,
        parent_token: CapToken | str,
        narrower_spec: CapabilitySpec,
    ) -> CapToken:
        if not isinstance(narrower_spec, CapabilitySpec):
            raise OcapError("MALFORMED_TOKEN", "narrower_spec must be a CapabilitySpec")

        with self._lock:
            now_ms = self._now_ms()
            parent_id: str | None = None
            try:
                parent_id, _parsed_spec, _issued, _expires, _pid = (
                    self._parse_and_verify(parent_token)
                )
                chain = self._ancestor_chain_locked(parent_id)
                parent_rec = chain[0]

                if any(rec.revoked for rec in chain):
                    raise OcapError("REVOKED", "Parent token or ancestor is revoked")
                if any(now_ms >= rec.expires_at_ms for rec in chain):
                    raise OcapError("EXPIRED", "Parent token or ancestor is expired")
                effective_uses = min(rec.remaining_uses for rec in chain)
                if effective_uses < 1:
                    raise OcapError("EXHAUSTED", "Parent token has no remaining uses")

                child_resolved_roots = _check_attenuation_scope(
                    parent_rec.spec,
                    narrower_spec,
                    parent_resolved_roots=parent_rec.resolved_roots,
                )
                for anc in chain[1:]:
                    _check_attenuation_scope(
                        anc.spec,
                        narrower_spec,
                        parent_resolved_roots=anc.resolved_roots,
                    )

                if narrower_spec.max_uses > effective_uses:
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        f"max_uses {narrower_spec.max_uses} exceeds parent remaining {effective_uses}",
                    )

                effective_expires = min(rec.expires_at_ms for rec in chain)
                child_expires_at_ms = now_ms + narrower_spec.ttl_seconds * 1000
                if child_expires_at_ms > _MAX_INT64 or child_expires_at_ms > effective_expires:
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        "Cannot extend TTL beyond parent expiration",
                    )

                budgets = [
                    rec.remaining_budget_microusd
                    for rec in chain
                    if rec.remaining_budget_microusd is not None
                ]
                if budgets:
                    effective_budget = min(budgets)
                    if narrower_spec.max_cost_microusd is None:
                        raise OcapError(
                            "ATTENUATION_VIOLATION",
                            "Cannot remove max_cost_microusd cap set by parent",
                        )
                    if narrower_spec.max_cost_microusd > effective_budget:
                        raise OcapError(
                            "ATTENUATION_VIOLATION",
                            f"Budget {narrower_spec.max_cost_microusd} exceeds parent remaining {effective_budget}",
                        )

                if (
                    any(rec.spec.require_human_confirm for rec in chain)
                    and not narrower_spec.require_human_confirm
                ):
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        "Cannot drop require_human_confirm set by parent",
                    )
                if (
                    any(rec.spec.require_confirm_for_untrusted_text for rec in chain)
                    and not narrower_spec.require_confirm_for_untrusted_text
                ):
                    raise OcapError(
                        "ATTENUATION_VIOLATION",
                        "Cannot drop require_confirm_for_untrusted_text set by parent",
                    )

                child_id = uuid.uuid4().hex
                token_str = self._sign_token(
                    token_id=child_id,
                    parent_id=parent_id,
                    spec=narrower_spec,
                    issued_at_ms=now_ms,
                    expires_at_ms=child_expires_at_ms,
                )
                self._records[child_id] = _TokenRecord(
                    token_id=child_id,
                    parent_id=parent_id,
                    spec=narrower_spec,
                    issued_at_ms=now_ms,
                    expires_at_ms=child_expires_at_ms,
                    remaining_uses=narrower_spec.max_uses,
                    remaining_budget_microusd=narrower_spec.max_cost_microusd,
                    children=[],
                    resolved_roots=child_resolved_roots,
                )
                parent_rec.children.append(child_id)
                self._audit_locked(
                    {
                        "timestamp_ms": now_ms,
                        "action": "attenuate",
                        "status": "ok",
                        "token_id": child_id,
                        "parent_id": parent_id,
                        "effect": narrower_spec.effect,
                        "max_uses": narrower_spec.max_uses,
                        "expires_at_ms": child_expires_at_ms,
                    }
                )
                return CapToken(
                    token=token_str,
                    token_id=child_id,
                    parent_id=parent_id,
                    spec=narrower_spec,
                    issued_at_ms=now_ms,
                    expires_at_ms=child_expires_at_ms,
                )
            except OcapError as exc:
                self._audit_locked(
                    {
                        "timestamp_ms": now_ms,
                        "action": "attenuate",
                        "status": "denied",
                        "token_id": parent_id,
                        "effect": narrower_spec.effect,
                        "error_code": exc.code,
                        "reason": exc.message,
                    }
                )
                raise

    def invoke(
        self,
        token: CapToken | str,
        request: dict[str, Any],
        *,
        executor: Callable[..., Any] | None = None,
        cost_microusd: int = 0,
        human_confirmed: bool = False,
    ) -> dict[str, Any]:
        token_id: str | None = None
        effect: str | None = None

        with self._lock:
            now_ms = self._now_ms()
            try:
                if type(cost_microusd) is not int or cost_microusd < 0 or cost_microusd > _MAX_INT64:
                    raise OcapError(
                        "BUDGET_EXCEEDED",
                        "cost_microusd must be a non-negative exact int within int64 range",
                    )
                if type(human_confirmed) is not bool:
                    raise OcapError(
                        "CONFIRMATION_REQUIRED",
                        "human_confirmed must be a bool",
                    )

                token_id, _parsed_spec, _issued, _expires, _pid = (
                    self._parse_and_verify(token)
                )
                chain = self._ancestor_chain_locked(token_id)
                leaf = chain[0]
                effect = leaf.spec.effect

                if any(rec.revoked for rec in chain):
                    raise OcapError("REVOKED", "Token or ancestor has been revoked")
                if any(now_ms >= rec.expires_at_ms for rec in chain):
                    raise OcapError("EXPIRED", "Token or ancestor has expired")
                if (
                    any(rec.spec.require_human_confirm for rec in chain)
                    and not human_confirmed
                ):
                    raise OcapError(
                        "CONFIRMATION_REQUIRED",
                        "Human confirmation required to invoke this capability",
                    )
                if (
                    any(rec.spec.require_confirm_for_untrusted_text for rec in chain)
                    and _request_has_untrusted_text(request)
                    and not human_confirmed
                ):
                    raise OcapError(
                        "CONFIRMATION_REQUIRED",
                        "Human confirmation required for untrusted free text in effect arguments",
                    )

                for rec in chain:
                    _validate_request_scope(
                        rec.spec,
                        request,
                        resolved_roots=rec.resolved_roots,
                    )
                try:
                    request_copy = copy.deepcopy(request)
                except RecursionError as exc:
                    raise OcapError(
                        "SCOPE_VIOLATION", "Request nesting too deep"
                    ) from exc

                if any(rec.remaining_uses < 1 for rec in chain):
                    raise OcapError("EXHAUSTED", "Capability uses exhausted")

                for rec in chain:
                    if (
                        rec.remaining_budget_microusd is not None
                        and cost_microusd > rec.remaining_budget_microusd
                    ):
                        raise OcapError(
                            "BUDGET_EXCEEDED",
                            f"Cost {cost_microusd} exceeds remaining budget {rec.remaining_budget_microusd}",
                        )

                # Atomic consumption across leaf and every ancestor.
                for rec in chain:
                    rec.remaining_uses -= 1
                    if rec.remaining_budget_microusd is not None:
                        rec.remaining_budget_microusd -= cost_microusd

                rem_uses = min(rec.remaining_uses for rec in chain)
                budgets = [
                    rec.remaining_budget_microusd
                    for rec in chain
                    if rec.remaining_budget_microusd is not None
                ]
                rem_budget = min(budgets) if budgets else None
            except OcapError as exc:
                self._audit_locked(
                    {
                        "timestamp_ms": now_ms,
                        "action": "invoke",
                        "status": "denied",
                        "token_id": token_id,
                        "effect": effect,
                        "cost_microusd": cost_microusd if type(cost_microusd) is int else None,
                        "error_code": exc.code,
                        "reason": exc.message,
                    }
                )
                raise

        # Run executor outside the lock; keep consumed use even on exception.
        if executor is not None:
            try:
                if _executor_accepts_spec(executor):
                    result = executor(effect, request_copy, spec=leaf.spec)
                else:
                    result = executor(effect, request_copy)
            except Exception as exc:
                with self._lock:
                    self._audit_locked(
                        {
                            "timestamp_ms": self._now_ms(),
                            "action": "invoke",
                            "status": "error",
                            "token_id": token_id,
                            "effect": effect,
                            "cost_microusd": cost_microusd,
                            "error_code": type(exc).__name__,
                            "reason": str(exc),
                        }
                    )
                raise
        else:
            result = None

        with self._lock:
            done_ms = self._now_ms()
            self._audit_locked(
                {
                    "timestamp_ms": done_ms,
                    "action": "invoke",
                    "status": "ok",
                    "token_id": token_id,
                    "effect": effect,
                    "cost_microusd": cost_microusd,
                    "remaining_uses": rem_uses,
                    "remaining_budget_microusd": rem_budget,
                }
            )

        return {
            "ok": True,
            "token_id": token_id,
            "effect": effect,
            "result": result,
            "remaining_uses": rem_uses,
            "remaining_budget_microusd": rem_budget,
            "cost_microusd": cost_microusd,
            "timestamp_ms": done_ms,
        }

    def _authorize_control_locked(
        self,
        target_token_id: Any,
        *,
        action: str,
        caller_token: CapToken | str | None = None,
        admin_secret: Any = None,
        expected_admin_secret: bytes | None = None,
    ) -> tuple[str, str | None]:
        """Authorize a revoke or remaining request against lineage or admin_secret."""
        if type(target_token_id) is not str or not target_token_id:
            raise OcapError("INVALID_SIGNATURE", "token_id must be a non-empty string")

        has_admin = admin_secret is not None
        has_caller = caller_token is not None

        if not has_admin and not has_caller:
            raise OcapError(
                "INVALID_SIGNATURE",
                f"{action} requires a verified caller_token or admin_secret",
            )

        if has_admin:
            secret_expected = (
                expected_admin_secret
                if expected_admin_secret is not None
                else self._admin_secret
            )
            if not _verify_admin_secret(admin_secret, secret_expected):
                raise OcapError(
                    "INVALID_SIGNATURE", "Invalid or unconfigured admin_secret"
                )
            return "admin", None

        # caller_token path: must verify HMAC and exist in broker lineage.
        caller_id, _spec, _issued, _expires, _pid = self._parse_and_verify(
            caller_token  # type: ignore[arg-type]
        )
        self._ancestor_chain_locked(caller_id)

        if caller_id == target_token_id:
            return "self", caller_id

        # Non-admin callers may not probe existence of unrelated token IDs.
        if target_token_id not in self._records:
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Caller token is not authorized to {action} target token",
            )
        target_chain = self._ancestor_chain_locked(target_token_id)
        if any(rec.token_id == caller_id for rec in target_chain[1:]):
            return "ancestor", caller_id

        raise OcapError(
            "SCOPE_VIOLATION",
            f"Caller token is not authorized to {action} target token (must be self or strict ancestor)",
        )

    def _revoke_locked(
        self,
        token_id: str,
        *,
        now_ms: int,
        auth_mode: str | None = None,
        caller_id: str | None = None,
    ) -> list[str]:
        if token_id not in self._records:
            return []
        queue = collections.deque([token_id])
        visited: set[str] = set()
        revoked_ids: list[str] = []
        while queue:
            current = queue.popleft()
            if current in visited:
                continue
            visited.add(current)
            rec = self._records.get(current)
            if rec is None:
                continue
            if not rec.revoked:
                rec.revoked = True
                rec.revoked_at_ms = now_ms
                revoked_ids.append(current)
            queue.extend(rec.children)
        audit_entry: dict[str, Any] = {
            "timestamp_ms": now_ms,
            "action": "revoke",
            "status": "ok",
            "token_id": token_id,
            "revoked_ids": list(revoked_ids),
        }
        if auth_mode is not None:
            audit_entry["auth_mode"] = auth_mode
        if caller_id is not None:
            audit_entry["caller_token_id"] = caller_id
        self._audit_locked(audit_entry)
        return revoked_ids

    def _remaining_locked(self, token_id: str, *, now_ms: int) -> dict[str, Any]:
        chain = self._ancestor_chain_locked(token_id)
        leaf = chain[0]
        effective_uses = min(rec.remaining_uses for rec in chain)
        budgets = [
            rec.remaining_budget_microusd
            for rec in chain
            if rec.remaining_budget_microusd is not None
        ]
        effective_budget = min(budgets) if budgets else None
        effective_expires = min(rec.expires_at_ms for rec in chain)
        is_revoked = any(rec.revoked for rec in chain)
        require_confirm = any(rec.spec.require_human_confirm for rec in chain)
        return {
            "token_id": leaf.token_id,
            "effect": leaf.spec.effect,
            "remaining_uses": effective_uses,
            "own_remaining_uses": leaf.remaining_uses,
            "remaining_budget_microusd": effective_budget,
            "own_remaining_budget_microusd": leaf.remaining_budget_microusd,
            "expires_at_ms": effective_expires,
            "revoked": is_revoked,
            "expired": now_ms >= effective_expires,
            "require_human_confirm": require_confirm,
        }

    def revoke(self, token_id: str) -> list[str]:
        if type(token_id) is not str or not token_id:
            return []
        with self._lock:
            now_ms = self._now_ms()
            return self._revoke_locked(token_id, now_ms=now_ms)

    def revoke_authorized(
        self,
        token_id: str,
        *,
        caller_token: CapToken | str | None = None,
        admin_secret: Any = None,
        _expected_admin_secret: bytes | None = None,
    ) -> list[str]:
        """Revoke token_id and descendants only if caller is self, ancestor, or admin."""
        with self._lock:
            now_ms = self._now_ms()
            try:
                auth_mode, caller_id = self._authorize_control_locked(
                    token_id,
                    action="revoke",
                    caller_token=caller_token,
                    admin_secret=admin_secret,
                    expected_admin_secret=_expected_admin_secret,
                )
            except OcapError as exc:
                self._audit_locked(
                    {
                        "timestamp_ms": now_ms,
                        "action": "revoke",
                        "status": "denied",
                        "token_id": token_id if type(token_id) is str else None,
                        "error_code": exc.code,
                        "reason": exc.message,
                    }
                )
                raise
            return self._revoke_locked(
                token_id,
                now_ms=now_ms,
                auth_mode=auth_mode,
                caller_id=caller_id,
            )

    def revoke_all(self) -> int:
        with self._lock:
            now_ms = self._now_ms()
            count = 0
            for rec in self._records.values():
                if not rec.revoked:
                    rec.revoked = True
                    rec.revoked_at_ms = now_ms
                    count += 1
            self._audit_locked(
                {
                    "timestamp_ms": now_ms,
                    "action": "revoke_all",
                    "status": "ok",
                    "revoked_count": count,
                }
            )
            return count

    def remaining(self, token_id: str) -> dict[str, Any]:
        if type(token_id) is not str or not token_id:
            raise OcapError("INVALID_SIGNATURE", "token_id must be a non-empty string")
        with self._lock:
            now_ms = self._now_ms()
            return self._remaining_locked(token_id, now_ms=now_ms)

    def remaining_authorized(
        self,
        token_id: str,
        *,
        caller_token: CapToken | str | None = None,
        admin_secret: Any = None,
        _expected_admin_secret: bytes | None = None,
    ) -> dict[str, Any]:
        """Inspect remaining state only if caller is self, ancestor, or admin."""
        with self._lock:
            now_ms = self._now_ms()
            try:
                self._authorize_control_locked(
                    token_id,
                    action="remaining",
                    caller_token=caller_token,
                    admin_secret=admin_secret,
                    expected_admin_secret=_expected_admin_secret,
                )
            except OcapError as exc:
                self._audit_locked(
                    {
                        "timestamp_ms": now_ms,
                        "action": "remaining",
                        "status": "denied",
                        "token_id": token_id if type(token_id) is str else None,
                        "error_code": exc.code,
                        "reason": exc.message,
                    }
                )
                raise
            return self._remaining_locked(token_id, now_ms=now_ms)

    def audit_log(self) -> list[dict[str, Any]]:
        with self._lock:
            return copy.deepcopy(self._audit)


def _recv_line(
    conn: socket.socket,
    max_line_bytes: int,
    *,
    pending: bytearray | None = None,
    timeout_seconds: int = _DEFAULT_CLIENT_TIMEOUT_SECONDS,
) -> bytes | None:
    """Read a single newline-terminated line with strict size and wall-clock bounds."""
    buf = pending if pending is not None else bytearray()
    deadline = time.monotonic() + timeout_seconds
    while True:
        nl = buf.find(b"\n")
        if nl != -1:
            if nl > max_line_bytes:
                del buf[: nl + 1]
                raise OcapError(
                    "MALFORMED_TOKEN", "Request line exceeds maximum allowed size"
                )
            line = bytes(buf[:nl])
            del buf[: nl + 1]
            return line
        if len(buf) > max_line_bytes:
            buf.clear()
            raise OcapError(
                "MALFORMED_TOKEN", "Request line exceeds maximum allowed size"
            )
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise socket.timeout("Timed out reading line")
        conn.settimeout(remaining)
        to_read = min(_RECV_CHUNK_BYTES, max_line_bytes + 1 - len(buf))
        chunk = conn.recv(to_read)
        if not chunk:
            if not buf:
                return None
            line = bytes(buf)
            buf.clear()
            return line
        buf.extend(chunk)


def _send_json_line(conn: socket.socket, payload: dict[str, Any]) -> None:
    data = _canonical_json_bytes(payload) + b"\n"
    conn.sendall(data)


def _unlink_if_socket(path: Path) -> None:
    try:
        mode = os.lstat(path).st_mode
    except FileNotFoundError:
        return
    if stat.S_ISSOCK(mode):
        path.unlink()
    else:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Socket path exists and is not a socket: {path}",
        )


class CapServer:
    """Local Unix-domain-socket JSON-line server exposing a CapBroker.

    Only invoke, attenuate, revoke, and remaining are exposed. Root token
    minting stays broker-side only.
    """

    def __init__(
        self,
        broker: CapBroker,
        socket_path: str | os.PathLike[str],
        *,
        executor: Callable[..., Any] | None = None,
        max_line_bytes: int = _DEFAULT_MAX_LINE_BYTES,
        allow_client_confirm: bool = False,
        admin_secret: str | bytes | None = None,
    ) -> None:
        self._broker = broker
        self._socket_path = Path(socket_path)
        self._executor = executor
        self._max_line_bytes = _require_exact_int(
            max_line_bytes, "max_line_bytes", min_value=64
        )
        self._allow_client_confirm = _require_bool(
            allow_client_confirm, "allow_client_confirm"
        )
        self._admin_secret = _normalize_admin_secret(admin_secret)
        self._sock: socket.socket | None = None
        self._stop_event = threading.Event()
        self._accept_thread: threading.Thread | None = None
        self._worker_lock = threading.Lock()
        self._workers: list[threading.Thread] = []
        self._active_conns: set[socket.socket] = set()
        self._conn_slots = threading.BoundedSemaphore(_MAX_CONCURRENT_CONNS)

    @property
    def socket_path(self) -> Path:
        return self._socket_path

    def start(self) -> None:
        if self._sock is not None:
            return
        raw_path = os.fsencode(self._socket_path)
        if len(raw_path) >= _UNIX_PATH_MAX_BYTES:
            raise OcapError(
                "MALFORMED_TOKEN",
                f"Unix socket path too long ({len(raw_path)} bytes >= {_UNIX_PATH_MAX_BYTES})",
            )
        _unlink_if_socket(self._socket_path)

        srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        created = False
        try:
            with _UMASK_LOCK:
                old_umask = os.umask(0o177)
                try:
                    srv.bind(str(self._socket_path))
                    created = True
                finally:
                    os.umask(old_umask)
            os.chmod(self._socket_path, 0o600)
            srv.listen(32)
            srv.settimeout(1)
        except Exception:
            srv.close()
            if created:
                try:
                    _unlink_if_socket(self._socket_path)
                except (OSError, OcapError):
                    pass
            raise

        self._stop_event.clear()
        self._sock = srv
        self._accept_thread = threading.Thread(
            target=self._accept_loop, name="ocap-server-accept", daemon=True
        )
        self._accept_thread.start()

    def stop(self) -> None:
        self._stop_event.set()
        srv = self._sock
        self._sock = None
        if srv is not None:
            try:
                srv.close()
            except OSError:
                pass
        with self._worker_lock:
            conns = list(self._active_conns)
            workers = list(self._workers)
            self._workers.clear()
        for conn in conns:
            try:
                conn.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
            try:
                conn.close()
            except OSError:
                pass
        if self._accept_thread is not None:
            self._accept_thread.join(timeout=5)
            self._accept_thread = None
        join_deadline = time.monotonic() + 5
        for t in workers:
            rem = join_deadline - time.monotonic()
            if rem <= 0:
                break
            t.join(timeout=rem)
        try:
            _unlink_if_socket(self._socket_path)
        except (OSError, OcapError):
            pass

    def __enter__(self) -> CapServer:
        self.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.stop()

    def _accept_loop(self) -> None:
        while not self._stop_event.is_set():
            srv = self._sock
            if srv is None:
                break
            try:
                conn, _ = srv.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            if not self._conn_slots.acquire(blocking=False):
                try:
                    conn.settimeout(1)
                    _send_json_line(
                        conn,
                        {
                            "ok": False,
                            "error": {
                                "code": "SCOPE_VIOLATION",
                                "message": "Broker connection limit reached",
                            },
                        },
                    )
                except OSError:
                    pass
                finally:
                    try:
                        conn.close()
                    except OSError:
                        pass
                continue
            worker = threading.Thread(
                target=self._handle_conn, args=(conn,), daemon=True
            )
            with self._worker_lock:
                self._workers = [t for t in self._workers if t.is_alive()]
                self._workers.append(worker)
                self._active_conns.add(conn)
            try:
                worker.start()
            except RuntimeError:
                with self._worker_lock:
                    self._active_conns.discard(conn)
                self._conn_slots.release()
                try:
                    conn.close()
                except OSError:
                    pass

    def _handle_conn(self, conn: socket.socket) -> None:
        conn.settimeout(_DEFAULT_CLIENT_TIMEOUT_SECONDS)
        pending = bytearray()
        try:
            while not self._stop_event.is_set():
                try:
                    raw = _recv_line(
                        conn,
                        self._max_line_bytes,
                        pending=pending,
                        timeout_seconds=_DEFAULT_CLIENT_TIMEOUT_SECONDS,
                    )
                except OcapError as exc:
                    _send_json_line(
                        conn,
                        {
                            "ok": False,
                            "error": {"code": exc.code, "message": exc.message},
                        },
                    )
                    try:
                        conn.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass
                    break
                if raw is None:
                    break
                conn.settimeout(_DEFAULT_CLIENT_TIMEOUT_SECONDS)
                response = self._dispatch_raw(raw)
                _send_json_line(conn, response)
        except OSError:
            pass
        finally:
            with self._worker_lock:
                self._active_conns.discard(conn)
            try:
                conn.close()
            except OSError:
                pass
            self._conn_slots.release()

    def _dispatch_raw(self, raw: bytes) -> dict[str, Any]:
        try:
            msg = _strict_json_loads(raw)
        except (UnicodeDecodeError, ValueError) as exc:
            return {
                "ok": False,
                "error": {"code": "MALFORMED_TOKEN", "message": f"Invalid JSON: {exc}"},
            }
        if type(msg) is not dict:
            return {
                "ok": False,
                "error": {"code": "MALFORMED_TOKEN", "message": "Request must be a JSON object"},
            }
        op = msg.get("op")
        try:
            if op == "invoke":
                token = msg.get("token")
                request = msg.get("request")
                cost_microusd = msg.get("cost_microusd", 0)
                admin_secret = msg.get("admin_secret")
                admin_confirmed = False
                if admin_secret is not None:
                    if not _verify_admin_secret(admin_secret, self._admin_secret):
                        with self._broker._lock:
                            now_ms = self._broker._now_ms()
                            self._broker._audit_locked(
                                {
                                    "timestamp_ms": now_ms,
                                    "action": "invoke",
                                    "status": "denied",
                                    "error_code": "INVALID_SIGNATURE",
                                    "reason": "Invalid or unconfigured admin_secret for invoke confirmation",
                                }
                            )
                        raise OcapError(
                            "INVALID_SIGNATURE",
                            "Invalid or unconfigured admin_secret for invoke confirmation",
                        )
                    admin_confirmed = True
                human_confirmed = (
                    msg.get("human_confirmed") is True
                    and (self._allow_client_confirm or admin_confirmed)
                )
                out = self._broker.invoke(
                    token,
                    request,
                    executor=self._executor,
                    cost_microusd=cost_microusd,
                    human_confirmed=human_confirmed,
                )
                return out

            if op == "attenuate":
                parent_token = msg.get("parent_token")
                spec_dict = msg.get("spec")
                child_spec = CapabilitySpec.from_dict(spec_dict)
                child = self._broker.attenuate(parent_token, child_spec)
                return {"ok": True, "token": child.to_dict()}

            if op == "revoke":
                token_id = msg.get("token_id")
                if "token" in msg and "caller_token" in msg:
                    raise OcapError(
                        "MALFORMED_TOKEN",
                        "Specify at most one of 'token' or 'caller_token'",
                    )
                caller_token = (
                    msg.get("caller_token")
                    if "caller_token" in msg
                    else msg.get("token")
                )
                admin_secret = msg.get("admin_secret")
                revoked = self._broker.revoke_authorized(
                    token_id,
                    caller_token=caller_token,
                    admin_secret=admin_secret,
                    _expected_admin_secret=self._admin_secret,
                )
                return {"ok": True, "revoked": revoked}

            if op == "remaining":
                token_id = msg.get("token_id")
                if "token" in msg and "caller_token" in msg:
                    raise OcapError(
                        "MALFORMED_TOKEN",
                        "Specify at most one of 'token' or 'caller_token'",
                    )
                caller_token = (
                    msg.get("caller_token")
                    if "caller_token" in msg
                    else msg.get("token")
                )
                admin_secret = msg.get("admin_secret")
                info = self._broker.remaining_authorized(
                    token_id,
                    caller_token=caller_token,
                    admin_secret=admin_secret,
                    _expected_admin_secret=self._admin_secret,
                )
                return {"ok": True, "remaining": info}

            return {
                "ok": False,
                "error": {
                    "code": "SCOPE_VIOLATION",
                    "message": f"Operation not permitted on broker socket: {op!r}",
                },
            }
        except OcapError as exc:
            return {
                "ok": False,
                "error": {"code": exc.code, "message": exc.message},
            }
        except Exception:
            return {
                "ok": False,
                "error": {
                    "code": "SCOPE_VIOLATION",
                    "message": "Broker execution failed",
                },
            }


class CapClient:
    """Client for a local Unix-domain-socket CapServer."""

    def __init__(
        self,
        socket_path: str | os.PathLike[str],
        *,
        max_line_bytes: int = _DEFAULT_MAX_LINE_BYTES,
        timeout_seconds: int = _DEFAULT_CLIENT_TIMEOUT_SECONDS,
    ) -> None:
        self._socket_path = Path(socket_path)
        self._max_line_bytes = _require_exact_int(
            max_line_bytes, "max_line_bytes", min_value=64
        )
        self._timeout_seconds = _require_exact_int(
            timeout_seconds, "timeout_seconds", min_value=1
        )

    def _call(self, payload: dict[str, Any]) -> dict[str, Any]:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self._timeout_seconds)
        try:
            sock.connect(str(self._socket_path))
            _send_json_line(sock, payload)
            raw = _recv_line(
                sock,
                self._max_line_bytes,
                timeout_seconds=self._timeout_seconds,
            )
        finally:
            try:
                sock.close()
            except OSError:
                pass
        if raw is None:
            raise OcapError("MALFORMED_TOKEN", "Broker closed connection without response")
        try:
            resp = _strict_json_loads(raw)
        except (UnicodeDecodeError, ValueError) as exc:
            raise OcapError("MALFORMED_TOKEN", f"Invalid broker response JSON: {exc}") from exc
        if type(resp) is not dict:
            raise OcapError("MALFORMED_TOKEN", "Broker response must be a JSON object")
        if not resp.get("ok"):
            err = resp.get("error")
            if type(err) is dict and type(err.get("code")) is str:
                raise OcapError(err["code"], str(err.get("message", "")))
            raise OcapError("SCOPE_VIOLATION", "Broker rejected request")
        return resp

    def invoke(
        self,
        token: CapToken | str,
        request: dict[str, Any],
        *,
        cost_microusd: int = 0,
        human_confirmed: bool = False,
        admin_secret: str | None = None,
    ) -> dict[str, Any]:
        token_str = token.token if isinstance(token, CapToken) else token
        payload: dict[str, Any] = {
            "op": "invoke",
            "token": token_str,
            "request": request,
            "cost_microusd": cost_microusd,
            "human_confirmed": human_confirmed,
        }
        if admin_secret is not None:
            payload["admin_secret"] = admin_secret
        return self._call(payload)

    def attenuate(
        self,
        parent_token: CapToken | str,
        narrower_spec: CapabilitySpec | dict[str, Any],
    ) -> CapToken:
        parent_str = (
            parent_token.token if isinstance(parent_token, CapToken) else parent_token
        )
        spec_dict = (
            narrower_spec.to_dict()
            if isinstance(narrower_spec, CapabilitySpec)
            else narrower_spec
        )
        resp = self._call(
            {
                "op": "attenuate",
                "parent_token": parent_str,
                "spec": spec_dict,
            }
        )
        tok = resp.get("token")
        if type(tok) is not dict:
            raise OcapError("MALFORMED_TOKEN", "Broker attenuate response missing token")
        try:
            token_str = tok["token"]
            token_id = tok["token_id"]
            parent_id = tok["parent_id"]
            spec_raw = tok["spec"]
            issued_at_ms = tok["issued_at_ms"]
            expires_at_ms = tok["expires_at_ms"]
        except KeyError as exc:
            raise OcapError("MALFORMED_TOKEN", f"Broker token missing field: {exc}") from exc
        if (
            type(token_str) is not str
            or type(token_id) is not str
            or (parent_id is not None and type(parent_id) is not str)
            or type(issued_at_ms) is not int
            or type(expires_at_ms) is not int
        ):
            raise OcapError("MALFORMED_TOKEN", "Broker token field type mismatch")
        return CapToken(
            token=token_str,
            token_id=token_id,
            parent_id=parent_id,
            spec=CapabilitySpec.from_dict(spec_raw),
            issued_at_ms=issued_at_ms,
            expires_at_ms=expires_at_ms,
        )

    def revoke(
        self,
        token_id: str,
        *,
        token: CapToken | str | None = None,
        admin_secret: str | None = None,
    ) -> list[str]:
        payload: dict[str, Any] = {"op": "revoke", "token_id": token_id}
        if token is not None:
            payload["token"] = token.token if isinstance(token, CapToken) else token
        if admin_secret is not None:
            payload["admin_secret"] = admin_secret
        resp = self._call(payload)
        return list(resp["revoked"])

    def remaining(
        self,
        token_id: str,
        *,
        token: CapToken | str | None = None,
        admin_secret: str | None = None,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {"op": "remaining", "token_id": token_id}
        if token is not None:
            payload["token"] = token.token if isinstance(token, CapToken) else token
        if admin_secret is not None:
            payload["admin_secret"] = admin_secret
        resp = self._call(payload)
        return dict(resp["remaining"])

    def __enter__(self) -> CapClient:
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        return None
