"""Real fail-closed, zero-dependency local executors and audit ledger.

Matches ``CapServer(..., executor=...)``'s
``Callable[[str, dict[str, Any]], Any]`` contract.

Executors provided:
- ``execute_fs_write``: atomic ``dir_fd`` + ``O_NOFOLLOW`` + ``os.replace``
  write strictly confined to ``spec_roots``, refusing symlinks, traversal,
  and case-insensitive sensitive paths (for APFS), with exact integer byte caps.
- ``execute_shell_exec``: strict ``argv`` execution (``shell=False``) with exact
  integer timeout and capture caps, optionally wrapped with macOS Seatbelt via
  ``agent_guard.tx.run_sandboxed_command``.
- ``execute_git_push``: strict remote/branch/flag/refspec validation blocking
  force pushes, ``+`` refspecs, ``--mirror``, ``--delete``, and ``:`` deletion
  refspecs; defaults to ``dry_run=True`` unless ``live=True`` is explicitly set.
- ``AuditLedger`` / ``verify_audit_log``: append-only ``0600`` SHA-256
  hash-chained canonical JSONL audit log with secret/token redaction and tamper
  detection.
- ``build_safe_executor``: factory returning a fail-closed safe-local executor
  callable.
"""

from __future__ import annotations

import base64
import binascii
import errno
import fcntl
import hashlib
import os
import re
import secrets
import select
import signal
import stat
import subprocess
import sys
import threading
import time
import unicodedata
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

from .ocap import (
    CapabilitySpec,
    OcapError,
    _canonical_json_bytes,
    _has_dotdot_segment,
    _has_surrogate,
    _is_within_root,
    _require_bool,
    _require_exact_int,
    _resolve_fs_real,
    _strict_json_loads,
    _validate_fs_path_syntax,
)
from .tx import (
    MAX_CAPTURE_BYTES as _TX_MAX_CAPTURE_BYTES,
    SandboxPolicy,
    TxError,
    _is_sensitive_env_key,
    run_sandboxed_command,
)

DEFAULT_MAX_WRITE_BYTES = 1 * 1024 * 1024
DEFAULT_TIMEOUT_MS = 30_000
MAX_TIMEOUT_MS = 120_000
DEFAULT_MAX_CAPTURE_BYTES = 1 * 1024 * 1024
GENESIS_HASH = "0" * 64

VALID_EXECUTOR_MODES: frozenset[str] = frozenset({"none", "safe-local"})
SUPPORTED_SAFE_EFFECTS: frozenset[str] = frozenset({"fs.write", "shell.exec", "git.push"})

_POLL_SLICE_MS = 50
_EXIT_DRAIN_MS = 20
_REAP_WAIT_SECONDS = 2
_READ_CHUNK_BYTES = 65_536
_MAX_READ_CHUNKS_PER_TICK = 16
_MAX_FS_MODE = 0o777
_MAX_AUDIT_READ_BYTES = 64 * 1024 * 1024
_UMASK_LOCK = threading.Lock()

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

_SYSTEM_WRITE_DENY_PREFIXES: tuple[tuple[str, ...], ...] = (
    ("etc",),
    ("private", "etc"),
    ("usr",),
    ("bin",),
    ("sbin",),
    ("lib",),
    ("system",),
    ("library",),
    ("dev",),
    ("var", "root"),
    ("private", "var", "root"),
    ("boot",),
    ("proc",),
    ("sys",),
)

_DARWIN_SYSTEM_SYMLINK_PREFIXES: tuple[tuple[str, str], ...] = (
    ("/var/", "/private/var/"),
    ("/tmp/", "/private/tmp/"),
    ("/etc/", "/private/etc/"),
)

_DANGEROUS_ENV_KEYS: frozenset[str] = frozenset(
    {
        "IFS",
        "BASH_ENV",
        "ENV",
        "CDPATH",
        "HOME",
        "TMPDIR",
        "TEMP",
        "TMP",
        "XDG_CONFIG_HOME",
        "PATH",
        "SHELL",
        "GIT_SSH_COMMAND",
        "GIT_SSH",
        "GIT_EXEC_PATH",
        "GIT_EXTERNAL_DIFF",
        "GIT_PAGER",
        "GIT_ASKPASS",
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_TEMPLATE_DIR",
        "GIT_INDEX_FILE",
        "GIT_PROXY_COMMAND",
        "GIT_HTTP_PROXY_AUTHMETHOD",
        "GIT_CEILING_DIRECTORIES",
        "GIT_DISCOVERY_ACROSS_FILESYSTEM",
        "GIT_SEQUENCE_EDITOR",
        "GIT_EDITOR",
        "GIT_ATTR_SYSTEM",
        "GIT_ATTR_GLOBAL",
        "SSH_ASKPASS",
        "PAGER",
        "EDITOR",
        "VISUAL",
        "PYTHONPATH",
        "PYTHONHOME",
        "PYTHONINSPECT",
        "PYTHONUSERBASE",
        "PYTHONEXECUTABLE",
        "PYTHONBREAKPOINT",
        "RUBYOPT",
        "RUBYLIB",
        "NODE_OPTIONS",
        "NODE_PATH",
        "PERL5OPT",
        "PERL5LIB",
        "LD_LIBRARY_PATH",
        "GCONV_PATH",
        "LOCPATH",
        "NLSPATH",
        "HOSTALIASES",
    }
)
_DANGEROUS_ENV_PREFIXES: tuple[str, ...] = (
    "GIT_CONFIG_",
    "DYLD_",
    "LD_",
    "BASH_FUNC_",
)

_FORBIDDEN_SHELL_KEYS: frozenset[str] = frozenset({"command", "cmd", "script"})
_ALLOWED_SHELL_KEYS: frozenset[str] = frozenset(
    {"argv", "shell", "cwd", "timeout_ms", "max_capture_bytes", "env"}
)

_ALLOWED_FS_WRITE_KEYS: frozenset[str] = frozenset(
    {"path", "content", "content_b64", "mode", "create_parents", "max_bytes"}
)

_ALLOWED_GIT_PUSH_KEYS: frozenset[str] = frozenset(
    {
        "remote",
        "branch",
        "force",
        "flags",
        "args",
        "refspec",
        "refspecs",
        "dry_run",
        "repo_dir",
        "cwd",
    }
)
_SAFE_GIT_PUSH_FLAGS: frozenset[str] = frozenset(
    {
        "--dry-run",
        "-n",
        "--verbose",
        "-v",
        "--quiet",
        "-q",
        "--porcelain",
        "--set-upstream",
        "-u",
        "--progress",
        "--no-progress",
    }
)
_FORCE_GIT_LONG_FLAGS: tuple[str, ...] = (
    "--force",
    "--force-with-lease",
    "--force-if-includes",
)
_FORBIDDEN_GIT_LONG_FLAGS: tuple[str, ...] = (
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
    "--no-verify",
    "--push-option",
)
_FORBIDDEN_GIT_FLAG_SET: frozenset[str] = frozenset(_FORBIDDEN_GIT_LONG_FLAGS)
_FORBIDDEN_GIT_FLAG_PREFIXES: tuple[str, ...] = (
    "--delete=",
    "--repo=",
    "--receive-pack=",
    "--exec=",
    "--upload-pack=",
    "--push-option=",
)

_AUDIT_KEYS: frozenset[str] = frozenset(
    {"seq", "timestamp_ms", "prev_hash", "record", "entry_hash"}
)
_SAFE_AUDIT_KEY_ALLOWLIST: frozenset[str] = frozenset(
    {
        "token_id",
        "parent_id",
        "revoked_ids",
        "sha256",
        "content_sha256",
        "prev_hash",
        "entry_hash",
        "head_hash",
        "first_bad_seq",
    }
)
_REDACT_KEY_EXACT: frozenset[str] = frozenset(
    {
        "token",
        "tokens",
        "secret",
        "secrets",
        "hmac",
        "signature",
        "sig",
        "password",
        "passwd",
        "passphrase",
        "api_key",
        "apikey",
        "access_key",
        "secret_key",
        "private_key",
        "authorization",
        "auth_header",
        "cookie",
        "set-cookie",
        "credential",
        "credentials",
        "bearer",
        "jwt",
        "session_secret",
        "signing_key",
        "broker_secret",
    }
)
_REDACT_KEY_SUBSTRINGS: tuple[str, ...] = (
    "secret",
    "password",
    "passwd",
    "passphrase",
    "private_key",
    "api_key",
    "apikey",
    "access_key",
    "hmac",
    "credential",
    "bearer",
    "signing_key",
)

# Signed OCap tokens: base64url(payload).base64url(32-byte HMAC-SHA256 = 43 chars)
_OCAP_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_-])[A-Za-z0-9_-]{3,}\.[A-Za-z0-9_-]{43}(?![A-Za-z0-9_-])"
)
_JWT_RE = re.compile(
    r"(?<![A-Za-z0-9_-])eyJ[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}\.[A-Za-z0-9_-]{4,}(?![A-Za-z0-9_-])"
)
_BEARER_RE = re.compile(r"(?i)\bbearer\s+[A-Za-z0-9._~+/=-]{8,}")
_KNOWN_SECRET_RE = re.compile(
    r"\b(?:sk-[A-Za-z0-9_-]{16,}|gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16})\b"
)
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

_O_NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
_O_DIRECTORY = getattr(os, "O_DIRECTORY", 0)
_O_CLOEXEC = getattr(os, "O_CLOEXEC", 0)
_O_NONBLOCK = getattr(os, "O_NONBLOCK", 0)


def _now_ms() -> int:
    return time.time_ns() // 1_000_000


def _fold_name(segment: str) -> str:
    """Unicode NFC + casefold normalization for APFS-safe comparisons."""
    return unicodedata.normalize("NFC", segment).casefold()


def _normalize_parts(path_str: str) -> list[str]:
    normalized = path_str.replace("\\", "/")
    return [seg for seg in normalized.split("/") if seg and seg != "."]


def _validate_no_control_chars(value: str, label: str, *, error_code: str = "SCOPE_VIOLATION") -> str:
    if type(value) is not str or not value:
        raise OcapError(error_code, f"{label} must be a non-empty string")
    if _has_surrogate(value):
        raise OcapError(error_code, f"{label} contains lone surrogate")
    for ch in value:
        code = ord(ch)
        if code < 32 or code == 127:
            raise OcapError(error_code, f"{label} contains control character")
    return value


def _validate_positive_int(value: Any, name: str, *, max_value: int | None = None) -> int:
    try:
        return _require_exact_int(value, name, min_value=1, max_value=max_value)
    except ValueError as exc:
        raise OcapError("SCOPE_VIOLATION", str(exc)) from exc


def _validate_nonneg_int(value: Any, name: str, *, max_value: int | None = None) -> int:
    try:
        return _require_exact_int(value, name, min_value=0, max_value=max_value)
    except ValueError as exc:
        raise OcapError("SCOPE_VIOLATION", str(exc)) from exc


def _validate_bool_field(value: Any, name: str) -> bool:
    try:
        return _require_bool(value, name)
    except ValueError as exc:
        raise OcapError("SCOPE_VIOLATION", str(exc)) from exc


def _close_fd_quiet(fd: int) -> None:
    try:
        os.close(fd)
    except OSError:
        pass


def _is_sensitive_path(path_str: str) -> bool:
    """Return True if any segment or leaf matches sensitive path rules (case-insensitive)."""
    parts = _normalize_parts(path_str)
    if not parts:
        return False
    folded = [_fold_name(p) for p in parts]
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


def _is_system_write_path(path: Path) -> bool:
    folded = tuple(_fold_name(p) for p in path.parts if p not in ("", "/"))
    if not folded:
        return True
    for prefix in _SYSTEM_WRITE_DENY_PREFIXES:
        if len(folded) >= len(prefix) and folded[: len(prefix)] == prefix:
            return True
    return False


def _canonicalize_darwin_system_prefix(abs_str: str) -> str:
    if sys.platform != "darwin":
        return abs_str
    for link_prefix, real_prefix in _DARWIN_SYSTEM_SYMLINK_PREFIXES:
        if abs_str.startswith(link_prefix):
            return real_prefix + abs_str[len(link_prefix) :]
        if abs_str == link_prefix[:-1]:
            return real_prefix[:-1]
    return abs_str


def _extract_rel_parts_within_root(
    raw_abs: Path,
    raw_root_abs: Path,
    resolved_root: Path,
) -> tuple[str, ...] | None:
    """Extract relative path parts strictly beneath root without traversing symlinks.

    Accepts exact lexical containment under ``raw_root_abs`` or ``resolved_root``,
    macOS OS-level ``/var``/``/tmp``/``/etc`` -> ``/private/...`` prefix mapping,
    and APFS case-insensitive same-inode matching of the root directory itself
    (never matching a symlink to the root directory).
    """
    candidates: list[Path] = [raw_abs]
    canon_raw = Path(_canonicalize_darwin_system_prefix(os.fspath(raw_abs)))
    if canon_raw != raw_abs:
        candidates.append(canon_raw)

    roots_to_try: list[Path] = [raw_root_abs, resolved_root]
    canon_root = Path(_canonicalize_darwin_system_prefix(os.fspath(raw_root_abs)))
    if canon_root not in roots_to_try:
        roots_to_try.append(canon_root)

    for cand in candidates:
        for root_cand in roots_to_try:
            try:
                rel = cand.relative_to(root_cand)
            except ValueError:
                continue
            return rel.parts

    # APFS case/normalization alias for an ancestor directory pointing to the exact same inode.
    try:
        root_stat = os.lstat(resolved_root)
    except OSError:
        return None
    if stat.S_ISLNK(root_stat.st_mode):
        return None
    for cand in candidates:
        for anc in (cand, *cand.parents):
            try:
                anc_stat = os.lstat(anc)
            except OSError:
                continue
            if stat.S_ISLNK(anc_stat.st_mode):
                continue
            if os.path.samestat(anc_stat, root_stat):
                try:
                    return cand.relative_to(anc).parts
                except ValueError:
                    continue
    return None


def _decode_write_payload(request: dict[str, Any]) -> bytes:
    has_content = "content" in request
    has_b64 = "content_b64" in request
    if has_content and has_b64:
        raise OcapError(
            "SCOPE_VIOLATION", "Specify only one of 'content' or 'content_b64'"
        )
    if not has_content and not has_b64:
        raise OcapError(
            "SCOPE_VIOLATION", "fs.write request requires 'content' or 'content_b64'"
        )
    if has_content:
        val = request["content"]
        if type(val) is bytes:
            return val
        if type(val) is str:
            if _has_surrogate(val):
                raise OcapError("SCOPE_VIOLATION", "fs.write content contains lone surrogate")
            return val.encode("utf-8")
        raise OcapError(
            "SCOPE_VIOLATION", f"fs.write content must be str or bytes, got {type(val).__name__}"
        )
    raw_b64 = request["content_b64"]
    if type(raw_b64) is not str:
        raise OcapError("SCOPE_VIOLATION", "fs.write content_b64 must be a string")
    if _has_surrogate(raw_b64):
        raise OcapError("SCOPE_VIOLATION", "fs.write content_b64 contains lone surrogate")
    try:
        return base64.b64decode(raw_b64.encode("ascii"), validate=True)
    except (UnicodeEncodeError, binascii.Error, ValueError) as exc:
        raise OcapError("SCOPE_VIOLATION", f"Invalid base64 content: {exc}") from exc


def _normalize_root_list(
    spec_roots: Sequence[str | os.PathLike[str]],
    label: str = "spec_roots",
) -> list[tuple[Path, Path]]:
    if isinstance(spec_roots, (str, bytes)) or not isinstance(spec_roots, (list, tuple)):
        raise OcapError("SCOPE_VIOLATION", f"{label} must be a non-empty list or tuple of paths")
    if not spec_roots:
        raise OcapError("SCOPE_VIOLATION", f"{label} must not be empty")
    normalized: list[tuple[Path, Path]] = []
    for raw_root in spec_roots:
        if not isinstance(raw_root, (str, os.PathLike)):
            raise OcapError("SCOPE_VIOLATION", f"{label} entries must be path strings")
        root_str = os.fspath(raw_root)
        _validate_fs_path_syntax(root_str, error_code="SCOPE_VIOLATION")
        _validate_no_control_chars(root_str, label)
        raw_root_abs = Path(os.path.abspath(root_str))
        resolved_root = _resolve_fs_real(root_str, error_code="SCOPE_VIOLATION")
        if resolved_root == Path("/"):
            raise OcapError("SCOPE_VIOLATION", f"{label} must not contain filesystem root '/'")
        if not resolved_root.is_dir():
            raise OcapError("SCOPE_VIOLATION", f"{label} entry is not an existing directory: {root_str}")
        normalized.append((raw_root_abs, resolved_root))
    return normalized


def _open_parent_dir_nofollow(
    root_real: Path,
    parent_parts: tuple[str, ...],
    *,
    create_parents: bool,
) -> int:
    flags = os.O_RDONLY | _O_DIRECTORY | _O_NOFOLLOW | _O_CLOEXEC
    try:
        cur_fd = os.open(os.fspath(root_real), flags)
    except OSError as exc:
        raise OcapError("SCOPE_VIOLATION", f"Cannot open root directory: {exc}") from exc

    for seg in parent_parts:
        if not seg or seg in (".", "..") or "/" in seg or "\\" in seg:
            _close_fd_quiet(cur_fd)
            raise OcapError("SCOPE_VIOLATION", f"Invalid path segment: {seg!r}")
        try:
            next_fd = os.open(seg, flags, dir_fd=cur_fd)
        except FileNotFoundError:
            if not create_parents:
                _close_fd_quiet(cur_fd)
                raise OcapError("SCOPE_VIOLATION", f"Parent directory does not exist: {seg}")
            try:
                os.mkdir(seg, 0o755, dir_fd=cur_fd)
            except FileExistsError:
                pass
            except OSError as exc:
                _close_fd_quiet(cur_fd)
                raise OcapError("SCOPE_VIOLATION", f"Cannot create parent directory {seg!r}: {exc}") from exc
            try:
                next_fd = os.open(seg, flags, dir_fd=cur_fd)
            except OSError as exc:
                _close_fd_quiet(cur_fd)
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise OcapError("SCOPE_VIOLATION", f"Symlink or non-directory parent rejected: {seg!r}") from exc
                raise OcapError("SCOPE_VIOLATION", f"Cannot open parent directory {seg!r}: {exc}") from exc
        except OSError as exc:
            _close_fd_quiet(cur_fd)
            if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                raise OcapError("SCOPE_VIOLATION", f"Symlink or non-directory parent rejected: {seg!r}") from exc
            raise OcapError("SCOPE_VIOLATION", f"Cannot traverse directory {seg!r}: {exc}") from exc
        _close_fd_quiet(cur_fd)
        cur_fd = next_fd
    return cur_fd


def _ensure_leaf_not_symlink_or_special(dir_fd: int, leaf: str) -> None:
    try:
        st = os.lstat(leaf, dir_fd=dir_fd)
    except FileNotFoundError:
        return
    except OSError as exc:
        raise OcapError("SCOPE_VIOLATION", f"Cannot inspect target file: {exc}") from exc
    if stat.S_ISLNK(st.st_mode):
        raise OcapError("SCOPE_VIOLATION", f"Refusing to write through or replace symlink: {leaf}")
    if not stat.S_ISREG(st.st_mode):
        raise OcapError("SCOPE_VIOLATION", f"Refusing to overwrite non-regular file: {leaf}")


def _write_all_fd(fd: int, data: bytes) -> None:
    view = memoryview(data)
    written = 0
    total = len(data)
    while written < total:
        n = os.write(fd, view[written:])
        if n <= 0:
            raise OSError(errno.EIO, "Short write returned 0 bytes")
        written += n


def execute_fs_write(
    request: dict[str, Any],
    spec_roots: Sequence[str | os.PathLike[str]],
    *,
    max_write_bytes: int = DEFAULT_MAX_WRITE_BYTES,
    allow_sensitive: bool = False,
) -> dict[str, Any]:
    """Atomically write a regular file inside ``spec_roots`` with strict confinement.

    Uses ``dir_fd`` traversal with ``O_NOFOLLOW`` + ``O_DIRECTORY``, checks
    ``os.path.realpath`` before and after staging the temp file, rejects symlinks
    and sensitive paths (case-insensitively for APFS), and commits via
    ``os.replace``.
    """
    if type(request) is not dict:
        raise OcapError("SCOPE_VIOLATION", "fs.write request must be a dict")
    unknown = set(request.keys()) - _ALLOWED_FS_WRITE_KEYS
    if unknown:
        raise OcapError(
            "SCOPE_VIOLATION", f"Unknown fs.write request field(s): {sorted(unknown)}"
        )
    max_bytes = _validate_nonneg_int(max_write_bytes, "max_write_bytes")
    allow_sens = _validate_bool_field(allow_sensitive, "allow_sensitive")

    if "max_bytes" in request:
        req_max = _validate_nonneg_int(request["max_bytes"], "request.max_bytes")
        if req_max > max_bytes:
            raise OcapError(
                "SCOPE_VIOLATION",
                f"request.max_bytes {req_max} exceeds limit {max_bytes}",
            )
        max_bytes = req_max

    mode = 0o644
    if "mode" in request:
        mode = _validate_nonneg_int(request["mode"], "mode", max_value=_MAX_FS_MODE)

    create_parents = True
    if "create_parents" in request:
        create_parents = _validate_bool_field(request["create_parents"], "create_parents")

    roots = _normalize_root_list(spec_roots, label="spec_roots")

    raw_path = request.get("path")
    _validate_fs_path_syntax(raw_path, error_code="SCOPE_VIOLATION")
    _validate_no_control_chars(raw_path, "path")
    if "\\" in raw_path:
        raise OcapError("SCOPE_VIOLATION", f"Backslash rejected in POSIX path: {raw_path!r}")

    data = _decode_write_payload(request)
    if len(data) > max_bytes:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Write payload size {len(data)} exceeds max_write_bytes {max_bytes}",
        )

    raw_abs = Path(os.path.abspath(raw_path))
    target_real = _resolve_fs_real(raw_path, error_code="SCOPE_VIOLATION")

    matched_root: Path | None = None
    rel_parts: tuple[str, ...] | None = None
    for raw_root_abs, resolved_root in roots:
        if not _is_within_root(target_real, resolved_root):
            continue
        candidate_rel = _extract_rel_parts_within_root(raw_abs, raw_root_abs, resolved_root)
        if candidate_rel is not None:
            matched_root = resolved_root
            rel_parts = candidate_rel
            break

    if matched_root is None or rel_parts is None:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Write path outside allowed roots or traverses symlink outside root: {raw_path}",
        )

    if not rel_parts:
        raise OcapError("SCOPE_VIOLATION", f"Refusing to overwrite root directory: {raw_path}")

    if any(seg in ("", ".", "..") for seg in rel_parts):
        raise OcapError("SCOPE_VIOLATION", f"Invalid relative path segments: {raw_path}")

    if not allow_sens:
        rel_posix = "/".join(rel_parts)
        try:
            resolved_rel_posix = target_real.relative_to(matched_root).as_posix()
        except ValueError:
            resolved_rel_posix = rel_posix
        for check_path in (rel_posix, resolved_rel_posix, os.fspath(target_real), os.fspath(raw_abs)):
            if _is_sensitive_path(check_path):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"Refusing to write sensitive path: {raw_path}",
                )

    parent_parts = rel_parts[:-1]
    leaf = rel_parts[-1]
    if _fold_name(leaf) == ".git":
        raise OcapError("SCOPE_VIOLATION", f"Refusing to write .git entry: {raw_path}")

    dir_fd = _open_parent_dir_nofollow(
        matched_root, parent_parts, create_parents=create_parents
    )
    tmp_name: str | None = None
    tmp_fd: int | None = None
    try:
        _ensure_leaf_not_symlink_or_special(dir_fd, leaf)

        tmp_name = f".ag_exec_{secrets.token_hex(12)}.tmp"
        create_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | _O_NOFOLLOW | _O_CLOEXEC
        tmp_fd = os.open(tmp_name, create_flags, mode, dir_fd=dir_fd)
        os.fchmod(tmp_fd, mode)
        _write_all_fd(tmp_fd, data)
        os.fsync(tmp_fd)
        _close_fd_quiet(tmp_fd)
        tmp_fd = None

        # Re-verify target containment and symlink absence right before atomic replace.
        recheck_dst = matched_root.joinpath(*rel_parts)
        recheck_real = _resolve_fs_real(os.fspath(recheck_dst), error_code="SCOPE_VIOLATION")
        if not _is_within_root(recheck_real, matched_root):
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Target escaped allowed root during staging: {raw_path}",
            )
        if not allow_sens and _is_sensitive_path(os.fspath(recheck_real)):
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Target resolved to sensitive path during staging: {raw_path}",
            )
        _ensure_leaf_not_symlink_or_special(dir_fd, leaf)

        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_name = None
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
    except OcapError:
        raise
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise OcapError("SCOPE_VIOLATION", f"Symlink refused during write: {raw_path}") from exc
        raise OcapError("SCOPE_VIOLATION", f"Atomic write failed: {exc}") from exc
    finally:
        if tmp_fd is not None:
            _close_fd_quiet(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        _close_fd_quiet(dir_fd)

    digest = hashlib.sha256(data).hexdigest()
    return {
        "ok": True,
        "effect": "fs.write",
        "path": os.fspath(recheck_real),
        "bytes_written": len(data),
        "sha256": digest,
        "mode": oct(mode),
    }


def _truncate_utf8(text: str, max_bytes: int) -> tuple[str, bool]:
    encoded = text.encode("utf-8", errors="replace")
    if len(encoded) <= max_bytes:
        return text, False
    return encoded[:max_bytes].decode("utf-8", errors="ignore"), True


def _kill_process_group(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        pass


def _append_capped_flag(buf: bytearray, chunk: bytes, cap: int) -> bool:
    if cap <= 0:
        return len(chunk) > 0
    if len(buf) >= cap:
        return len(chunk) > 0
    remaining = cap - len(buf)
    if len(chunk) > remaining:
        buf.extend(chunk[:remaining])
        return True
    buf.extend(chunk)
    return False


def _run_subprocess_bounded(
    argv: list[str],
    *,
    cwd: str,
    env: dict[str, str],
    timeout_ms: int,
    max_capture_bytes: int,
) -> tuple[int, str, str, bool, bool, bool, int]:
    """Run argv directly with shell=False, exact timeout_ms and byte capture cap."""
    start_ns = time.monotonic_ns()
    deadline_ns = start_ns + timeout_ms * 1_000_000
    try:
        proc = subprocess.Popen(
            argv,
            cwd=cwd,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
            close_fds=True,
            shell=False,
        )
    except OSError as exc:
        raise OcapError("SCOPE_VIOLATION", f"Failed to execute command: {exc}") from exc

    stdout_buf = bytearray()
    stderr_buf = bytearray()
    truncated: dict[int, bool] = {}
    timed_out = False
    returncode: int | None = None

    open_fds: dict[int, bytearray] = {}
    poller = select.poll()
    if proc.stdout is not None:
        fd_out = proc.stdout.fileno()
        os.set_blocking(fd_out, False)
        open_fds[fd_out] = stdout_buf
        truncated[fd_out] = False
        poller.register(fd_out, select.POLLIN | select.POLLHUP | select.POLLERR)
    if proc.stderr is not None:
        fd_err = proc.stderr.fileno()
        os.set_blocking(fd_err, False)
        open_fds[fd_err] = stderr_buf
        truncated[fd_err] = False
        poller.register(fd_err, select.POLLIN | select.POLLHUP | select.POLLERR)

    out_fd_key = proc.stdout.fileno() if proc.stdout is not None else -1
    err_fd_key = proc.stderr.fileno() if proc.stderr is not None else -1

    def _drain_fd(fd: int, buf: bytearray) -> bool:
        for _ in range(_MAX_READ_CHUNKS_PER_TICK):
            try:
                chunk = os.read(fd, _READ_CHUNK_BYTES)
            except BlockingIOError:
                return False
            except OSError as exc:
                if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                    return False
                return True
            if not chunk:
                return True
            if _append_capped_flag(buf, chunk, max_capture_bytes):
                truncated[fd] = True
        return False

    try:
        while open_fds:
            remaining_ns = deadline_ns - time.monotonic_ns()
            if remaining_ns <= 0:
                timed_out = True
                break
            wait_ms = (remaining_ns + 999_999) // 1_000_000
            if wait_ms > _POLL_SLICE_MS:
                wait_ms = _POLL_SLICE_MS
            if wait_ms < 1:
                wait_ms = 1
            events = poller.poll(wait_ms)
            for fd, event_mask in events:
                buf = open_fds.get(fd)
                if buf is None:
                    continue
                eof = _drain_fd(fd, buf)
                if eof or (event_mask & (select.POLLHUP | select.POLLERR)):
                    while not eof and time.monotonic_ns() < deadline_ns:
                        eof = _drain_fd(fd, buf)
                    try:
                        poller.unregister(fd)
                    except KeyError:
                        pass
                    open_fds.pop(fd, None)
            if proc.poll() is not None and open_fds:
                for fd, buf in list(open_fds.items()):
                    if _drain_fd(fd, buf):
                        try:
                            poller.unregister(fd)
                        except KeyError:
                            pass
                        open_fds.pop(fd, None)
                if open_fds:
                    poller.poll(_EXIT_DRAIN_MS)
                    for fd, buf in list(open_fds.items()):
                        _drain_fd(fd, buf)
                        try:
                            poller.unregister(fd)
                        except KeyError:
                            pass
                        open_fds.pop(fd, None)
                break

        if not timed_out and proc.poll() is None:
            while proc.poll() is None:
                remaining_ns = deadline_ns - time.monotonic_ns()
                if remaining_ns <= 0:
                    timed_out = True
                    break
                wait_ms = (remaining_ns + 999_999) // 1_000_000
                if wait_ms > _POLL_SLICE_MS:
                    wait_ms = _POLL_SLICE_MS
                select.poll().poll(wait_ms)

        _kill_process_group(proc.pid)
        try:
            returncode = proc.wait(timeout=_REAP_WAIT_SECONDS)
        except subprocess.TimeoutExpired:
            _kill_process_group(proc.pid)
            returncode = proc.wait(timeout=_REAP_WAIT_SECONDS)

        for fd, buf in list(open_fds.items()):
            _drain_fd(fd, buf)
            open_fds.pop(fd, None)
    finally:
        if returncode is None:
            _kill_process_group(proc.pid)
            try:
                proc.wait(timeout=_REAP_WAIT_SECONDS)
            except subprocess.TimeoutExpired:
                pass
        if proc.stdout is not None:
            proc.stdout.close()
        if proc.stderr is not None:
            proc.stderr.close()

    duration_ns = time.monotonic_ns() - start_ns
    duration_ms = duration_ns // 1_000_000 if duration_ns > 0 else 0
    if timed_out and returncode == 0:
        returncode = -signal.SIGKILL

    return (
        returncode,
        stdout_buf.decode("utf-8", errors="replace"),
        stderr_buf.decode("utf-8", errors="replace"),
        truncated.get(out_fd_key, False),
        truncated.get(err_fd_key, False),
        timed_out,
        duration_ms,
    )


def _validate_env_extra(raw_env: Any) -> dict[str, str]:
    if type(raw_env) is not dict:
        raise OcapError("SCOPE_VIOLATION", "env must be a dict of string pairs")
    clean: dict[str, str] = {}
    for key, val in raw_env.items():
        if type(key) is not str or type(val) is not str:
            raise OcapError("SCOPE_VIOLATION", "env keys and values must be strings")
        if not key or "=" in key or "\x00" in key or "\x00" in val:
            raise OcapError("SCOPE_VIOLATION", f"Invalid env entry for key {key!r}")
        if _has_surrogate(key) or _has_surrogate(val):
            raise OcapError("SCOPE_VIOLATION", f"Lone surrogate in env entry for {key!r}")
        key_upper = key.upper()
        if (
            key in _DANGEROUS_ENV_KEYS
            or key_upper in _DANGEROUS_ENV_KEYS
            or key_upper.startswith(_DANGEROUS_ENV_PREFIXES)
            or _is_sensitive_env_key(key)
        ):
            raise OcapError("SCOPE_VIOLATION", f"Forbidden env key: {key!r}")
        clean[key] = val
    return clean


def _validate_cwd(
    raw_cwd: Any,
    cwd_roots: Sequence[str | os.PathLike[str]] | None,
    *,
    allow_sensitive: bool = False,
) -> Path:
    if raw_cwd is None:
        if cwd_roots is not None:
            roots = _normalize_root_list(cwd_roots, label="cwd_roots")
            cwd_real = roots[0][1]
        else:
            cwd_real = _resolve_fs_real(os.getcwd(), error_code="SCOPE_VIOLATION")
    else:
        _validate_fs_path_syntax(raw_cwd, error_code="SCOPE_VIOLATION")
        _validate_no_control_chars(raw_cwd, "cwd")
        if not allow_sensitive and _is_sensitive_path(raw_cwd):
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Refusing to run in sensitive cwd: {raw_cwd}",
            )
        cwd_real = _resolve_fs_real(raw_cwd, error_code="SCOPE_VIOLATION")
        if not cwd_real.is_dir():
            raise OcapError("SCOPE_VIOLATION", f"cwd does not exist or is not a directory: {raw_cwd}")

    if not allow_sensitive and _is_sensitive_path(os.fspath(cwd_real)):
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Refusing to run in sensitive cwd: {raw_cwd if raw_cwd is not None else cwd_real}",
        )
    if cwd_roots is not None:
        roots = _normalize_root_list(cwd_roots, label="cwd_roots")
        if not any(_is_within_root(cwd_real, resolved) for _, resolved in roots):
            raise OcapError("SCOPE_VIOLATION", f"cwd outside allowed cwd_roots: {raw_cwd}")
    return cwd_real


def execute_shell_exec(
    request: dict[str, Any],
    *,
    default_timeout_ms: int = DEFAULT_TIMEOUT_MS,
    max_timeout_ms: int = MAX_TIMEOUT_MS,
    default_max_capture_bytes: int = DEFAULT_MAX_CAPTURE_BYTES,
    max_capture_bytes: int = _TX_MAX_CAPTURE_BYTES,
    use_seatbelt: bool = True,
    require_os_sandbox: bool | None = None,
    network: str = "deny",
    cwd_roots: Sequence[str | os.PathLike[str]] | None = None,
    allow_sensitive: bool = False,
) -> dict[str, Any]:
    """Execute a strict ``argv`` list with ``shell=False``, timeout, and capture cap."""
    if type(request) is not dict:
        raise OcapError("SCOPE_VIOLATION", "shell.exec request must be a dict")
    for forbidden_key in _FORBIDDEN_SHELL_KEYS:
        if forbidden_key in request:
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Forbidden shell string key {forbidden_key!r}; use 'argv' list",
            )
    unknown = set(request.keys()) - _ALLOWED_SHELL_KEYS
    if unknown:
        raise OcapError(
            "SCOPE_VIOLATION", f"Unknown shell.exec request field(s): {sorted(unknown)}"
        )

    use_sb = _validate_bool_field(use_seatbelt, "use_seatbelt")
    req_sb = use_sb if require_os_sandbox is None else _validate_bool_field(require_os_sandbox, "require_os_sandbox")
    if network not in ("deny", "allow"):
        raise OcapError("SCOPE_VIOLATION", f"Invalid network mode: {network!r}")

    max_to = _validate_positive_int(max_timeout_ms, "max_timeout_ms")
    def_to = _validate_positive_int(default_timeout_ms, "default_timeout_ms", max_value=max_to)
    max_cap = _validate_nonneg_int(max_capture_bytes, "max_capture_bytes", max_value=_TX_MAX_CAPTURE_BYTES)
    def_cap = _validate_nonneg_int(default_max_capture_bytes, "default_max_capture_bytes", max_value=max_cap)

    if "shell" in request:
        shell_val = _validate_bool_field(request["shell"], "shell")
        if shell_val:
            raise OcapError("SCOPE_VIOLATION", "shell=True execution is forbidden")

    raw_argv = request.get("argv")
    if not isinstance(raw_argv, (list, tuple)) or not raw_argv:
        raise OcapError(
            "SCOPE_VIOLATION", "shell.exec argv must be a non-empty list of strings"
        )
    argv: list[str] = []
    for idx, elem in enumerate(raw_argv):
        if type(elem) is not str:
            raise OcapError(
                "SCOPE_VIOLATION", f"shell.exec argv[{idx}] must be a string"
            )
        if "\x00" in elem or _has_surrogate(elem):
            raise OcapError(
                "SCOPE_VIOLATION", f"shell.exec argv[{idx}] contains NUL or surrogate"
            )
        if idx == 0 and not elem:
            raise OcapError("SCOPE_VIOLATION", "shell.exec argv[0] must be non-empty")
        argv.append(elem)

    timeout_ms = def_to
    if "timeout_ms" in request:
        timeout_ms = _validate_positive_int(
            request["timeout_ms"], "timeout_ms", max_value=max_to
        )

    capture_cap = def_cap
    if "max_capture_bytes" in request:
        capture_cap = _validate_nonneg_int(
            request["max_capture_bytes"], "max_capture_bytes", max_value=max_cap
        )

    env_extra: dict[str, str] | None = None
    if "env" in request:
        env_extra = _validate_env_extra(request["env"])

    cwd_real = _validate_cwd(request.get("cwd"), cwd_roots, allow_sensitive=allow_sensitive)

    if use_sb:
        policy = SandboxPolicy(
            network=network,
            timeout_ms=timeout_ms,
            require_os_sandbox=req_sb,
        )
        try:
            res = run_sandboxed_command(
                cwd_real,
                argv,
                policy,
                env_extra=env_extra,
                shell=False,
            )
        except TxError as exc:
            raise OcapError("SCOPE_VIOLATION", f"Sandboxed shell.exec rejected ({exc.code}): {exc.message}") from exc
        stdout, out_trunc = _truncate_utf8(res.stdout, capture_cap)
        stderr, err_trunc = _truncate_utf8(res.stderr, capture_cap)
        ok = res.returncode == 0 and not res.timed_out
        return {
            "ok": ok,
            "effect": "shell.exec",
            "argv": argv,
            "cwd": os.fspath(cwd_real),
            "returncode": res.returncode,
            "stdout": stdout,
            "stderr": stderr,
            "stdout_truncated": out_trunc,
            "stderr_truncated": err_trunc,
            "timed_out": res.timed_out,
            "isolation_level": res.isolation_level,
            "duration_ms": res.duration_ms,
        }

    env = {k: v for k, v in os.environ.items() if not _is_sensitive_env_key(k)}
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    if env_extra:
        env.update(env_extra)
    rc, stdout, stderr, out_trunc, err_trunc, timed_out, duration_ms = _run_subprocess_bounded(
        argv,
        cwd=os.fspath(cwd_real),
        env=env,
        timeout_ms=timeout_ms,
        max_capture_bytes=capture_cap,
    )
    ok = rc == 0 and not timed_out
    return {
        "ok": ok,
        "effect": "shell.exec",
        "argv": argv,
        "cwd": os.fspath(cwd_real),
        "returncode": rc,
        "stdout": stdout,
        "stderr": stderr,
        "stdout_truncated": out_trunc,
        "stderr_truncated": err_trunc,
        "timed_out": timed_out,
        "isolation_level": "unsandboxed_direct",
        "duration_ms": duration_ms,
    }


def _strip_refs_heads(ref: str) -> str:
    prefix = "refs/heads/"
    if ref.startswith(prefix):
        return ref[len(prefix) :]
    return ref


def _is_git_long_abbrev(flag: str, candidates: tuple[str, ...]) -> bool:
    if not flag.startswith("--") or len(flag) < 3:
        return False
    base = flag.split("=", 1)[0]
    if len(base) < 3:
        return False
    return any(cand.startswith(base) for cand in candidates)


def _is_force_git_flag(flag: str) -> bool:
    if flag in ("--force", "-f", "--force-with-lease", "--force-if-includes"):
        return True
    if any(flag.startswith(pref) for pref in _FORCE_GIT_LONG_FLAGS):
        return True
    if _is_git_long_abbrev(flag, _FORCE_GIT_LONG_FLAGS):
        return True
    if flag.startswith("-") and not flag.startswith("--") and len(flag) > 1:
        if "f" in flag[1:]:
            return True
    return False


def _is_forbidden_git_flag(flag: str) -> bool:
    if flag in _FORBIDDEN_GIT_FLAG_SET:
        return True
    if any(flag.startswith(pref) for pref in _FORBIDDEN_GIT_FLAG_PREFIXES):
        return True
    if _is_git_long_abbrev(flag, _FORBIDDEN_GIT_LONG_FLAGS):
        return True
    if flag.startswith("-") and not flag.startswith("--") and len(flag) > 1:
        if "d" in flag[1:]:
            return True
    return False


def _validate_git_remote(remote: Any) -> str:
    _validate_no_control_chars(remote, "remote")
    if any(ch.isspace() for ch in remote):
        raise OcapError("SCOPE_VIOLATION", f"Whitespace rejected in git remote: {remote!r}")
    if remote.startswith("-"):
        raise OcapError("SCOPE_VIOLATION", f"Git remote cannot start with '-': {remote!r}")
    if "*" in remote or "?" in remote or "#" in remote or "\\" in remote:
        raise OcapError("SCOPE_VIOLATION", f"Invalid character in git remote: {remote!r}")
    if any(ch in remote for ch in (";", "|", "`", "$")):
        raise OcapError("SCOPE_VIOLATION", f"Shell metacharacter in git remote: {remote!r}")
    if "::" in remote:
        raise OcapError("SCOPE_VIOLATION", f"Remote helper syntax '::' rejected: {remote!r}")
    lowered = remote.lower()
    if lowered.startswith(("ext:", "fd:")):
        raise OcapError("SCOPE_VIOLATION", f"Remote helper scheme rejected: {remote!r}")
    if "/" in remote and _has_dotdot_segment(remote):
        raise OcapError("SCOPE_VIOLATION", f"Traversal '..' rejected in git remote: {remote!r}")
    return remote


def _validate_git_branch_name(name: Any, label: str = "branch") -> str:
    _validate_no_control_chars(name, label)
    if any(ch.isspace() for ch in name):
        raise OcapError("SCOPE_VIOLATION", f"Whitespace rejected in git {label}: {name!r}")
    if name.startswith("-") or name.startswith("+"):
        raise OcapError("SCOPE_VIOLATION", f"Invalid prefix in git {label}: {name!r}")
    if name.startswith("/") or name.endswith("/") or name.endswith(".") or name.endswith(".lock"):
        raise OcapError("SCOPE_VIOLATION", f"Invalid git {label} format: {name!r}")
    if any(tok in name for tok in ("..", "@{", "//", "/.", ".lock/")):
        raise OcapError("SCOPE_VIOLATION", f"Invalid git {label} sequence: {name!r}")
    if any(ch in name for ch in (":", "*", "?", "[", "\\", "~", "^")):
        raise OcapError("SCOPE_VIOLATION", f"Invalid character in git {label}: {name!r}")
    return name


def _validate_git_src_ref(src: str) -> str:
    _validate_no_control_chars(src, "refspec source")
    if any(ch.isspace() for ch in src):
        raise OcapError("SCOPE_VIOLATION", f"Whitespace in refspec source: {src!r}")
    if src.startswith("-") or src.startswith("+"):
        raise OcapError("SCOPE_VIOLATION", f"Invalid prefix in refspec source: {src!r}")
    if any(tok in src for tok in ("..", "@{", "//", "/.")):
        raise OcapError("SCOPE_VIOLATION", f"Invalid refspec source sequence: {src!r}")
    if any(ch in src for ch in (":", "*", "?", "[", "\\", "~", "^")):
        raise OcapError("SCOPE_VIOLATION", f"Invalid character in refspec source: {src!r}")
    return src


def _validate_git_refspec(
    rs: Any,
    *,
    expected_branch: str,
    forbid_force: bool,
) -> str:
    _validate_no_control_chars(rs, "refspec")
    if any(ch.isspace() for ch in rs):
        raise OcapError("SCOPE_VIOLATION", f"Whitespace rejected in git.push refspec: {rs!r}")
    if rs.startswith("-"):
        raise OcapError("SCOPE_VIOLATION", f"Refspec cannot start with '-': {rs!r}")
    if rs.startswith("+"):
        if forbid_force:
            raise OcapError("SCOPE_VIOLATION", f"Force refspec '+' forbidden: {rs}")
        clean_rs = rs[1:]
        prefix = "+"
    else:
        clean_rs = rs
        prefix = ""
    if not clean_rs or clean_rs.startswith("+"):
        raise OcapError("SCOPE_VIOLATION", f"Malformed git.push refspec: {rs}")
    if clean_rs.count(":") > 1:
        raise OcapError("SCOPE_VIOLATION", f"Malformed git.push refspec: {rs}")
    if ":" in clean_rs:
        src, dst = clean_rs.split(":", 1)
        if not src:
            raise OcapError("SCOPE_VIOLATION", f"Deletion refspec ':' forbidden: {rs}")
        if not dst:
            raise OcapError("SCOPE_VIOLATION", f"Empty refspec destination forbidden: {rs}")
        _validate_git_src_ref(src)
        dst_branch = _validate_git_branch_name(_strip_refs_heads(dst), label="refspec destination")
        if dst_branch != expected_branch:
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Refspec destination {dst_branch!r} does not match branch {expected_branch!r}",
            )
        return prefix + f"{src}:{dst}"
    dst_branch = _validate_git_branch_name(_strip_refs_heads(clean_rs), label="refspec")
    if dst_branch != expected_branch:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Refspec {dst_branch!r} does not match branch {expected_branch!r}",
        )
    return prefix + clean_rs


def _validate_git_flag(flag: str, *, forbid_force: bool) -> str:
    _validate_no_control_chars(flag, "git.push flag")
    if any(ch.isspace() for ch in flag):
        raise OcapError("SCOPE_VIOLATION", f"Whitespace rejected in git.push flag: {flag!r}")
    if _is_force_git_flag(flag):
        if forbid_force:
            raise OcapError("SCOPE_VIOLATION", f"Force flag forbidden: {flag}")
        if flag in ("--force", "-f", "--force-with-lease", "--force-if-includes"):
            return flag
        if flag.startswith("--force-with-lease="):
            return flag
        raise OcapError("SCOPE_VIOLATION", f"Unsupported force flag variant: {flag}")
    if _is_forbidden_git_flag(flag):
        raise OcapError("SCOPE_VIOLATION", f"Forbidden git.push flag: {flag}")
    if flag not in _SAFE_GIT_PUSH_FLAGS:
        raise OcapError("SCOPE_VIOLATION", f"Disallowed git.push flag: {flag}")
    return flag


def execute_git_push(
    request: dict[str, Any],
    *,
    forbid_force: bool = True,
    live: bool = False,
    allowed_remotes: Sequence[str] | None = None,
    allowed_branches: Sequence[str] | None = None,
    allowed_repos: Sequence[str | os.PathLike[str]] | None = None,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
    max_capture_bytes: int = DEFAULT_MAX_CAPTURE_BYTES,
    git_bin: str = "git",
    use_seatbelt: bool = False,
) -> dict[str, Any]:
    """Validate and optionally execute a restricted ``git push``.

    Defaults to ``dry_run=True`` unless ``live=True`` is explicitly configured.
    """
    if type(request) is not dict:
        raise OcapError("SCOPE_VIOLATION", "git.push request must be a dict")
    unknown = set(request.keys()) - _ALLOWED_GIT_PUSH_KEYS
    if unknown:
        raise OcapError(
            "SCOPE_VIOLATION", f"Unknown git.push request field(s): {sorted(unknown)}"
        )

    forbid = _validate_bool_field(forbid_force, "forbid_force")
    is_live = _validate_bool_field(live, "live")
    to_ms = _validate_positive_int(timeout_ms, "timeout_ms", max_value=MAX_TIMEOUT_MS)
    cap_bytes = _validate_nonneg_int(max_capture_bytes, "max_capture_bytes", max_value=_TX_MAX_CAPTURE_BYTES)
    _validate_no_control_chars(git_bin, "git_bin")

    remote = _validate_git_remote(request.get("remote"))
    if allowed_remotes is not None and remote not in set(allowed_remotes):
        raise OcapError("SCOPE_VIOLATION", f"Git remote not allowed: {remote!r}")

    raw_branch = request.get("branch")
    if type(raw_branch) is str and raw_branch.startswith("+") and forbid:
        raise OcapError("SCOPE_VIOLATION", f"Force refspec prefix '+' forbidden: {raw_branch!r}")
    if type(raw_branch) is not str:
        raise OcapError("SCOPE_VIOLATION", "git.push branch must be a non-empty string")
    branch_stripped = _strip_refs_heads(raw_branch)
    branch = _validate_git_branch_name(branch_stripped, label="branch")
    if allowed_branches is not None and branch not in set(allowed_branches):
        raise OcapError("SCOPE_VIOLATION", f"Git branch not allowed: {branch!r}")

    force_requested = False
    if "force" in request:
        force_requested = _validate_bool_field(request["force"], "force")
        if forbid and force_requested:
            raise OcapError("SCOPE_VIOLATION", "Force push forbidden")

    safe_flags: list[str] = []
    if force_requested and not forbid:
        safe_flags.append("--force")

    validated_refspecs: list[str] = []
    for key in ("flags", "args"):
        if key not in request:
            continue
        items = request[key]
        if not isinstance(items, (list, tuple)):
            raise OcapError("SCOPE_VIOLATION", f"git.push {key} must be a list")
        after_double_dash = False
        for item in items:
            if type(item) is not str or not item:
                raise OcapError(
                    "SCOPE_VIOLATION", f"git.push {key} elements must be non-empty strings"
                )
            _validate_no_control_chars(item, f"git.push {key} element")
            if item == "--":
                if key == "flags":
                    raise OcapError("SCOPE_VIOLATION", "'--' not permitted in git.push flags")
                after_double_dash = True
                continue
            if not after_double_dash and item.startswith("-"):
                validated_flag = _validate_git_flag(item, forbid_force=forbid)
                if validated_flag not in safe_flags:
                    safe_flags.append(validated_flag)
                continue
            if key == "flags":
                raise OcapError(
                    "SCOPE_VIOLATION", f"Non-flag argument rejected in git.push flags: {item!r}"
                )
            if item == remote:
                continue
            validated_refspecs.append(
                _validate_git_refspec(item, expected_branch=branch, forbid_force=forbid)
            )

    if "refspec" in request:
        validated_refspecs.append(
            _validate_git_refspec(
                request["refspec"], expected_branch=branch, forbid_force=forbid
            )
        )
    if "refspecs" in request:
        rss = request["refspecs"]
        if not isinstance(rss, (list, tuple)):
            raise OcapError("SCOPE_VIOLATION", "git.push refspecs must be a list")
        for rs in rss:
            validated_refspecs.append(
                _validate_git_refspec(rs, expected_branch=branch, forbid_force=forbid)
            )

    effective_refspecs = (
        validated_refspecs if validated_refspecs else [f"refs/heads/{branch}:refs/heads/{branch}"]
    )

    if "dry_run" in request:
        req_dry_run = _validate_bool_field(request["dry_run"], "dry_run")
    else:
        req_dry_run = not is_live

    effective_dry_run = (not is_live) or req_dry_run
    argv = [git_bin, "push", *safe_flags]
    if effective_dry_run and "--dry-run" not in safe_flags and "-n" not in safe_flags:
        argv.append("--dry-run")
    argv.extend(["--", remote, *effective_refspecs])

    if "repo_dir" in request and "cwd" in request:
        raise OcapError("SCOPE_VIOLATION", "Specify only one of 'repo_dir' or 'cwd'")
    raw_repo = request.get("repo_dir", request.get("cwd"))
    repo_real: Path | None = None
    if raw_repo is not None:
        repo_real = _validate_cwd(raw_repo, allowed_repos)
    elif allowed_repos is not None:
        repo_real = _validate_cwd(None, allowed_repos)

    if effective_dry_run:
        return {
            "ok": True,
            "effect": "git.push",
            "dry_run": True,
            "executed": False,
            "live_allowed": is_live,
            "remote": remote,
            "branch": branch,
            "refspecs": effective_refspecs,
            "argv": argv,
            "repo_dir": os.fspath(repo_real) if repo_real is not None else None,
        }

    cwd_str = os.fspath(repo_real) if repo_real is not None else os.fspath(_resolve_fs_real(os.getcwd(), error_code="SCOPE_VIOLATION"))
    if use_seatbelt:
        policy = SandboxPolicy(network="allow", timeout_ms=to_ms, require_os_sandbox=True)
        try:
            res = run_sandboxed_command(
                Path(cwd_str),
                argv,
                policy,
                env_extra={"GIT_TERMINAL_PROMPT": "0"},
                shell=False,
            )
        except TxError as exc:
            raise OcapError("SCOPE_VIOLATION", f"Sandboxed git.push rejected ({exc.code}): {exc.message}") from exc
        stdout, out_trunc = _truncate_utf8(res.stdout, cap_bytes)
        stderr, err_trunc = _truncate_utf8(res.stderr, cap_bytes)
        return {
            "ok": res.returncode == 0 and not res.timed_out,
            "effect": "git.push",
            "dry_run": False,
            "executed": True,
            "live_allowed": True,
            "remote": remote,
            "branch": branch,
            "refspecs": effective_refspecs,
            "argv": argv,
            "repo_dir": cwd_str,
            "returncode": res.returncode,
            "stdout": stdout,
            "stderr": stderr,
            "stdout_truncated": out_trunc,
            "stderr_truncated": err_trunc,
            "timed_out": res.timed_out,
            "isolation_level": res.isolation_level,
            "duration_ms": res.duration_ms,
        }

    env = {k: v for k, v in os.environ.items() if not _is_sensitive_env_key(k)}
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    rc, stdout, stderr, out_trunc, err_trunc, timed_out, duration_ms = _run_subprocess_bounded(
        argv,
        cwd=cwd_str,
        env=env,
        timeout_ms=to_ms,
        max_capture_bytes=cap_bytes,
    )
    return {
        "ok": rc == 0 and not timed_out,
        "effect": "git.push",
        "dry_run": False,
        "executed": True,
        "live_allowed": True,
        "remote": remote,
        "branch": branch,
        "refspecs": effective_refspecs,
        "argv": argv,
        "repo_dir": cwd_str,
        "returncode": rc,
        "stdout": stdout,
        "stderr": stderr,
        "stdout_truncated": out_trunc,
        "stderr_truncated": err_trunc,
        "timed_out": timed_out,
        "isolation_level": "unsandboxed_direct",
        "duration_ms": duration_ms,
    }


def _should_redact_key(key: str) -> bool:
    low = key.lower()
    if low in _SAFE_AUDIT_KEY_ALLOWLIST:
        return False
    if low in _REDACT_KEY_EXACT:
        return True
    if low.endswith("_token") or low.endswith("_sig") or low.endswith("_signature"):
        return True
    return any(sub in low for sub in _REDACT_KEY_SUBSTRINGS)


def _redact_string(text: str) -> str:
    out = _BEARER_RE.sub("Bearer [REDACTED]", text)
    out = _JWT_RE.sub("[REDACTED_JWT]", out)
    out = _OCAP_TOKEN_RE.sub("[REDACTED_TOKEN]", out)
    out = _KNOWN_SECRET_RE.sub("[REDACTED_SECRET]", out)
    return out


def _sanitize_for_audit(obj: Any, *, _depth: int = 0) -> Any:
    if _depth > 16:
        return "[TRUNCATED_DEPTH]"
    t = type(obj)
    if obj is None or t is bool or t is int:
        return obj
    if t is float:
        return obj if (obj == obj and obj != float("inf") and obj != float("-inf")) else "[NON_FINITE_FLOAT]"
    if t is str:
        if _has_surrogate(obj):
            return "[INVALID_SURROGATE]"
        return _redact_string(obj)
    if t is bytes:
        return {"bytes_len": len(obj), "sha256": hashlib.sha256(obj).hexdigest()}
    if isinstance(obj, os.PathLike):
        return _redact_string(os.fspath(obj))
    if t is dict:
        out: dict[str, Any] = {}
        for k, v in obj.items():
            key_str = k if type(k) is str else str(k)
            if _has_surrogate(key_str):
                key_str = "[INVALID_SURROGATE_KEY]"
            if _should_redact_key(key_str):
                out[key_str] = "[REDACTED]"
            else:
                out[key_str] = _sanitize_for_audit(v, _depth=_depth + 1)
        return out
    if t is list or t is tuple:
        return [_sanitize_for_audit(elem, _depth=_depth + 1) for elem in obj]
    return _redact_string(str(obj))


def _compute_entry_hash(
    seq: int,
    timestamp_ms: int,
    prev_hash: str,
    record: dict[str, Any],
) -> str:
    body = {
        "seq": seq,
        "timestamp_ms": timestamp_ms,
        "prev_hash": prev_hash,
        "record": record,
    }
    return hashlib.sha256(_canonical_json_bytes(body)).hexdigest()


def _verify_audit_bytes(raw: bytes) -> dict[str, Any]:
    if not raw:
        return {
            "ok": True,
            "entries": 0,
            "head_hash": GENESIS_HASH,
            "error": None,
            "message": None,
            "first_bad_seq": None,
        }
    if not raw.endswith(b"\n"):
        return {
            "ok": False,
            "entries": 0,
            "head_hash": GENESIS_HASH,
            "error": "truncated_line",
            "message": "Audit log does not end with newline (possible truncation)",
            "first_bad_seq": 0,
        }

    expected_seq = 0
    expected_prev = GENESIS_HASH
    lines = raw.split(b"\n")[:-1]
    for line in lines:
        if not line:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "blank_line",
                "message": f"Unexpected blank line at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        try:
            entry = _strict_json_loads(line)
        except (UnicodeDecodeError, ValueError) as exc:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "invalid_json",
                "message": f"Invalid JSON at seq {expected_seq}: {exc}",
                "first_bad_seq": expected_seq,
            }
        if type(entry) is not dict or set(entry.keys()) != _AUDIT_KEYS:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "schema_mismatch",
                "message": f"Audit entry schema mismatch at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        if _canonical_json_bytes(entry) != line:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "non_canonical_json",
                "message": f"Non-canonical JSON encoding at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }

        seq = entry["seq"]
        ts = entry["timestamp_ms"]
        prev_hash = entry["prev_hash"]
        record = entry["record"]
        entry_hash = entry["entry_hash"]

        if type(seq) is not int or seq != expected_seq:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "seq_mismatch",
                "message": f"Expected seq {expected_seq}, got {seq!r}",
                "first_bad_seq": expected_seq,
            }
        if type(ts) is not int or ts < 0:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "invalid_timestamp",
                "message": f"Invalid timestamp_ms at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        if type(prev_hash) is not str or not _HEX64_RE.match(prev_hash) or prev_hash != expected_prev:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "prev_hash_mismatch",
                "message": f"Hash chain break at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        if type(record) is not dict:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "invalid_record",
                "message": f"Audit record must be a dict at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        if type(entry_hash) is not str or not _HEX64_RE.match(entry_hash):
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "invalid_entry_hash",
                "message": f"Invalid entry_hash format at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }
        computed = _compute_entry_hash(seq, ts, prev_hash, record)
        if entry_hash != computed:
            return {
                "ok": False,
                "entries": expected_seq,
                "head_hash": expected_prev,
                "error": "entry_hash_mismatch",
                "message": f"Entry hash mismatch at seq {expected_seq}",
                "first_bad_seq": expected_seq,
            }

        expected_prev = entry_hash
        expected_seq += 1

    return {
        "ok": True,
        "entries": expected_seq,
        "head_hash": expected_prev,
        "error": None,
        "message": None,
        "first_bad_seq": None,
    }


def _read_all_fd(fd: int, *, max_bytes: int = _MAX_AUDIT_READ_BYTES) -> bytes:
    os.lseek(fd, 0, os.SEEK_SET)
    chunks: list[bytes] = []
    total = 0
    while True:
        chunk = os.read(fd, _READ_CHUNK_BYTES)
        if not chunk:
            break
        total += len(chunk)
        if total > max_bytes:
            raise OcapError("SCOPE_VIOLATION", "Audit log exceeds maximum readable size")
        chunks.append(chunk)
    return b"".join(chunks)


def verify_audit_log(path: str | os.PathLike[str]) -> dict[str, Any]:
    """Verify integrity and SHA-256 hash chain of an ``AuditLedger`` JSONL file."""
    path_str = os.fspath(path)
    try:
        _validate_fs_path_syntax(path_str, error_code="SCOPE_VIOLATION")
    except OcapError as exc:
        return {
            "ok": False,
            "entries": 0,
            "head_hash": None,
            "mode": None,
            "mode_strict_0600": False,
            "error": "invalid_path",
            "message": exc.message,
            "first_bad_seq": None,
        }

    flags = os.O_RDONLY | _O_NOFOLLOW | _O_CLOEXEC | _O_NONBLOCK
    try:
        fd = os.open(path_str, flags)
    except FileNotFoundError:
        return {
            "ok": False,
            "entries": 0,
            "head_hash": None,
            "mode": None,
            "mode_strict_0600": False,
            "error": "missing_file",
            "message": f"Audit log not found: {path_str}",
            "first_bad_seq": None,
        }
    except OSError as exc:
        err_kind = "unsafe_file" if exc.errno == errno.ELOOP else "open_error"
        return {
            "ok": False,
            "entries": 0,
            "head_hash": None,
            "mode": None,
            "mode_strict_0600": False,
            "error": err_kind,
            "message": str(exc),
            "first_bad_seq": None,
        }

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return {
                "ok": False,
                "entries": 0,
                "head_hash": None,
                "mode": oct(stat.S_IMODE(st.st_mode)),
                "mode_strict_0600": False,
                "error": "unsafe_file",
                "message": "Audit log is not a regular file",
                "first_bad_seq": None,
            }
        mode_bits = stat.S_IMODE(st.st_mode)
        raw = _read_all_fd(fd)
        result = _verify_audit_bytes(raw)
        result["mode"] = oct(mode_bits)
        result["mode_strict_0600"] = mode_bits == 0o600
        return result
    except OcapError as exc:
        return {
            "ok": False,
            "entries": 0,
            "head_hash": None,
            "mode": None,
            "mode_strict_0600": False,
            "error": "read_error",
            "message": exc.message,
            "first_bad_seq": None,
        }
    finally:
        _close_fd_quiet(fd)


class AuditLedger:
    """Append-only ``0600`` SHA-256 hash-chained canonical JSONL audit log."""

    def __init__(self, path: str | os.PathLike[str]) -> None:
        raw_path = os.fspath(path)
        _validate_fs_path_syntax(raw_path, error_code="SCOPE_VIOLATION")
        _validate_no_control_chars(raw_path, "audit_log")
        self._path = Path(raw_path)
        self._lock = threading.Lock()
        self._last_dev: int | None = None
        self._last_ino: int | None = None
        self._last_size: int | None = None
        self._next_seq: int = 0
        self._prev_hash: str = GENESIS_HASH

    @property
    def path(self) -> Path:
        return self._path

    def append(
        self,
        record: dict[str, Any],
        *,
        timestamp_ms: int | None = None,
    ) -> dict[str, Any]:
        """Sanitize, chain, and fsync-append one canonical JSONL entry."""
        if type(record) is not dict:
            raise OcapError("SCOPE_VIOLATION", "Audit record must be a dict")
        ts = _now_ms() if timestamp_ms is None else _validate_nonneg_int(timestamp_ms, "timestamp_ms")
        sanitized = _sanitize_for_audit(record)
        if type(sanitized) is not dict:
            raise OcapError("SCOPE_VIOLATION", "Sanitized audit record must be a dict")

        with self._lock:
            self._path.parent.mkdir(parents=True, exist_ok=True)
            flags = os.O_RDWR | os.O_CREAT | os.O_APPEND | _O_NOFOLLOW | _O_CLOEXEC | _O_NONBLOCK
            with _UMASK_LOCK:
                old_umask = os.umask(0o177)
                try:
                    fd = os.open(os.fspath(self._path), flags, 0o600)
                except OSError as exc:
                    if exc.errno == errno.ELOOP:
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"Refusing to open symlink audit log: {self._path}",
                        ) from exc
                    raise OcapError("SCOPE_VIOLATION", f"Cannot open audit log: {exc}") from exc
                finally:
                    os.umask(old_umask)

            try:
                fcntl.flock(fd, fcntl.LOCK_EX)
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode):
                    raise OcapError("SCOPE_VIOLATION", "Audit log is not a regular file")
                os.fchmod(fd, 0o600)

                if (
                    self._last_dev == st.st_dev
                    and self._last_ino == st.st_ino
                    and self._last_size == st.st_size
                ):
                    seq = self._next_seq
                    prev_hash = self._prev_hash
                else:
                    raw = _read_all_fd(fd)
                    check = _verify_audit_bytes(raw)
                    if not check["ok"]:
                        raise OcapError(
                            "SCOPE_VIOLATION",
                            f"Existing audit log failed integrity check ({check['error']}): {check['message']}",
                        )
                    seq = int(check["entries"])
                    prev_hash = str(check["head_hash"])

                entry_hash = _compute_entry_hash(seq, ts, prev_hash, sanitized)
                entry = {
                    "seq": seq,
                    "timestamp_ms": ts,
                    "prev_hash": prev_hash,
                    "record": sanitized,
                    "entry_hash": entry_hash,
                }
                line = _canonical_json_bytes(entry) + b"\n"
                os.lseek(fd, 0, os.SEEK_END)
                _write_all_fd(fd, line)
                os.fsync(fd)
                st_after = os.fstat(fd)
                self._last_dev = st_after.st_dev
                self._last_ino = st_after.st_ino
                self._last_size = st_after.st_size
                self._next_seq = seq + 1
                self._prev_hash = entry_hash
                return entry
            except OcapError:
                raise
            except OSError as exc:
                raise OcapError("SCOPE_VIOLATION", f"Audit log append failed: {exc}") from exc
            finally:
                try:
                    fcntl.flock(fd, fcntl.LOCK_UN)
                except OSError:
                    pass
                _close_fd_quiet(fd)

    def verify(self) -> dict[str, Any]:
        return verify_audit_log(self._path)


def _summarize_request(effect: str, request: Any) -> dict[str, Any]:
    """Build a secret-free, bounded metadata summary of an invocation request."""
    if type(request) is not dict:
        return {"invalid_type": type(request).__name__}
    if effect == "fs.write":
        summary: dict[str, Any] = {
            "path": _sanitize_for_audit(request.get("path")),
        }
        if "content" in request and isinstance(request["content"], (str, bytes)):
            raw = request["content"].encode("utf-8", errors="replace") if isinstance(request["content"], str) else request["content"]
            summary["content_bytes"] = len(raw)
            summary["content_sha256"] = hashlib.sha256(raw).hexdigest()
        elif "content_b64" in request and isinstance(request["content_b64"], str):
            summary["content_b64_len"] = len(request["content_b64"])
        if "mode" in request:
            summary["mode"] = _sanitize_for_audit(request["mode"])
        return summary
    if effect == "shell.exec":
        return {
            "argv": _sanitize_for_audit(request.get("argv")),
            "cwd": _sanitize_for_audit(request.get("cwd")),
            "timeout_ms": _sanitize_for_audit(request.get("timeout_ms")),
        }
    if effect == "git.push":
        return {
            "remote": _sanitize_for_audit(request.get("remote")),
            "branch": _sanitize_for_audit(request.get("branch")),
            "dry_run": _sanitize_for_audit(request.get("dry_run")),
            "force": _sanitize_for_audit(request.get("force")),
            "flags": _sanitize_for_audit(request.get("flags")),
            "refspec": _sanitize_for_audit(request.get("refspec")),
            "refspecs": _sanitize_for_audit(request.get("refspecs")),
        }
    return {"keys": sorted(str(k) for k in request.keys())}


def _resolve_unscoped_write_root(request: dict[str, Any], *, allow_sensitive: bool) -> list[str]:
    """Derive a confined parent root when ``allowed_roots`` was not preconfigured.

    Refuses system directories, symlinked targets, symlinked parent components
    (other than OS ``/var``/``/tmp``/``/etc`` prefixes on macOS), and traversal.
    """
    raw_path = request.get("path")
    _validate_fs_path_syntax(raw_path, error_code="SCOPE_VIOLATION")
    _validate_no_control_chars(raw_path, "path")
    if "\\" in raw_path:
        raise OcapError("SCOPE_VIOLATION", f"Backslash rejected in POSIX path: {raw_path!r}")

    raw_abs = Path(os.path.abspath(raw_path))
    target_real = _resolve_fs_real(raw_path, error_code="SCOPE_VIOLATION")
    if _is_system_write_path(target_real):
        raise OcapError("SCOPE_VIOLATION", f"Refusing to write inside system path: {raw_path}")
    if not allow_sensitive and (
        _is_sensitive_path(os.fspath(target_real)) or _is_sensitive_path(os.fspath(raw_abs))
    ):
        raise OcapError("SCOPE_VIOLATION", f"Refusing to write sensitive path: {raw_path}")

    parent_abs = Path(_canonicalize_darwin_system_prefix(os.fspath(raw_abs.parent)))
    parent_real = target_real.parent
    # Ensure caller did not traverse ANY user symlink (target or ancestor) to reach parent_real.
    canon_abs = Path(_canonicalize_darwin_system_prefix(os.fspath(raw_abs)))
    for component in (canon_abs, *canon_abs.parents):
        if component == Path("/"):
            break
        try:
            st = os.lstat(component)
        except FileNotFoundError:
            continue
        except OSError as exc:
            raise OcapError("SCOPE_VIOLATION", f"Cannot inspect path component {component}: {exc}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Refusing to traverse or replace symlink component: {component}",
            )
    if parent_abs != parent_real:
        try:
            p_abs_st = os.lstat(parent_abs)
            p_real_st = os.lstat(parent_real)
            if stat.S_ISLNK(p_abs_st.st_mode) or not os.path.samestat(p_abs_st, p_real_st):
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"Refusing to traverse symlink parent directory: {raw_path}",
                )
        except FileNotFoundError:
            raise OcapError(
                "SCOPE_VIOLATION",
                f"Parent directory does not exist (configure allowed_roots to auto-create): {raw_path}",
            )
    if not parent_real.is_dir() or parent_real == Path("/"):
        raise OcapError("SCOPE_VIOLATION", f"Invalid write parent directory: {raw_path}")
    return [os.fspath(parent_real)]


def _intersect_root_lists(
    server_roots: tuple[str, ...] | None,
    spec_roots: Sequence[str] | None,
    *,
    label: str,
) -> tuple[str, ...] | None:
    """Return the exact subtree intersection of server and token root lists."""
    if server_roots is None and spec_roots is None:
        return None
    if server_roots is not None and spec_roots is None:
        return server_roots
    if server_roots is None and spec_roots is not None:
        normalized = _normalize_root_list(spec_roots, label=label)
        return tuple(os.fspath(resolved) for _, resolved in normalized)
    if server_roots is None or spec_roots is None:
        return None
    if not server_roots or not spec_roots:
        raise OcapError("SCOPE_VIOLATION", f"{label} intersection is empty (deny-all)")
    srv_norm = _normalize_root_list(server_roots, label=f"server {label}")
    tok_norm = _normalize_root_list(spec_roots, label=f"token {label}")
    out: list[str] = []
    seen: set[str] = set()
    for _, srv_res in srv_norm:
        for _, tok_res in tok_norm:
            cand: str | None = None
            if _is_within_root(tok_res, srv_res):
                cand = os.fspath(tok_res)
            elif _is_within_root(srv_res, tok_res):
                cand = os.fspath(srv_res)
            if cand is not None and cand not in seen:
                seen.add(cand)
                out.append(cand)
    if not out:
        raise OcapError(
            "SCOPE_VIOLATION",
            f"Token {label} does not intersect server {label}",
        )
    return tuple(out)


def build_safe_executor(
    mode: str = "safe-local",
    audit_log: str | os.PathLike[str] | None = None,
    live_git_push: bool = False,
    use_seatbelt: bool = True,
    max_write_bytes: int = DEFAULT_MAX_WRITE_BYTES,
    *,
    allowed_roots: Sequence[str | os.PathLike[str]] | None = None,
    allowed_repos: Sequence[str | os.PathLike[str]] | None = None,
    allowed_cwd_roots: Sequence[str | os.PathLike[str]] | None = None,
    default_timeout_ms: int = DEFAULT_TIMEOUT_MS,
    max_timeout_ms: int = MAX_TIMEOUT_MS,
    max_capture_bytes: int = DEFAULT_MAX_CAPTURE_BYTES,
    forbid_force: bool = True,
    allow_sensitive_paths: bool = False,
    audit_ledger: AuditLedger | None = None,
) -> Callable[..., dict[str, Any]]:
    """Build a fail-closed executor callable for ``CapServer(..., executor=...)``.

    Unsupported effects raise ``OcapError("SCOPE_VIOLATION", ...)``.
    """
    if type(mode) is not str or mode not in VALID_EXECUTOR_MODES:
        raise ValueError(
            f"Unsupported executor mode {mode!r}; expected one of {sorted(VALID_EXECUTOR_MODES)}"
        )
    is_live_git = _validate_bool_field(live_git_push, "live_git_push")
    sb_enabled = _validate_bool_field(use_seatbelt, "use_seatbelt")
    write_cap = _validate_nonneg_int(max_write_bytes, "max_write_bytes")
    max_to = _validate_positive_int(max_timeout_ms, "max_timeout_ms")
    def_to = _validate_positive_int(default_timeout_ms, "default_timeout_ms", max_value=max_to)
    cap_bytes = _validate_nonneg_int(max_capture_bytes, "max_capture_bytes", max_value=_TX_MAX_CAPTURE_BYTES)
    force_blocked = _validate_bool_field(forbid_force, "forbid_force")
    allow_sens = _validate_bool_field(allow_sensitive_paths, "allow_sensitive_paths")

    pre_roots: tuple[str, ...] | None = None
    if allowed_roots is not None:
        normalized = _normalize_root_list(allowed_roots, label="allowed_roots")
        pre_roots = tuple(os.fspath(resolved) for _, resolved in normalized)

    pre_cwd_roots: tuple[str, ...] | None = None
    if allowed_cwd_roots is not None:
        normalized_cwd = _normalize_root_list(allowed_cwd_roots, label="allowed_cwd_roots")
        pre_cwd_roots = tuple(os.fspath(resolved) for _, resolved in normalized_cwd)

    pre_repos: tuple[str, ...] | None = None
    if allowed_repos is not None:
        normalized_repos = _normalize_root_list(allowed_repos, label="allowed_repos")
        pre_repos = tuple(os.fspath(resolved) for _, resolved in normalized_repos)

    if audit_log is not None and audit_ledger is not None:
        raise ValueError("Specify at most one of audit_log or audit_ledger")
    ledger = audit_ledger if audit_ledger is not None else (AuditLedger(audit_log) if audit_log is not None else None)

    def _executor(
        effect: str,
        request: dict[str, Any],
        *,
        spec: CapabilitySpec | None = None,
    ) -> dict[str, Any]:
        req_summary = _summarize_request(effect if type(effect) is str else "", request)
        try:
            if type(effect) is not str:
                raise OcapError("SCOPE_VIOLATION", f"Invalid effect type: {type(effect).__name__}")
            if type(request) is not dict:
                raise OcapError("SCOPE_VIOLATION", "Executor request must be a dict")

            if mode == "none":
                result: dict[str, Any] = {
                    "ok": True,
                    "effect": effect,
                    "mode": "none",
                    "dry_run": True,
                    "executed": False,
                }
            elif effect not in SUPPORTED_SAFE_EFFECTS:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"Effect not permitted by {mode} executor: {effect!r}",
                )
            elif effect == "fs.write":
                spec_fs_roots = (
                    spec.allowed_roots
                    if spec is not None and spec.effect == "fs.write"
                    else None
                )
                effective_fs_roots = _intersect_root_lists(
                    pre_roots, spec_fs_roots, label="allowed_roots"
                )
                roots_for_write = (
                    effective_fs_roots
                    if effective_fs_roots is not None
                    else _resolve_unscoped_write_root(request, allow_sensitive=allow_sens)
                )
                result = execute_fs_write(
                    request,
                    roots_for_write,
                    max_write_bytes=write_cap,
                    allow_sensitive=allow_sens,
                )
            elif effect == "shell.exec":
                spec_cwd_roots = (
                    spec.allowed_cwd_roots
                    if spec is not None and spec.effect == "shell.exec"
                    else None
                )
                effective_cwd_roots = _intersect_root_lists(
                    pre_cwd_roots, spec_cwd_roots, label="allowed_cwd_roots"
                )
                if effective_cwd_roots is None or not effective_cwd_roots:
                    raise OcapError(
                        "SCOPE_VIOLATION",
                        "shell.exec requires explicit allowed_cwd_roots on server or capability token",
                    )
                result = execute_shell_exec(
                    request,
                    default_timeout_ms=def_to,
                    max_timeout_ms=max_to,
                    default_max_capture_bytes=cap_bytes,
                    max_capture_bytes=cap_bytes,
                    use_seatbelt=sb_enabled,
                    cwd_roots=effective_cwd_roots,
                    allow_sensitive=allow_sens,
                )
            elif effect == "git.push":
                spec_remotes = (
                    spec.allowed_remotes
                    if spec is not None and spec.effect == "git.push"
                    else None
                )
                spec_branches = (
                    spec.allowed_branches
                    if spec is not None and spec.effect == "git.push"
                    else None
                )
                spec_forbid_force = force_blocked or (
                    spec.forbid_force
                    if spec is not None and spec.effect == "git.push"
                    else False
                )
                result = execute_git_push(
                    request,
                    forbid_force=spec_forbid_force,
                    live=is_live_git,
                    allowed_remotes=spec_remotes,
                    allowed_branches=spec_branches,
                    allowed_repos=pre_repos,
                    timeout_ms=def_to,
                    max_capture_bytes=cap_bytes,
                    use_seatbelt=sb_enabled,
                )
            else:
                raise OcapError(
                    "SCOPE_VIOLATION",
                    f"Effect not permitted by {mode} executor: {effect!r}",
                )
        except OcapError as exc:
            if ledger is not None:
                ledger.append(
                    {
                        "event": "execute",
                        "mode": mode,
                        "effect": effect if type(effect) is str else str(effect),
                        "status": "denied",
                        "error_code": exc.code,
                        "reason": exc.message,
                        "request": req_summary,
                    }
                )
            raise
        except Exception as exc:
            if ledger is not None:
                ledger.append(
                    {
                        "event": "execute",
                        "mode": mode,
                        "effect": effect if type(effect) is str else str(effect),
                        "status": "error",
                        "error_code": type(exc).__name__,
                        "reason": str(exc),
                        "request": req_summary,
                    }
                )
            raise

        if ledger is not None:
            result_summary: dict[str, Any] = {
                "ok": bool(result.get("ok")),
            }
            for k in (
                "path",
                "bytes_written",
                "sha256",
                "mode",
                "returncode",
                "timed_out",
                "isolation_level",
                "duration_ms",
                "dry_run",
                "executed",
                "remote",
                "branch",
                "refspecs",
            ):
                if k in result:
                    result_summary[k] = result[k]
            ledger.append(
                {
                    "event": "execute",
                    "mode": mode,
                    "effect": effect,
                    "status": "ok" if result.get("ok") else "failed",
                    "request": req_summary,
                    "result": result_summary,
                }
            )
        return result

    return _executor


__all__ = [
    "AuditLedger",
    "DEFAULT_MAX_CAPTURE_BYTES",
    "DEFAULT_MAX_WRITE_BYTES",
    "DEFAULT_TIMEOUT_MS",
    "GENESIS_HASH",
    "MAX_TIMEOUT_MS",
    "SUPPORTED_SAFE_EFFECTS",
    "VALID_EXECUTOR_MODES",
    "build_safe_executor",
    "execute_fs_write",
    "execute_git_push",
    "execute_shell_exec",
    "verify_audit_log",
]
