"""Transactional APFS-COW + macOS Seatbelt command execution.

Zero external dependencies; Python 3.11+ standard library only.
All timeouts, durations, and byte deltas use exact integer arithmetic.
"""

from __future__ import annotations

import errno
import fcntl
import fnmatch
import hashlib
import json
import os
import secrets
import select
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import unicodedata
from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .policy import (
    _NON_SENSITIVE_ENV_TEMPLATES,
    _SENSITIVE_BASENAMES,
    _SENSITIVE_DIRS,
    _SENSITIVE_GIT_ENTRIES,
    PathDecision,
    _fold_name,
    classify_sensitive_touch,
    has_secret_like_content,
    is_env_template_path,
    is_sensitive_path as _is_sensitive_path,
)

_ACTIVE_COPY_SHA256: ContextVar[str | None] = ContextVar("_ACTIVE_COPY_SHA256", default=None)
_ACTIVE_WRITE_ROOT: ContextVar[str | None] = ContextVar("_ACTIVE_WRITE_ROOT", default=None)
_ACTIVE_COPY_REQUIRE_SINGLE_LINK: ContextVar[bool] = ContextVar(
    "_ACTIVE_COPY_REQUIRE_SINGLE_LINK", default=False
)

SANDBOX_EXEC_PATH = "/usr/bin/sandbox-exec"
DEFAULT_TIMEOUT_MS = 30_000
MAX_CAPTURE_BYTES = 16 * 1024 * 1024
MAX_TEMPLATE_SCAN_BYTES = 256 * 1024
_TELEMETRY_META_ALLOWED_KEYS = frozenset(
    {"override_decision", "guard_bypassed", "second_correction_needed"}
)
POLL_SLICE_MS = 50
EXIT_DRAIN_MS = 20
REAP_WAIT_SECONDS = 2
COPY_CHUNK_BYTES = 65_536
_MAX_READ_CHUNKS_PER_TICK = 16

VALID_NETWORK_MODES = frozenset({"deny", "allow"})
VALID_DRIFT_MODES = frozenset({"whole", "touched"})
VALID_ISOLATION_LEVELS = frozenset(
    {
        "seatbelt_apfs_cow",
        "seatbelt_copy",
        "unsandboxed_copy",
        "seatbelt_direct",
    }
)
SEATBELT_ISOLATION_LEVELS = frozenset(
    {
        "seatbelt_apfs_cow",
        "seatbelt_copy",
        "seatbelt_direct",
    }
)

_SYSTEM_READ_SUBPATHS: tuple[str, ...] = (
    "/usr",
    "/bin",
    "/sbin",
    "/lib",
    "/System",
    "/Library",
    "/opt/homebrew",
    "/private/etc",
    "/etc",
    "/dev",
)

_SAFE_MACH_SERVICES: tuple[str, ...] = (
    "com.apple.system.logger",
    "com.apple.trustd",
)

_SYSTEM_DENY_READ_SUBPATHS: tuple[str, ...] = (
    "/Library/Keychains",
)

_STRIPPED_ENV_EXACT: frozenset[str] = frozenset(
    {
        "DATABASE_URL",
        "PRIVATE_KEY",
        "API_KEY",
        "SECRET_KEY",
        "ACCESS_KEY",
        "TOKEN",
        "SECRET",
        "PASSWORD",
        "PASSWD",
        "AUTH",
        "SSH_AUTH_SOCK",
        "SSH_AGENT_PID",
        "GPG_AGENT_INFO",
        "PIP_INDEX_URL",
        "PIP_EXTRA_INDEX_URL",
        "PIP_CONFIG_FILE",
        "UV_INDEX_URL",
        "UV_EXTRA_INDEX_URL",
        "DOCKER_HOST",
        "DOCKER_CERT_PATH",
        "DOCKER_CONFIG",
        "KUBECONFIG",
        "PYTHONSTARTUP",
        "REDIS_URL",
        "MONGO_URI",
        "MONGODB_URI",
        "MYSQL_PWD",
        "PGPASSWORD",
        "NETRC",
        "GOOGLE_APPLICATION_CREDENTIALS",
        "NPM_TOKEN",
    }
)

_STRIPPED_ENV_PREFIXES: tuple[str, ...] = (
    "AWS_",
    "ANTHROPIC_",
    "OPENAI_",
    "GEMINI_",
    "GOOGLE_API_",
    "GH_",
    "GITHUB_",
    "GITLAB_",
    "PYPI_",
    "TWINE_",
    "NPM_CONFIG_",
    "AZURE_",
    "GCP_",
    "GCLOUD_",
    "CLOUDSDK_",
    "VAULT_",
    "KUBE_",
    "DYLD_",
    "LD_",
    "SSH_AUTH",
    "SSH_AGENT",
    "HF_",
    "HUGGINGFACE_",
    "HUGGING_FACE_",
    "OPENROUTER_",
    "COHERE_",
    "MISTRAL_",
    "GROQ_",
    "DEEPSEEK_",
    "XAI_",
    "PERPLEXITY_",
    "REPLICATE_",
    "WANDB_",
    "STRIPE_",
    "TWILIO_",
    "SENDGRID_",
    "SLACK_",
    "DISCORD_",
    "CARGO_REGISTRIES_",
    "CARGO_REGISTRY_",
    "BONFIRE_",
    "SECRET_",
    "TOKEN_",
    "PASSWORD_",
    "PASSWD_",
    "AUTH_",
    "CREDENTIAL_",
    "CREDENTIALS_",
    "PRIVATE_KEY_",
    "API_KEY_",
)

_STRIPPED_ENV_SUFFIXES: tuple[str, ...] = (
    "_KEY",
    "_TOKEN",
    "_SECRET",
    "_PASSWORD",
    "_PASS",
    "_PASSWD",
    "_PWD",
    "_APIKEY",
    "_WEBHOOK",
    "_WEBHOOK_URL",
    "_DSN",
    "_CONN_STR",
    "_CONNECTION_STRING",
    "_ACCESS_KEY_ID",
    "_SECRET_KEY_ID",
    "_AUTH",
    "_AUTH_SOCK",
    "_PRIVATE_KEY",
)

_STRIPPED_ENV_SUBSTRINGS: tuple[str, ...] = (
    "_CREDENTIAL",
    "_AUTH_",
    "_SECRET_",
    "_TOKEN_",
    "_PASSWORD_",
    "_API_KEY",
    "_PRIVATE_KEY",
    "_ACCESS_KEY",
)


def _is_sensitive_env_key(key: str) -> bool:
    """Return True if env var name matches secret, credential, or loader patterns."""
    upper = key.upper()
    if upper in _STRIPPED_ENV_EXACT:
        return True
    if upper.startswith(_STRIPPED_ENV_PREFIXES):
        return True
    if upper.endswith(_STRIPPED_ENV_SUFFIXES):
        return True
    return any(sub in upper for sub in _STRIPPED_ENV_SUBSTRINGS)


class TxError(RuntimeError):
    """Structured error raised by transactional sandbox operations."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def _now_ms() -> int:
    return time.time_ns() // 1_000_000


def _monotonic_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _default_state_dir() -> Path:
    return Path(tempfile.gettempdir()) / "agent_guard_tx"


def _resolve_state_dir(state_dir: Path | str | None) -> Path:
    base = _default_state_dir() if state_dir is None else Path(state_dir)
    return Path(os.path.realpath(os.fspath(base)))


def _validate_no_control_chars(value: str, label: str) -> str:
    if not isinstance(value, str) or not value:
        raise TxError("INVALID_POLICY", f"{label} must be a non-empty string")
    for ch in value:
        code = ord(ch)
        if code < 32 or code == 127:
            raise TxError("INVALID_POLICY", f"{label} contains forbidden control character")
    return value


def _escape_sbpl_string(value: str) -> str:
    checked = _validate_no_control_chars(value, "sandbox path")
    return checked.replace("\\", "\\\\").replace('"', '\\"')


def _is_within(path: str, root: str) -> bool:
    try:
        common = os.path.commonpath([path, root])
    except ValueError:
        return False
    return common == root


def _fold_name(segment: str) -> str:
    """Unicode NFC + casefold normalization for APFS-safe comparisons."""
    return unicodedata.normalize("NFC", segment).casefold()


def _is_within_case(path: str, root: str) -> bool:
    if sys.platform == "darwin":
        return _is_within(_fold_name(os.path.normpath(path)), _fold_name(os.path.normpath(root)))
    return _is_within(os.path.normpath(path), os.path.normpath(root))


def _same_path_case(a: str, b: str) -> bool:
    na = os.path.normpath(a)
    nb = os.path.normpath(b)
    if sys.platform == "darwin":
        return _fold_name(na) == _fold_name(nb)
    return na == nb


def _normalize_rel_posix(rel_path: str) -> list[str]:
    normalized = rel_path.replace("\\", "/")
    parts: list[str] = []
    for seg in normalized.split("/"):
        if not seg or seg == ".":
            continue
        if seg == "..":
            if parts and parts[-1] != "..":
                parts.pop()
            else:
                parts.append(seg)
        else:
            parts.append(seg)
    return parts


def _norm_rel_key(rel_path: str) -> str:
    return "/".join(_fold_name(p) for p in _normalize_rel_posix(rel_path))


def _paths_overlap_case(a_key: str, b_key: str) -> bool:
    """Return True if two normalized relative keys are equal or in an ancestor/descendant relation."""
    if not a_key or not b_key:
        return True
    return (
        a_key == b_key
        or a_key.startswith(b_key + "/")
        or b_key.startswith(a_key + "/")
    )


def _collect_symlink_resolution_keys(
    root_real: str,
    rel_path: str,
    raw_target: str,
    *,
    max_hops: int = 32,
) -> set[str]:
    """Return normalized relative keys that a symlink target resolves to or traverses through.

    Intermediate symlinks along the resolution walk are recorded so drift on any
    intermediate symlink triggers a conflict. Plain intermediate directories are
    not recorded standalone (avoiding false positives against unrelated siblings
    inside them); the resolved target key covers ancestor-directory replacement
    and descendant changes via ``_paths_overlap_case``.
    """
    keys: set[str] = set()
    link_full = os.path.normpath(os.path.join(root_real, rel_path))
    base = os.path.dirname(link_full)
    pending = raw_target
    hops = 0

    def _add_if_within(path: str) -> None:
        norm = os.path.normpath(path)
        if not _is_within_case(norm, root_real) or _same_path_case(norm, root_real):
            return
        rel = os.path.relpath(norm, root_real).replace(os.sep, "/")
        k = _norm_rel_key(rel)
        if k and not k.startswith(".."):
            keys.add(k)

    while True:
        target_norm = pending.replace("\\", "/")
        if target_norm.startswith("/"):
            cur = "/"
        else:
            cur = base
        segs = [s for s in target_norm.split("/") if s and s != "."]

        restarted = False
        for idx, seg in enumerate(segs):
            if seg == "..":
                cur = os.path.dirname(cur)
                continue
            cur = os.path.join(cur, seg)
            if _is_within_case(cur, root_real) and not _same_path_case(cur, root_real):
                try:
                    is_link = os.path.islink(cur)
                except OSError:
                    is_link = False
                if is_link:
                    _add_if_within(cur)
                    if hops >= max_hops:
                        return keys
                    try:
                        next_target = os.readlink(cur)
                    except OSError:
                        return keys
                    hops += 1
                    rest = segs[idx + 1 :]
                    base = os.path.dirname(cur)
                    if rest:
                        sep = "" if next_target.endswith("/") else "/"
                        pending = next_target + sep + "/".join(rest)
                    else:
                        pending = next_target
                    restarted = True
                    break
        if not restarted:
            _add_if_within(cur)
            break

    try:
        resolved = os.path.realpath(link_full)
    except OSError:
        resolved = ""
    if resolved:
        _add_if_within(resolved)
    return keys


def _validate_drift_mode(drift_mode: str) -> str:
    if not isinstance(drift_mode, str) or drift_mode not in VALID_DRIFT_MODES:
        raise TxError(
            "INVALID_POLICY",
            f"drift_mode must be one of {sorted(VALID_DRIFT_MODES)}, got {drift_mode!r}",
        )
    return drift_mode


def _validate_exclude_rel(exclude_rel: str | None) -> str | None:
    if exclude_rel is None:
        return None
    if not isinstance(exclude_rel, str):
        raise TxError("INVALID_POLICY", f"exclude_rel must be a string or None, got {exclude_rel!r}")
    raw = exclude_rel.replace("\\", "/").strip()
    if not raw or raw.startswith("/"):
        raise TxError("INVALID_POLICY", f"exclude_rel must be a relative path: {exclude_rel!r}")
    parts = _normalize_rel_posix(raw)
    if not parts or parts[0] == "..":
        raise TxError("INVALID_POLICY", f"exclude_rel escapes workspace: {exclude_rel!r}")
    return "/".join(parts)


@dataclass(frozen=True)
class SandboxPolicy:
    """Execution policy for a sandboxed command."""

    network: str = "deny"
    timeout_ms: int = DEFAULT_TIMEOUT_MS
    require_os_sandbox: bool = True
    allow_write_extra: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.network not in VALID_NETWORK_MODES:
            raise TxError(
                "INVALID_POLICY",
                f"network must be one of {sorted(VALID_NETWORK_MODES)}, got {self.network!r}",
            )
        if (
            not isinstance(self.timeout_ms, int)
            or isinstance(self.timeout_ms, bool)
            or self.timeout_ms <= 0
        ):
            raise TxError("INVALID_POLICY", f"timeout_ms must be a positive int, got {self.timeout_ms!r}")
        if not isinstance(self.require_os_sandbox, bool):
            raise TxError("INVALID_POLICY", "require_os_sandbox must be a bool")
        if not isinstance(self.allow_write_extra, tuple):
            raise TxError("INVALID_POLICY", "allow_write_extra must be a tuple of path strings")
        for extra in self.allow_write_extra:
            _validate_no_control_chars(extra, "allow_write_extra entry")


@dataclass(frozen=True)
class SandboxExecResult:
    """Outcome of running a command inside the sandbox."""

    returncode: int
    stdout: str
    stderr: str
    timed_out: bool
    isolation_level: str
    duration_ms: int

    def __post_init__(self) -> None:
        if self.isolation_level not in VALID_ISOLATION_LEVELS:
            raise TxError(
                "INVALID_POLICY",
                f"Invalid isolation_level: {self.isolation_level!r}",
            )
        if (
            not isinstance(self.duration_ms, int)
            or isinstance(self.duration_ms, bool)
            or self.duration_ms < 0
        ):
            raise TxError("INVALID_POLICY", f"duration_ms must be a non-negative int: {self.duration_ms!r}")


@dataclass
class BlastRadius:
    """Summary of filesystem changes observed between baseline and sandbox."""

    added: list[str]
    modified: list[str]
    deleted: list[str]
    permission_changes: list[str]
    symlink_changes: list[str]
    escaping_symlinks: list[str]
    sensitive_paths_touched: list[str]
    bytes_delta: int
    sensitive_deletions_allowed: list[str] = field(default_factory=list)
    sensitive_confirm_paths: list[str] = field(default_factory=list)
    template_secret_paths: list[str] = field(default_factory=list)
    policy_notices: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "added": list(self.added),
            "modified": list(self.modified),
            "deleted": list(self.deleted),
            "permission_changes": list(self.permission_changes),
            "symlink_changes": list(self.symlink_changes),
            "escaping_symlinks": list(self.escaping_symlinks),
            "sensitive_paths_touched": list(self.sensitive_paths_touched),
            "bytes_delta": self.bytes_delta,
            "sensitive_deletions_allowed": list(self.sensitive_deletions_allowed),
            "sensitive_confirm_paths": list(self.sensitive_confirm_paths),
            "template_secret_paths": list(self.template_secret_paths),
            "policy_notices": list(self.policy_notices),
        }


@dataclass
class TxSession:
    """Metadata handle for an active or finished transaction session."""

    session_id: str
    workspace: str
    sandbox_dir: str
    session_dir: str
    isolation_level: str
    created_at_ms: int
    state: str


def _dedupe_preserve_order(items: list[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


def _ancestor_literals(paths: list[str]) -> list[str]:
    ancestors: list[str] = ["/"]
    for raw in paths:
        cur = os.path.dirname(raw)
        while cur and cur != "/":
            ancestors.append(cur)
            nxt = os.path.dirname(cur)
            if nxt == cur:
                break
            cur = nxt
    return _dedupe_preserve_order(ancestors)


def _runtime_read_subpaths() -> list[str]:
    candidates = [
        os.path.realpath(sys.prefix),
        os.path.realpath(sys.base_prefix),
        os.path.dirname(os.path.realpath(sys.executable)),
    ]
    resolved = _dedupe_preserve_order([p for p in candidates if p])
    filtered: list[str] = []
    for path in resolved:
        if any(_is_within(path, sys_root) for sys_root in _SYSTEM_READ_SUBPATHS):
            continue
        filtered.append(path)
    return filtered


_SANDBOX_PROBE_CACHE: dict[tuple[str, str], bool] = {}
_REAL_GIT_BIN_DIR_CACHE: dict[str, str | None] = {}


def _is_sandbox_exec_usable() -> bool:
    cache_key = (sys.platform, SANDBOX_EXEC_PATH)
    cached = _SANDBOX_PROBE_CACHE.get(cache_key)
    if cached is not None:
        return cached
    if not (os.path.isfile(SANDBOX_EXEC_PATH) and os.access(SANDBOX_EXEC_PATH, os.X_OK)):
        _SANDBOX_PROBE_CACHE[cache_key] = False
        return False
    probe_profile = "(version 1)\n(allow default)\n"
    try:
        proc = subprocess.run(
            [SANDBOX_EXEC_PATH, "-p", probe_profile, "/usr/bin/true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            stdin=subprocess.DEVNULL,
            check=False,
            timeout=REAP_WAIT_SECONDS,
        )
    except (OSError, subprocess.SubprocessError):
        _SANDBOX_PROBE_CACHE[cache_key] = False
        return False
    ok = proc.returncode == 0
    _SANDBOX_PROBE_CACHE[cache_key] = ok
    return ok


def _resolve_real_git_bin_dir() -> str | None:
    """Resolve real git binary directory on macOS to bypass the slow xcrun shim inside Seatbelt."""
    if sys.platform != "darwin":
        return None
    if "darwin" in _REAL_GIT_BIN_DIR_CACHE:
        return _REAL_GIT_BIN_DIR_CACHE["darwin"]
    bin_dir: str | None = None
    try:
        proc = subprocess.run(
            ["/usr/bin/xcrun", "--find", "git"],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            stdin=subprocess.DEVNULL,
            text=True,
            check=False,
            timeout=2,
        )
        if proc.returncode == 0:
            git_path = proc.stdout.strip()
            if git_path and os.path.isfile(git_path):
                bin_dir = os.path.dirname(os.path.realpath(git_path))
    except (OSError, subprocess.SubprocessError):
        bin_dir = None
    _REAL_GIT_BIN_DIR_CACHE["darwin"] = bin_dir
    return bin_dir


def _developer_read_support() -> tuple[list[str], list[str], list[str]]:
    """Return minimal (literals, read_subpaths, exec_map_subpaths) for macOS xcrun/git shims."""
    if sys.platform != "darwin":
        return [], [], []
    literals: list[str] = []
    subpaths: list[str] = []
    for link in (
        "/var/select/developer_dir",
        "/private/var/select/developer_dir",
        "/var/select/sh",
        "/private/var/select/sh",
    ):
        if os.path.lexists(link):
            literals.append(link)
    dev_link = "/private/var/select/developer_dir"
    if os.path.lexists(dev_link):
        dev_real = os.path.realpath(dev_link)
        if dev_real and dev_real != "/":
            if dev_real.endswith(".app/Contents/Developer"):
                subpaths.append(os.path.dirname(dev_real))
            else:
                subpaths.append(dev_real)
    real_git_dir = _resolve_real_git_bin_dir()
    if real_git_dir and real_git_dir != "/":
        subpaths.append(real_git_dir)
    literals = _dedupe_preserve_order(literals)
    subpaths = _dedupe_preserve_order(
        [p for p in subpaths if not any(_is_within(p, sys_root) for sys_root in _SYSTEM_READ_SUBPATHS)]
    )
    return literals, subpaths, list(subpaths)


def _build_seatbelt_profile(
    sandbox_real: str,
    home_real: str,
    tmp_real: str,
    policy: SandboxPolicy,
    *,
    deny_write_paths: tuple[str, ...] = (),
) -> str:
    extra_write_reals = _dedupe_preserve_order(
        [os.path.realpath(p) for p in policy.allow_write_extra]
    )
    for label, path in (
        ("sandbox_dir", sandbox_real),
        ("home_dir", home_real),
        ("tmp_dir", tmp_real),
    ):
        if os.path.normpath(path) == "/":
            raise TxError("INVALID_POLICY", f"{label} cannot be filesystem root '/'")
    for extra in extra_write_reals:
        if os.path.normpath(extra) == "/":
            raise TxError("INVALID_POLICY", "allow_write_extra cannot contain filesystem root '/'")

    runtime_reads = _runtime_read_subpaths()
    dev_literals, dev_reads, dev_execs = _developer_read_support()
    read_subpaths = _dedupe_preserve_order(
        list(_SYSTEM_READ_SUBPATHS)
        + runtime_reads
        + dev_reads
        + [sandbox_real, home_real, tmp_real]
        + extra_write_reals
    )
    exec_map_subpaths = _dedupe_preserve_order(
        list(_SYSTEM_READ_SUBPATHS)
        + runtime_reads
        + dev_execs
        + [sandbox_real, home_real, tmp_real]
        + extra_write_reals
    )
    write_subpaths = _dedupe_preserve_order([sandbox_real, tmp_real, home_real] + extra_write_reals)
    metadata_literals = _ancestor_literals(read_subpaths + dev_literals)

    lines: list[str] = [
        "(version 1)",
        "(deny default)",
        "(allow process-fork)",
        "(allow process-exec)",
        "(allow signal (target self))",
        "(allow signal (target same-sandbox))",
        "(allow process-info* (target same-sandbox))",
        "(allow sysctl-read)",
    ]

    if _SAFE_MACH_SERVICES:
        lines.append("(allow mach-lookup")
        for svc in _SAFE_MACH_SERVICES:
            lines.append(f'  (global-name "{_escape_sbpl_string(svc)}")')
        lines.append(")")

    lines.append("(allow file-read-metadata")
    for lit in metadata_literals:
        lines.append(f'  (literal "{_escape_sbpl_string(lit)}")')
    lines.append(")")

    lines.append("(allow file-read*")
    lines.append('  (literal "/")')
    for lit in dev_literals:
        lines.append(f'  (literal "{_escape_sbpl_string(lit)}")')
    for sub in read_subpaths:
        lines.append(f'  (subpath "{_escape_sbpl_string(sub)}")')
    lines.append(")")

    if _SYSTEM_DENY_READ_SUBPATHS:
        lines.append("(deny file-read*")
        for sub in _SYSTEM_DENY_READ_SUBPATHS:
            lines.append(f'  (subpath "{_escape_sbpl_string(sub)}")')
        lines.append(")")

    lines.append("(allow file-map-executable")
    for sub in exec_map_subpaths:
        lines.append(f'  (subpath "{_escape_sbpl_string(sub)}")')
    lines.append(")")

    lines.append("(allow file-write*")
    for sub in write_subpaths:
        lines.append(f'  (subpath "{_escape_sbpl_string(sub)}")')
    lines.append('  (literal "/dev/null")')
    lines.append(")")

    if deny_write_paths:
        deny_reals = _dedupe_preserve_order([os.path.realpath(p) for p in deny_write_paths if p])
        lines.append("(deny file-write*")
        for dp in deny_reals:
            if os.path.normpath(dp) == "/":
                continue
            lines.append(f'  (literal "{_escape_sbpl_string(dp)}")')
        lines.append(")")

    if policy.network == "allow":
        lines.append("(allow network*)")
    else:
        lines.append("(deny network*)")

    return "\n".join(lines) + "\n"


def _kill_process_group(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        pass


def _append_capped(buf: bytearray, chunk: bytes) -> None:
    if len(buf) >= MAX_CAPTURE_BYTES:
        return
    remaining = MAX_CAPTURE_BYTES - len(buf)
    buf.extend(chunk[:remaining])


def _read_nonblocking(fd: int, buf: bytearray, *, max_chunks: int = _MAX_READ_CHUNKS_PER_TICK) -> bool:
    """Read available bytes from fd (bounded per call). Returns True if EOF or fatal error reached."""
    chunks = 0
    while chunks < max_chunks:
        try:
            chunk = os.read(fd, COPY_CHUNK_BYTES)
        except BlockingIOError:
            return False
        except OSError as exc:
            if exc.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                return False
            return True
        if not chunk:
            return True
        _append_capped(buf, chunk)
        chunks += 1
    return False


def _close_fd_quiet(fd: int) -> None:
    try:
        os.close(fd)
    except OSError:
        pass


def _normalize_command(cmd: list[str] | str, shell: bool) -> list[str]:
    if shell:
        if isinstance(cmd, str) and "\x00" not in cmd:
            return ["/bin/sh", "-c", cmd]
        if (
            isinstance(cmd, list)
            and cmd
            and all(isinstance(part, str) and "\x00" not in part for part in cmd)
        ):
            return ["/bin/sh", "-c", " ".join(cmd)]
        raise TxError("INVALID_POLICY", "With shell=True, cmd must be a NUL-free string or non-empty list of NUL-free strings")
    if (
        not isinstance(cmd, list)
        or not cmd
        or not all(isinstance(part, str) and "\x00" not in part for part in cmd)
        or not cmd[0]
    ):
        raise TxError("INVALID_POLICY", "With shell=False, cmd must be a non-empty list of NUL-free strings with a non-empty executable")
    return list(cmd)


def run_sandboxed_command(
    sandbox_dir: Path,
    cmd: list[str] | str,
    policy: SandboxPolicy,
    *,
    env_extra: dict[str, str] | None = None,
    shell: bool = False,
    home_dir: Path | None = None,
    tmp_dir: Path | None = None,
    isolation_level_hint: str | None = None,
    _deny_write_paths: tuple[str, ...] = (),
) -> SandboxExecResult:
    """Run a command inside sandbox_dir under the given SandboxPolicy."""
    if not isinstance(policy, SandboxPolicy):
        raise TxError("INVALID_POLICY", "policy must be a SandboxPolicy instance")
    if isolation_level_hint is not None and isolation_level_hint not in VALID_ISOLATION_LEVELS:
        raise TxError("INVALID_POLICY", f"Invalid isolation_level_hint: {isolation_level_hint!r}")

    argv = _normalize_command(cmd, shell)
    sandbox_real = os.path.realpath(os.fspath(sandbox_dir))
    if not os.path.isdir(sandbox_real):
        raise TxError("INVALID_POLICY", f"sandbox_dir does not exist or is not a directory: {sandbox_real}")

    use_seatbelt = _is_sandbox_exec_usable()
    if policy.require_os_sandbox and not use_seatbelt:
        raise TxError("SANDBOX_UNAVAILABLE", f"macOS Seatbelt ({SANDBOX_EXEC_PATH}) is unavailable or unusable")

    ephemeral_dirs: list[Path] = []
    profile_path: Path | None = None
    try:
        if home_dir is None:
            created_home = Path(tempfile.mkdtemp(prefix="ag_tx_home_"))
            ephemeral_dirs.append(created_home)
            home_real = os.path.realpath(os.fspath(created_home))
        else:
            os.makedirs(home_dir, exist_ok=True)
            home_real = os.path.realpath(os.fspath(home_dir))

        if tmp_dir is None:
            created_tmp = Path(tempfile.mkdtemp(prefix="ag_tx_tmp_"))
            ephemeral_dirs.append(created_tmp)
            tmp_real = os.path.realpath(os.fspath(created_tmp))
        else:
            os.makedirs(tmp_dir, exist_ok=True)
            tmp_real = os.path.realpath(os.fspath(tmp_dir))

        if use_seatbelt:
            profile_dir = Path(tempfile.mkdtemp(prefix="ag_tx_sb_"))
            ephemeral_dirs.append(profile_dir)
            profile_path = profile_dir / "policy.sb"
            profile_text = _build_seatbelt_profile(
                sandbox_real,
                home_real,
                tmp_real,
                policy,
                deny_write_paths=_deny_write_paths,
            )
            profile_path.write_text(profile_text, encoding="utf-8")
            launch_argv = [SANDBOX_EXEC_PATH, "-f", os.path.realpath(os.fspath(profile_path))] + argv
            if isolation_level_hint in SEATBELT_ISOLATION_LEVELS:
                isolation_level = isolation_level_hint
            else:
                isolation_level = "seatbelt_direct"
        else:
            launch_argv = argv
            isolation_level = "unsandboxed_copy"

        env = {k: v for k, v in os.environ.items() if not _is_sensitive_env_key(k)}
        env["HOME"] = home_real
        env["TMPDIR"] = tmp_real
        env["TEMP"] = tmp_real
        env["TMP"] = tmp_real
        env["XDG_CONFIG_HOME"] = os.path.join(home_real, ".config")
        env["GIT_CONFIG_NOSYSTEM"] = "1"
        env["GIT_CONFIG_GLOBAL"] = "/dev/null"
        if use_seatbelt:
            real_git_dir = _resolve_real_git_bin_dir()
            if real_git_dir:
                cur_path = env.get("PATH", "/usr/bin:/bin")
                parts = [p for p in cur_path.split(os.pathsep) if p]
                if not parts or parts[0] != real_git_dir:
                    env["PATH"] = os.pathsep.join([real_git_dir] + [p for p in parts if p != real_git_dir])
        if env_extra:
            for key, val in env_extra.items():
                if not isinstance(key, str) or not isinstance(val, str):
                    raise TxError("INVALID_POLICY", "env_extra keys and values must be strings")
                if not key or "=" in key or "\x00" in key or "\x00" in val:
                    raise TxError("INVALID_POLICY", f"Invalid env_extra entry for key {key!r}")
                env[key] = val

        start_ns = time.monotonic_ns()
        deadline_ns = start_ns + policy.timeout_ms * 1_000_000

        try:
            proc = subprocess.Popen(
                launch_argv,
                cwd=sandbox_real,
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                start_new_session=True,
                close_fds=True,
            )
        except OSError as exc:
            if use_seatbelt and policy.require_os_sandbox:
                raise TxError("SANDBOX_UNAVAILABLE", f"Failed to start sandbox-exec: {exc}") from exc
            raise TxError("INVALID_POLICY", f"Failed to spawn command: {exc}") from exc

        stdout_buf = bytearray()
        stderr_buf = bytearray()
        timed_out = False
        returncode: int | None = None

        open_fds: dict[int, bytearray] = {}
        poller = select.poll()
        if proc.stdout is not None:
            fd_out = proc.stdout.fileno()
            os.set_blocking(fd_out, False)
            open_fds[fd_out] = stdout_buf
            poller.register(fd_out, select.POLLIN | select.POLLHUP | select.POLLERR)
        if proc.stderr is not None:
            fd_err = proc.stderr.fileno()
            os.set_blocking(fd_err, False)
            open_fds[fd_err] = stderr_buf
            poller.register(fd_err, select.POLLIN | select.POLLHUP | select.POLLERR)

        try:
            while open_fds:
                remaining_ns = deadline_ns - time.monotonic_ns()
                if remaining_ns <= 0:
                    timed_out = True
                    break

                wait_ms = (remaining_ns + 999_999) // 1_000_000
                if wait_ms > POLL_SLICE_MS:
                    wait_ms = POLL_SLICE_MS
                if wait_ms < 1:
                    wait_ms = 1

                events = poller.poll(wait_ms)
                for fd, event_mask in events:
                    buf = open_fds.get(fd)
                    if buf is None:
                        continue
                    eof = _read_nonblocking(fd, buf)
                    if eof or (event_mask & (select.POLLHUP | select.POLLERR)):
                        # Final bounded drain before closing on HUP/ERR.
                        while not eof and time.monotonic_ns() < deadline_ns:
                            eof = _read_nonblocking(fd, buf)
                            if not eof and len(buf) >= MAX_CAPTURE_BYTES:
                                break
                        try:
                            poller.unregister(fd)
                        except KeyError:
                            pass
                        open_fds.pop(fd, None)

                if proc.poll() is not None and open_fds:
                    # Parent exited; drain briefly then terminate any lingering child holding pipes.
                    for fd, buf in list(open_fds.items()):
                        if _read_nonblocking(fd, buf):
                            try:
                                poller.unregister(fd)
                            except KeyError:
                                pass
                            open_fds.pop(fd, None)
                    if open_fds:
                        poller.poll(EXIT_DRAIN_MS)
                        for fd, buf in list(open_fds.items()):
                            _read_nonblocking(fd, buf)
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
                    if wait_ms > POLL_SLICE_MS:
                        wait_ms = POLL_SLICE_MS
                    select.poll().poll(wait_ms)

            # Always kill any remaining processes in the sandbox process group.
            _kill_process_group(proc.pid)

            try:
                returncode = proc.wait(timeout=REAP_WAIT_SECONDS)
            except subprocess.TimeoutExpired:
                _kill_process_group(proc.pid)
                returncode = proc.wait(timeout=REAP_WAIT_SECONDS)

            for fd, buf in list(open_fds.items()):
                _read_nonblocking(fd, buf)
                open_fds.pop(fd, None)
        finally:
            if returncode is None:
                _kill_process_group(proc.pid)
                try:
                    proc.wait(timeout=REAP_WAIT_SECONDS)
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

        return SandboxExecResult(
            returncode=returncode,
            stdout=stdout_buf.decode("utf-8", errors="replace"),
            stderr=stderr_buf.decode("utf-8", errors="replace"),
            timed_out=timed_out,
            isolation_level=isolation_level,
            duration_ms=duration_ms,
        )
    finally:
        for temp_dir in ephemeral_dirs:
            _rmtree_force(temp_dir)


def _rmtree_force(path: Path | str) -> None:
    target = os.fspath(path)
    if not os.path.lexists(target):
        return
    if os.path.islink(target):
        os.unlink(target)
        return
    target_real = os.path.realpath(target)

    retrying: set[str] = set()

    def _on_error(func: Any, fpath: str, exc_info: Any) -> None:
        # Chmod parent directory first so child chmod/lstat/unlink succeed on chmod 400/000 dirs.
        parent = os.path.dirname(fpath)
        if parent and _is_within_case(os.path.realpath(parent), target_real):
            try:
                os.chmod(parent, 0o700)
            except OSError:
                pass
        if not os.path.islink(fpath):
            try:
                os.chmod(fpath, 0o700)
            except OSError:
                pass
        if func in (os.open, os.scandir, os.listdir, os.lstat, os.stat):
            if fpath in retrying:
                raise exc_info[1]
            retrying.add(fpath)
            try:
                if os.path.lexists(fpath):
                    if os.path.islink(fpath) or not os.path.isdir(fpath):
                        os.unlink(fpath)
                    else:
                        shutil.rmtree(fpath, onerror=_on_error)
                return
            finally:
                retrying.discard(fpath)
        func(fpath)

    shutil.rmtree(target, onerror=_on_error)


def _find_child_ci(directory: str, name_lower: str) -> str | None:
    try:
        with os.scandir(directory) as it:
            for entry in it:
                if entry.name.lower() == name_lower:
                    return entry.path
    except OSError:
        return None
    return None


def _norm_exact_rel_key(rel_posix: str) -> str:
    parts = [seg for seg in rel_posix.split("/") if seg and seg != "."]
    return "/".join(_fold_name(p) for p in parts)


def _is_rel_excluded(rel_posix: str, excluded_key: str | None) -> bool:
    if not excluded_key:
        return False
    rel_key = _norm_exact_rel_key(rel_posix)
    return rel_key == excluded_key or rel_key.startswith(excluded_key + "/")


def _check_single_git_entry(
    workspace_real: str,
    git_path: str,
    *,
    allow_in_workspace_gitfile: bool,
    exclude_rel: str | None = None,
) -> None:
    rel_git = os.path.relpath(git_path, workspace_real).replace(os.sep, "/")
    if os.path.islink(git_path):
        raw_target = os.readlink(git_path)
        if _symlink_escapes(workspace_real, rel_git, raw_target):
            target_real = os.path.realpath(git_path)
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f"{rel_git} symlink escapes workspace ({raw_target!r} -> {target_real})",
            )

    if os.path.isfile(git_path):
        snippet = ""
        try:
            with open(git_path, "r", encoding="utf-8", errors="replace") as fh:
                snippet = fh.read(512).strip()
        except OSError:
            pass
        if not allow_in_workspace_gitfile:
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f"{rel_git} is a file (linked worktree or submodule: {snippet!r})",
            )
        gitdir_val = ""
        if snippet.lower().startswith("gitdir:"):
            gitdir_val = snippet.split(":", 1)[1].strip()
        if not gitdir_val or os.path.isabs(gitdir_val):
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f"Nested gitdir escapes or is ambiguous: {rel_git} ({snippet!r})",
            )
        parent_dir = os.path.dirname(git_path)
        rel_parent = os.path.relpath(parent_dir, workspace_real).replace(os.sep, "/")
        if rel_parent == ".":
            rel_parent = ""
        if _relative_escapes_root(rel_parent, gitdir_val):
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f"Nested gitdir climbs above workspace root: {rel_git} ({snippet!r})",
            )
        lexical = os.path.normpath(os.path.join(parent_dir, gitdir_val))
        resolved = os.path.realpath(lexical)
        if not _is_within_case(lexical, workspace_real) or not _is_within_case(resolved, workspace_real):
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f"Nested gitdir escapes workspace: {rel_git} ({snippet!r})",
            )
        return

    if not os.path.isdir(git_path):
        return

    commondir = _find_child_ci(git_path, "commondir")
    if commondir is not None and os.path.lexists(commondir):
        raise TxError(
            "LINKED_GIT_UNSAFE",
            f"{rel_git}/commondir detected; refusing to clone linked repository",
        )

    objects_dir = _find_child_ci(git_path, "objects")
    if objects_dir is not None and os.path.isdir(objects_dir):
        info_dir = _find_child_ci(objects_dir, "info")
        if info_dir is not None and os.path.isdir(info_dir):
            alternates = _find_child_ci(info_dir, "alternates")
            if alternates is not None and os.path.lexists(alternates):
                raise TxError(
                    "LINKED_GIT_UNSAFE",
                    f"{rel_git}/objects/info/alternates detected; refusing to clone repository with shared object store",
                )

    excluded_key = _norm_exact_rel_key(exclude_rel) if exclude_rel else None

    def _walk_onerror(err: OSError) -> None:
        raise TxError("SNAPSHOT_UNREADABLE", f"Cannot traverse git metadata directory: {err}") from err

    for dirpath, dirnames, filenames in os.walk(
        git_path, topdown=True, followlinks=False, onerror=_walk_onerror
    ):
        kept_dirs: list[str] = []
        for d in list(dirnames):
            full_d = os.path.join(dirpath, d)
            rel_d = os.path.relpath(full_d, workspace_real).replace(os.sep, "/")
            if _is_rel_excluded(rel_d, excluded_key):
                continue
            if os.path.islink(full_d):
                raw_target = os.readlink(full_d)
                if _symlink_escapes(workspace_real, rel_d, raw_target):
                    target_real = os.path.realpath(full_d)
                    raise TxError(
                        "LINKED_GIT_UNSAFE",
                        f"Git metadata symlink escapes workspace: {rel_d} -> {target_real}",
                    )
                continue
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for name in filenames:
            full = os.path.join(dirpath, name)
            rel = os.path.relpath(full, workspace_real).replace(os.sep, "/")
            if _is_rel_excluded(rel, excluded_key):
                continue
            if os.path.islink(full):
                raw_target = os.readlink(full)
                if _symlink_escapes(workspace_real, rel, raw_target):
                    target_real = os.path.realpath(full)
                    raise TxError(
                        "LINKED_GIT_UNSAFE",
                        f"Git metadata symlink escapes workspace: {rel} -> {target_real}",
                    )


def _check_git_safety(
    workspace_real: str,
    *,
    allow_linked_worktree: bool = False,
    exclude_rel: str | None = None,
) -> bool:
    """Validate git metadata safety; return True when a root linked-worktree .git file is allowed."""
    root_gitfile_allowed = False
    root_git = _find_child_ci(workspace_real, ".git")
    if root_git is not None:
        if (
            allow_linked_worktree
            and not os.path.islink(root_git)
            and os.path.isfile(root_git)
        ):
            root_gitfile_allowed = True
        else:
            _check_single_git_entry(
                workspace_real,
                root_git,
                allow_in_workspace_gitfile=False,
                exclude_rel=exclude_rel,
            )

    excluded_key = _norm_exact_rel_key(exclude_rel) if exclude_rel else None

    def _walk_onerror(err: OSError) -> None:
        raise TxError("SNAPSHOT_UNREADABLE", f"Cannot traverse workspace during git safety check: {err}") from err

    # Also check nested .git entries (submodules / subrepos) without descending into root .git
    # or an excluded nested state_dir (so one session's chmod 000 dir cannot block tx_begin).
    for dirpath, dirnames, filenames in os.walk(
        workspace_real, topdown=True, followlinks=False, onerror=_walk_onerror
    ):
        kept_dirs: list[str] = []
        for d in dirnames:
            if dirpath == workspace_real and d.lower() == ".git":
                continue
            rel_d = os.path.relpath(os.path.join(dirpath, d), workspace_real).replace(os.sep, "/")
            if _is_rel_excluded(rel_d, excluded_key):
                continue
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        if dirpath == workspace_real:
            continue
        for name in list(dirnames) + list(filenames):
            if name.lower() == ".git":
                nested_git = os.path.join(dirpath, name)
                _check_single_git_entry(
                    workspace_real,
                    nested_git,
                    allow_in_workspace_gitfile=True,
                    exclude_rel=exclude_rel,
                )
                if name in dirnames:
                    dirnames.remove(name)
    return root_gitfile_allowed


def _relative_escapes_root(rel_parent: str, raw_target: str) -> bool:
    """Return True if walking raw_target from rel_parent ever climbs above the root."""
    depth_parts = [p for p in rel_parent.replace("\\", "/").split("/") if p and p != "."]
    for seg in raw_target.replace("\\", "/").split("/"):
        if not seg or seg == ".":
            continue
        if seg == "..":
            if not depth_parts:
                return True
            depth_parts.pop()
        else:
            depth_parts.append(seg)
    return False


def _symlink_escapes(root_real: str, rel_path: str, raw_target: str) -> bool:
    link_full = os.path.join(root_real, rel_path)
    link_parent = os.path.dirname(link_full)
    if os.path.isabs(raw_target):
        lexical = os.path.normpath(raw_target)
        if not _is_within_case(lexical, root_real):
            return True
    else:
        rel_parent = os.path.relpath(link_parent, root_real).replace(os.sep, "/")
        if rel_parent == ".":
            rel_parent = ""
        if _relative_escapes_root(rel_parent, raw_target):
            return True
        lexical = os.path.normpath(os.path.join(link_parent, raw_target))
        if not _is_within_case(lexical, root_real):
            return True
    resolved = os.path.realpath(link_full)
    if not _is_within_case(resolved, root_real):
        return True
    return False


def _hash_file_nofollow(path: str) -> tuple[str, int] | None:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None
        digest = hashlib.sha256()
        total = 0
        while True:
            chunk = os.read(fd, COPY_CHUNK_BYTES)
            if not chunk:
                break
            digest.update(chunk)
            total += len(chunk)
        return digest.hexdigest(), total
    finally:
        _close_fd_quiet(fd)


def _symlink_resolves_to_sensitive(
    root_real: str,
    rel_path: str,
    raw_target: str,
    *,
    max_hops: int = 32,
) -> bool:
    """Return True if a symlink (or any hop in its bounded resolution chain) targets a sensitive path.

    Continues walking past non-sensitive external segments so absolute targets that
    re-enter ``root_real`` or point to external sensitive locations (e.g. ``.ssh/id_rsa``,
    ``.env``) are still flagged, while non-sensitive external symlinks (e.g.
    ``.venv/bin/python3 -> /opt/homebrew/bin/python3``) return False.
    """
    if _is_sensitive_path(rel_path):
        return True
    link_full = os.path.normpath(os.path.join(root_real, rel_path))
    base = os.path.dirname(link_full)
    pending = raw_target
    hops = 0
    visited_links: set[str] = {_fold_name(link_full)}

    while True:
        target_norm = pending.replace("\\", "/")
        cur = "/" if target_norm.startswith("/") else base
        segs = [s for s in target_norm.split("/") if s and s != "."]

        restarted = False
        for idx, seg in enumerate(segs):
            if seg == "..":
                cur = os.path.dirname(cur)
                continue
            cur = os.path.join(cur, seg)
            if not _is_within_case(cur, root_real):
                if _is_sensitive_path(cur):
                    return True
                continue
            if _same_path_case(cur, root_real):
                continue
            cur_rel = os.path.relpath(cur, root_real).replace(os.sep, "/")
            if _is_sensitive_path(cur_rel):
                return True
            try:
                is_link = os.path.islink(cur)
            except OSError:
                return True
            if is_link:
                cur_key = _fold_name(os.path.normpath(cur))
                if cur_key in visited_links or hops >= max_hops:
                    return True
                visited_links.add(cur_key)
                try:
                    next_target = os.readlink(cur)
                except OSError:
                    return True
                hops += 1
                rest = segs[idx + 1 :]
                base = os.path.dirname(cur)
                if rest:
                    sep = "" if next_target.endswith("/") else "/"
                    pending = next_target + sep + "/".join(rest)
                else:
                    pending = next_target
                restarted = True
                break
        if not restarted:
            norm_cur = os.path.normpath(cur)
            if not _is_within_case(norm_cur, root_real):
                if _is_sensitive_path(norm_cur):
                    return True
            elif not _same_path_case(norm_cur, root_real):
                cur_rel = os.path.relpath(norm_cur, root_real).replace(os.sep, "/")
                if _is_sensitive_path(cur_rel):
                    return True
            break

    try:
        resolved = os.path.realpath(link_full)
    except OSError:
        return True
    if _is_within_case(resolved, root_real):
        if _same_path_case(resolved, root_real):
            return False
        res_rel = os.path.relpath(resolved, root_real).replace(os.sep, "/")
        return _is_sensitive_path(res_rel)
    return _is_sensitive_path(resolved)


def _snapshot_tree(
    root_real: str,
    exclude_rel: str | None = None,
    *,
    special_out: list[str] | None = None,
    exclude_root_git: bool = False,
) -> dict[str, dict[str, Any]]:
    snapshot: dict[str, dict[str, Any]] = {}
    excluded_key = _norm_rel_key(exclude_rel) if exclude_rel else None

    def _is_excluded(rel_posix: str) -> bool:
        if exclude_root_git and _norm_rel_key(rel_posix) == ".git":
            return True
        if not excluded_key:
            return False
        rel_key = _norm_rel_key(rel_posix)
        return rel_key == excluded_key or rel_key.startswith(excluded_key + "/")

    def _walk_onerror(err: OSError) -> None:
        raise TxError("SNAPSHOT_UNREADABLE", f"Cannot traverse directory while snapshotting: {err}") from err

    for dirpath, dirnames, filenames in os.walk(
        root_real, topdown=True, followlinks=False, onerror=_walk_onerror
    ):
        dirnames.sort()
        filenames.sort()

        kept_dirs: list[str] = []
        for dname in dirnames:
            full = os.path.join(dirpath, dname)
            rel_posix = os.path.relpath(full, root_real).replace(os.sep, "/")
            if _is_excluded(rel_posix):
                continue
            try:
                st = os.lstat(full)
                if stat.S_ISLNK(st.st_mode):
                    raw_target = os.readlink(full)
                    snapshot[rel_posix] = {
                        "kind": "symlink",
                        "target": raw_target,
                        "escapes": _symlink_escapes(root_real, rel_posix, raw_target),
                        "mode": stat.S_IMODE(st.st_mode),
                        "size": len(os.fsencode(raw_target)),
                    }
                else:
                    kept_dirs.append(dname)
            except OSError as exc:
                raise TxError("SNAPSHOT_UNREADABLE", f"Cannot inspect directory entry {rel_posix}: {exc}") from exc
        dirnames[:] = kept_dirs

        for fname in filenames:
            full = os.path.join(dirpath, fname)
            rel_posix = os.path.relpath(full, root_real).replace(os.sep, "/")
            if _is_excluded(rel_posix):
                continue
            try:
                st = os.lstat(full)
                if stat.S_ISLNK(st.st_mode):
                    raw_target = os.readlink(full)
                    snapshot[rel_posix] = {
                        "kind": "symlink",
                        "target": raw_target,
                        "escapes": _symlink_escapes(root_real, rel_posix, raw_target),
                        "mode": stat.S_IMODE(st.st_mode),
                        "size": len(os.fsencode(raw_target)),
                    }
                elif stat.S_ISREG(st.st_mode):
                    hashed = _hash_file_nofollow(full)
                    if hashed is None:
                        if special_out is not None:
                            special_out.append(rel_posix)
                        continue
                    sha256_hex, size = hashed
                    snapshot[rel_posix] = {
                        "kind": "file",
                        "sha256": sha256_hex,
                        "mode": stat.S_IMODE(st.st_mode),
                        "size": size,
                    }
                elif special_out is not None:
                    special_out.append(rel_posix)
            except OSError as exc:
                raise TxError("SNAPSHOT_UNREADABLE", f"Cannot read file entry {rel_posix}: {exc}") from exc
    return snapshot


def _remove_cloned_specials(dst_real: str, special_rels: list[str] | None) -> None:
    if not special_rels:
        return
    for rel in special_rels:
        cand = os.path.normpath(os.path.join(dst_real, rel))
        if not _is_within_case(cand, dst_real):
            continue
        try:
            st = os.lstat(cand)
        except OSError:
            continue
        if stat.S_ISREG(st.st_mode) or stat.S_ISFIFO(st.st_mode):
            try:
                os.unlink(cand)
            except OSError:
                pass


def _clone_tree_cp_cow(
    src_real: str,
    dst_real: str,
    exclude_rel: str | None,
    *,
    special_rels: list[str] | None = None,
) -> bool:
    if sys.platform != "darwin":
        return False
    cp_bin = "/bin/cp"
    if not (os.path.isfile(cp_bin) and os.access(cp_bin, os.X_OK)):
        return False

    try:
        if not exclude_rel:
            proc = subprocess.run(
                [cp_bin, "-c", "-R", "-p", src_real, dst_real],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                stdin=subprocess.DEVNULL,
                check=False,
            )
            if proc.returncode != 0:
                _rmtree_force(dst_real)
                return False
            _remove_cloned_specials(dst_real, special_rels)
            return True

        os.makedirs(dst_real, exist_ok=True)
        excluded_parts_lower = tuple(p.lower() for p in _normalize_rel_posix(exclude_rel))

        def _clone_recursive(cur_src: str, cur_dst: str, cur_parts_lower: tuple[str, ...]) -> bool:
            os.makedirs(cur_dst, exist_ok=True)
            for entry in os.scandir(cur_src):
                child_parts_lower = cur_parts_lower + (entry.name.lower(),)
                if child_parts_lower == excluded_parts_lower:
                    continue
                child_src = os.path.join(cur_src, entry.name)
                child_dst = os.path.join(cur_dst, entry.name)
                if (
                    len(child_parts_lower) < len(excluded_parts_lower)
                    and excluded_parts_lower[: len(child_parts_lower)] == child_parts_lower
                ):
                    if not _clone_recursive(child_src, child_dst, child_parts_lower):
                        return False
                else:
                    proc = subprocess.run(
                        [cp_bin, "-c", "-R", "-p", child_src, child_dst],
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                        stdin=subprocess.DEVNULL,
                        check=False,
                    )
                    if proc.returncode != 0:
                        return False
            return True

        if not _clone_recursive(src_real, dst_real, ()):
            _rmtree_force(dst_real)
            return False
        _remove_cloned_specials(dst_real, special_rels)
        return True
    except OSError:
        _rmtree_force(dst_real)
        return False


def _clone_tree_copytree(
    src_real: str,
    dst_real: str,
    exclude_rel: str | None,
    *,
    special_rels: list[str] | None = None,
) -> None:
    excluded_key = _norm_rel_key(exclude_rel) if exclude_rel else None
    special_keys = {_norm_rel_key(r) for r in (special_rels or ())}

    def _ignore(directory: str, names: list[str]) -> set[str]:
        ignored: set[str] = set()
        for name in names:
            cand = os.path.join(directory, name)
            rel_key = _norm_rel_key(os.path.relpath(cand, src_real))
            if excluded_key and rel_key == excluded_key:
                ignored.add(name)
            elif rel_key in special_keys:
                ignored.add(name)
        return ignored

    shutil.copytree(src_real, dst_real, symlinks=True, ignore=_ignore)


def _get_tracked_paths(workspace_real: str) -> set[str]:
    """Return normalized case-folded keys of git-tracked paths, or empty set on non-git/error."""
    clean_env = {
        k: v
        for k, v in os.environ.items()
        if k not in {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR"}
    }
    try:
        proc = subprocess.run(
            ["git", "-C", workspace_real, "ls-files", "-z"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            env=clean_env,
            check=False,
            timeout=5,
        )
    except (OSError, subprocess.SubprocessError):
        return set()
    if proc.returncode != 0:
        return set()
    tracked: set[str] = set()
    for raw_entry in proc.stdout.split(b"\x00"):
        if not raw_entry:
            continue
        rel = raw_entry.decode("utf-8", errors="replace")
        key = _norm_rel_key(rel)
        if key:
            tracked.add(key)
    return tracked


def _read_template_bytes_bounded(
    sandbox_root: str,
    rel_path: str,
    max_bytes: int = MAX_TEMPLATE_SCAN_BYTES,
) -> tuple[bytes | None, str | None]:
    """Safely read a regular template file from the sandbox with a strict byte cap."""
    root_real = os.path.realpath(sandbox_root)
    candidate = os.path.normpath(os.path.join(root_real, rel_path))
    if not _is_within_case(candidate, root_real):
        return None, "template path escapes sandbox root"
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(candidate, flags)
    except OSError as exc:
        return None, f"template file unreadable: {exc}"
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, "template file is not a regular file"
        if st.st_size > max_bytes:
            return None, f"template file exceeds {max_bytes}-byte scan limit"
        buf = bytearray()
        while True:
            remaining = max_bytes + 1 - len(buf)
            if remaining <= 0:
                return None, f"template file exceeds {max_bytes}-byte scan limit"
            chunk = os.read(fd, min(COPY_CHUNK_BYTES, remaining))
            if not chunk:
                break
            buf.extend(chunk)
        if len(buf) > max_bytes:
            return None, f"template file exceeds {max_bytes}-byte scan limit"
        return bytes(buf), None
    except OSError as exc:
        return None, f"template file read error: {exc}"
    finally:
        _close_fd_quiet(fd)


def _validate_telemetry_meta(telemetry_meta: dict[str, Any] | None) -> dict[str, Any] | None:
    """Validate optional opt-in telemetry metadata for audit records."""
    if telemetry_meta is None:
        return None
    if type(telemetry_meta) is not dict:
        raise TxError("INVALID_POLICY", "telemetry_meta must be a dict or None")
    unknown = set(telemetry_meta.keys()) - _TELEMETRY_META_ALLOWED_KEYS
    if unknown:
        raise TxError(
            "INVALID_POLICY",
            f"Unknown telemetry_meta field(s): {sorted(unknown)}",
        )
    cleaned: dict[str, Any] = {}
    if "override_decision" in telemetry_meta:
        val = telemetry_meta["override_decision"]
        if val is not None:
            cleaned["override_decision"] = _validate_no_control_chars(
                val, "telemetry_meta.override_decision"
            )
    if "guard_bypassed" in telemetry_meta:
        val = telemetry_meta["guard_bypassed"]
        if val is not None:
            if not isinstance(val, bool):
                raise TxError("INVALID_POLICY", "telemetry_meta.guard_bypassed must be a bool")
            cleaned["guard_bypassed"] = val
    if "second_correction_needed" in telemetry_meta:
        val = telemetry_meta["second_correction_needed"]
        if val is not None:
            if not isinstance(val, bool):
                raise TxError(
                    "INVALID_POLICY",
                    "telemetry_meta.second_correction_needed must be a bool",
                )
            cleaned["second_correction_needed"] = val
    return cleaned


def _diff_snapshots(
    baseline: dict[str, dict[str, Any]],
    current: dict[str, dict[str, Any]],
    *,
    sandbox_root: str | None = None,
    tracked_paths: set[str] | None = None,
    workspace_root: str | None = None,
) -> BlastRadius:
    base_keys = set(baseline.keys())
    curr_keys = set(current.keys())

    added = sorted(curr_keys - base_keys)
    deleted = sorted(base_keys - curr_keys)
    modified: list[str] = []
    permission_changes: list[str] = []
    symlink_changes: list[str] = []
    escaping_symlinks: list[str] = []

    for path in added:
        entry = current[path]
        if entry["kind"] == "symlink":
            symlink_changes.append(path)
            if entry["escapes"]:
                escaping_symlinks.append(path)

    for path in deleted:
        if baseline[path]["kind"] == "symlink":
            symlink_changes.append(path)

    for path in sorted(base_keys & curr_keys):
        b = baseline[path]
        c = current[path]
        if b["kind"] != c["kind"]:
            modified.append(path)
            symlink_changes.append(path)
            if c["kind"] == "symlink" and c["escapes"]:
                escaping_symlinks.append(path)
        elif c["kind"] == "file":
            if b["sha256"] != c["sha256"]:
                modified.append(path)
            if b["mode"] != c["mode"]:
                permission_changes.append(path)
        else:
            if b["target"] != c["target"]:
                symlink_changes.append(path)
                if c["escapes"]:
                    escaping_symlinks.append(path)
            elif c["escapes"] and not b.get("escapes", False):
                escaping_symlinks.append(path)

    symlink_changes = sorted(set(symlink_changes))
    escaping_symlinks = sorted(set(escaping_symlinks))
    added_set = set(added)
    modified_set = set(modified)
    deleted_set = set(deleted)
    perm_set = set(permission_changes)
    all_touched = sorted(added_set | modified_set | deleted_set | perm_set | set(symlink_changes))

    resolved_tracked: set[str] | None = tracked_paths
    if resolved_tracked is None and workspace_root is not None:
        if any(_is_sensitive_path(p) for p in deleted_set):
            resolved_tracked = _get_tracked_paths(workspace_root)
        else:
            resolved_tracked = set()

    sensitive_paths_touched: list[str] = []
    sensitive_deletions_allowed: list[str] = []
    sensitive_confirm_paths: list[str] = []
    template_secret_paths: list[str] = []
    policy_notices: list[str] = []

    for path in all_touched:
        if path in added_set:
            op = "symlink" if current[path]["kind"] == "symlink" else "add"
        elif path in modified_set:
            op = "symlink" if current[path]["kind"] == "symlink" else "modify"
        elif path in deleted_set:
            op = "delete"
        elif path in perm_set:
            op = "chmod"
        else:
            op = "symlink"

        is_tracked = bool(resolved_tracked) and (_norm_rel_key(path) in resolved_tracked)
        content: bytes | None = None
        if (
            sandbox_root is not None
            and op in ("add", "modify")
            and not _is_sensitive_path(path)
            and is_env_template_path(path)
            and current.get(path, {}).get("kind") == "file"
        ):
            data, read_err = _read_template_bytes_bounded(sandbox_root, path)
            if read_err is not None:
                decision = PathDecision(
                    action="block",
                    reason="TEMPLATE_SECRET_CONTENT_DETECTED",
                    notice=read_err,
                )
            else:
                content = data
                decision = classify_sensitive_touch(path, op, tracked=is_tracked, content=content)
        else:
            decision = classify_sensitive_touch(path, op, tracked=is_tracked, content=content)

        if decision.action == "block":
            sensitive_paths_touched.append(path)
            if decision.reason == "TEMPLATE_SECRET_CONTENT_DETECTED":
                template_secret_paths.append(path)
                if decision.notice:
                    policy_notices.append(f"{path}: {decision.notice}")
        elif decision.action == "confirm":
            sensitive_paths_touched.append(path)
            sensitive_confirm_paths.append(path)
            if decision.notice:
                policy_notices.append(f"{path}: {decision.notice}")
        elif decision.reason == "TRACKED_SENSITIVE_DELETE_ALLOWED":
            sensitive_deletions_allowed.append(path)
            if decision.notice:
                policy_notices.append(f"{path}: {decision.notice}")

        # Flag symlinks (added/modified/changed/deleted) whose resolution chain reaches a sensitive path.
        if path not in sensitive_paths_touched:
            if path in deleted_set and baseline.get(path, {}).get("kind") == "symlink" and workspace_root is not None:
                if _symlink_resolves_to_sensitive(workspace_root, path, baseline[path]["target"]):
                    sensitive_paths_touched.append(path)
            elif path in current and current[path].get("kind") == "symlink":
                sym_target = current[path]["target"]
                if (
                    (workspace_root is not None and _symlink_resolves_to_sensitive(workspace_root, path, sym_target))
                    or (sandbox_root is not None and _symlink_resolves_to_sensitive(sandbox_root, path, sym_target))
                ):
                    sensitive_paths_touched.append(path)

    base_bytes = sum(int(e["size"]) for e in baseline.values() if e["kind"] == "file")
    curr_bytes = sum(int(e["size"]) for e in current.values() if e["kind"] == "file")
    bytes_delta = curr_bytes - base_bytes

    return BlastRadius(
        added=added,
        modified=modified,
        deleted=deleted,
        permission_changes=permission_changes,
        symlink_changes=symlink_changes,
        escaping_symlinks=escaping_symlinks,
        sensitive_paths_touched=sensitive_paths_touched,
        bytes_delta=bytes_delta,
        sensitive_deletions_allowed=sensitive_deletions_allowed,
        sensitive_confirm_paths=sensitive_confirm_paths,
        template_secret_paths=template_secret_paths,
        policy_notices=policy_notices,
    )


def _session_dir(state_dir_real: Path, session_id: str) -> Path:
    if (
        not isinstance(session_id, str)
        or not session_id
        or "/" in session_id
        or "\\" in session_id
        or session_id in {".", ".."}
        or any(ord(ch) < 32 or ord(ch) == 127 for ch in session_id)
    ):
        raise TxError("SESSION_NOT_FOUND", f"Invalid session_id: {session_id!r}")
    return state_dir_real / "sessions" / session_id


@contextmanager
def _session_lock(sdir: Path) -> Iterator[None]:
    lock_path = sdir / ".tx.lock"
    flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(os.fspath(lock_path), flags, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        except OSError:
            pass
        _close_fd_quiet(fd)


def _load_session_record(session_id: str, state_dir: Path | str | None) -> tuple[Path, Path, dict[str, Any]]:
    state_dir_real = _resolve_state_dir(state_dir)
    sdir = _session_dir(state_dir_real, session_id)
    meta_path = sdir / "session.json"
    if not meta_path.is_file():
        raise TxError("SESSION_NOT_FOUND", f"Session not found: {session_id}")
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise TxError("SESSION_NOT_FOUND", f"Session metadata unreadable for {session_id}: {exc}") from exc
    return state_dir_real, sdir, meta


def _write_json_atomic(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=os.fspath(path.parent), prefix=".tmp_", suffix=".json")
    try:
        payload = json.dumps(data, sort_keys=True, indent=2).encode("utf-8")
        with os.fdopen(fd, "wb") as fh:
            fh.write(payload)
            fh.flush()
        os.replace(tmp_name, os.fspath(path))
    except BaseException:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _append_audit_record(state_dir_real: Path, record: dict[str, Any]) -> Path:
    state_dir_real.mkdir(parents=True, exist_ok=True)
    audit_path = state_dir_real / "audit.jsonl"
    line = json.dumps(record, sort_keys=True) + "\n"
    with open(audit_path, "a", encoding="utf-8") as fh:
        fh.write(line)
        fh.flush()
    return audit_path


def _check_symlink_target_for_host(
    workspace_real: str,
    sandbox_real: str,
    rel_path: str,
    raw_target: str,
) -> bool:
    """Return True if committing this symlink into workspace_real would escape workspace_real."""
    if os.path.isabs(raw_target):
        norm_target = os.path.normpath(raw_target)
        if _is_within(norm_target, sandbox_real):
            return True
        if not _is_within(norm_target, workspace_real):
            return True
        return False
    host_link_full = os.path.join(workspace_real, rel_path)
    host_parent = os.path.dirname(host_link_full)
    rel_parent = os.path.relpath(host_parent, workspace_real).replace(os.sep, "/")
    if rel_parent == ".":
        rel_parent = ""
    if _relative_escapes_root(rel_parent, raw_target):
        return True
    lexical = os.path.normpath(os.path.join(host_parent, raw_target))
    if not _is_within_case(lexical, workspace_real):
        return True
    resolved_in_sandbox = os.path.realpath(os.path.join(sandbox_real, rel_path))
    if not _is_within_case(resolved_in_sandbox, sandbox_real):
        return True
    return False


def _ensure_no_symlink_parents(workspace_real: str, rel_path: str) -> None:
    parts = rel_path.split("/")
    cur = workspace_real
    for part in parts[:-1]:
        cur = os.path.join(cur, part)
        if os.path.islink(cur):
            raise TxError(
                "SYMLINK_ESCAPE_REJECTED",
                f"Refusing to traverse symlink parent directory during commit: {rel_path}",
            )


def _validate_protected_paths(protected_paths: Sequence[str] | None) -> list[str]:
    if protected_paths is None:
        return []
    if isinstance(protected_paths, (str, bytes)) or not isinstance(protected_paths, Sequence):
        raise TxError("INVALID_POLICY", "protected_paths must be a sequence of non-empty pattern strings")
    validated: list[str] = []
    for raw in protected_paths:
        checked = _validate_no_control_chars(raw, "protected_paths entry")
        norm = checked.replace("\\", "/").strip()
        if not norm:
            raise TxError("INVALID_POLICY", "protected_paths entry must not be blank")
        validated.append(norm)
    return validated


def _matches_protected_pattern(rel_path: str, pattern: str) -> bool:
    """Match a workspace-relative path against a protected path/glob pattern (APFS case-insensitive)."""
    rel_parts = _normalize_rel_posix(rel_path)
    if not rel_parts:
        return False
    rel_key = "/".join(_fold_name(p) for p in rel_parts)
    rel_base = _fold_name(rel_parts[-1])

    pat_clean = pattern.replace("\\", "/").strip()
    has_slash = "/" in pat_clean
    pat_parts = _normalize_rel_posix(pat_clean)
    if not pat_parts:
        return False
    pat_key = "/".join(_fold_name(p) for p in pat_parts)

    if rel_key == pat_key or rel_key.startswith(pat_key + "/"):
        return True
    if fnmatch.fnmatchcase(rel_key, pat_key):
        return True
    if not has_slash and fnmatch.fnmatchcase(rel_base, pat_key):
        return True
    return False


def _open_parent_dir_fd_nofollow(
    dst_path: str,
    *,
    root_dir: str | None = None,
    create_parents: bool = True,
) -> tuple[int, str]:
    """Walk destination parent segments using ``O_DIRECTORY | O_NOFOLLOW`` and return ``(dir_fd, leaf)``."""
    o_directory = getattr(os, "O_DIRECTORY", 0)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_cloexec = getattr(os, "O_CLOEXEC", 0)
    flags = os.O_RDONLY | o_directory | o_nofollow | o_cloexec

    dst_norm = os.path.normpath(dst_path)
    leaf = os.path.basename(dst_norm)
    if not leaf or leaf in (".", ".."):
        raise TxError("COMMIT_FAILED", f"Invalid atomic write destination: {dst_path}")
    parent = os.path.dirname(dst_norm)

    if root_dir is not None and _is_within(dst_norm, root_dir):
        rel_parent = os.path.relpath(parent, root_dir).replace(os.sep, "/")
        parts = [] if rel_parent in ("", ".") else [seg for seg in rel_parent.split("/") if seg and seg != "."]
        if any(seg == ".." for seg in parts):
            raise TxError("COMMIT_FAILED", f"Destination escapes write root: {dst_path}")
        cur_fd = os.open(root_dir, flags)
        for seg in parts:
            try:
                try:
                    next_fd = os.open(seg, flags, dir_fd=cur_fd)
                except FileNotFoundError:
                    if not create_parents:
                        raise
                    try:
                        os.mkdir(seg, 0o755, dir_fd=cur_fd)
                    except FileExistsError:
                        pass
                    next_fd = os.open(seg, flags, dir_fd=cur_fd)
            except BaseException:
                _close_fd_quiet(cur_fd)
                raise
            _close_fd_quiet(cur_fd)
            cur_fd = next_fd
        return cur_fd, leaf

    if create_parents:
        os.makedirs(parent, exist_ok=True)
    return os.open(parent, flags), leaf


def _write_file_atomic_direct(
    src_path: str,
    dst_path: str,
    mode: int,
    *,
    expected_sha256: str | None = None,
    parent_root: str | None = None,
    require_single_link: bool | None = None,
) -> None:
    """Internal atomic file copy/replace helper (not patched by fault-injection hooks).

    Opens the destination parent directory with ``O_DIRECTORY | O_NOFOLLOW``,
    stages a temp file via ``dir_fd``, verifies source regular-file/nlink/SHA-256
    invariants on copy, and replaces atomically via ``os.replace(..., dir_fd=...)``.
    """
    eff_expected_sha = expected_sha256 if expected_sha256 is not None else _ACTIVE_COPY_SHA256.get()
    eff_root = parent_root if parent_root is not None else _ACTIVE_WRITE_ROOT.get()
    eff_single_link = (
        require_single_link if require_single_link is not None else _ACTIVE_COPY_REQUIRE_SINGLE_LINK.get()
    )

    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_nonblock = getattr(os, "O_NONBLOCK", 0)
    o_cloexec = getattr(os, "O_CLOEXEC", 0)

    dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=eff_root)
    tmp_name = f".tx_tmp_{secrets.token_hex(8)}"
    tmp_created = False
    try:
        src_flags = os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec
        src_fd = os.open(src_path, src_flags)
        try:
            st = os.fstat(src_fd)
            if not stat.S_ISREG(st.st_mode):
                raise TxError("COMMIT_FAILED", f"Refusing to commit non-regular sandbox file: {src_path}")
            if eff_single_link and st.st_nlink != 1:
                raise TxError(
                    "COMMIT_FAILED",
                    f"Refusing to commit hardlinked verified template (st_nlink={st.st_nlink}): {src_path}",
                )
            tmp_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow | o_cloexec
            dst_fd = os.open(tmp_name, tmp_flags, 0o600, dir_fd=dir_fd)
            tmp_created = True
            digest = hashlib.sha256()
            with os.fdopen(dst_fd, "wb") as dst_fh:
                while True:
                    chunk = os.read(src_fd, COPY_CHUNK_BYTES)
                    if not chunk:
                        break
                    digest.update(chunk)
                    dst_fh.write(chunk)
                dst_fh.flush()
                os.fsync(dst_fh.fileno())
                if eff_expected_sha is not None and digest.hexdigest() != eff_expected_sha:
                    raise TxError(
                        "COMMIT_FAILED",
                        f"Source SHA-256 mismatch during commit copy: {src_path}",
                    )
                os.fchmod(dst_fh.fileno(), mode)
        finally:
            _close_fd_quiet(src_fd)
        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_created = False
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
    except BaseException:
        if tmp_created:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        raise
    finally:
        _close_fd_quiet(dir_fd)


def _write_file_atomic_from_sandbox(src_path: str, dst_path: str, mode: int) -> None:
    _write_file_atomic_direct(src_path, dst_path, mode)


def _stat_nofollow_dirfd(dst_path: str, *, root_dir: str | None = None) -> os.stat_result | None:
    """Stat ``dst_path`` without following symlinks via an ``O_DIRECTORY | O_NOFOLLOW`` parent fd."""
    try:
        dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=root_dir, create_parents=False)
    except FileNotFoundError:
        return None
    try:
        return os.stat(leaf, dir_fd=dir_fd, follow_symlinks=False)
    except FileNotFoundError:
        return None
    finally:
        _close_fd_quiet(dir_fd)


def _unlink_nofollow(dst_path: str, *, root_dir: str | None = None) -> bool:
    """Unlink a file or symlink via an ``O_DIRECTORY | O_NOFOLLOW`` parent fd."""
    try:
        dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=root_dir, create_parents=False)
    except FileNotFoundError:
        return False
    try:
        try:
            os.unlink(leaf, dir_fd=dir_fd)
        except FileNotFoundError:
            return False
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
        return True
    finally:
        _close_fd_quiet(dir_fd)


def _rmdir_nofollow(dst_path: str, *, root_dir: str | None = None) -> bool:
    """Remove an empty directory via an ``O_DIRECTORY | O_NOFOLLOW`` parent fd."""
    try:
        dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=root_dir, create_parents=False)
    except FileNotFoundError:
        return False
    try:
        try:
            os.rmdir(leaf, dir_fd=dir_fd)
        except FileNotFoundError:
            return False
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
        return True
    finally:
        _close_fd_quiet(dir_fd)


def _mkdir_nofollow(dst_path: str, mode: int, *, root_dir: str | None = None) -> None:
    """Create a directory via an ``O_DIRECTORY | O_NOFOLLOW`` parent fd, rejecting symlinks."""
    dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=root_dir, create_parents=True)
    try:
        try:
            os.mkdir(leaf, mode, dir_fd=dir_fd)
        except FileExistsError:
            st = os.stat(leaf, dir_fd=dir_fd, follow_symlinks=False)
            if not stat.S_ISDIR(st.st_mode):
                raise TxError("COMMIT_FAILED", f"Expected directory but found non-directory: {dst_path}")
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
    finally:
        _close_fd_quiet(dir_fd)


def _chmod_nofollow(
    dst_path: str,
    mode: int,
    *,
    root_dir: str | None = None,
    allow_dir: bool = False,
) -> None:
    """Change file (or directory when ``allow_dir=True``) mode via ``O_DIRECTORY | O_NOFOLLOW`` parent fd."""
    eff_root = root_dir if root_dir is not None else _ACTIVE_WRITE_ROOT.get()
    dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=eff_root, create_parents=False)
    try:
        st = os.stat(leaf, dir_fd=dir_fd, follow_symlinks=False)
        if not (stat.S_ISREG(st.st_mode) or (allow_dir and stat.S_ISDIR(st.st_mode))):
            raise TxError("COMMIT_FAILED", f"Refusing to chmod non-regular path: {dst_path}")
        if os.chmod in os.supports_follow_symlinks and os.chmod in os.supports_dir_fd:
            try:
                os.chmod(leaf, mode, dir_fd=dir_fd, follow_symlinks=False)
                return
            except NotImplementedError:
                pass
        o_nofollow = getattr(os, "O_NOFOLLOW", 0)
        o_nonblock = getattr(os, "O_NONBLOCK", 0)
        o_cloexec = getattr(os, "O_CLOEXEC", 0)
        o_dir = getattr(os, "O_DIRECTORY", 0) if stat.S_ISDIR(st.st_mode) else 0
        flags = os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec | o_dir
        fd = os.open(leaf, flags, dir_fd=dir_fd)
        try:
            fst = os.fstat(fd)
            if not (stat.S_ISREG(fst.st_mode) or (allow_dir and stat.S_ISDIR(fst.st_mode))):
                raise TxError("COMMIT_FAILED", f"Refusing to chmod non-regular path: {dst_path}")
            os.fchmod(fd, mode)
        finally:
            _close_fd_quiet(fd)
    finally:
        _close_fd_quiet(dir_fd)


def _replace_symlink_atomic(dst_path: str, target: str, *, root_dir: str | None = None) -> None:
    eff_root = root_dir if root_dir is not None else _ACTIVE_WRITE_ROOT.get()
    dir_fd, leaf = _open_parent_dir_fd_nofollow(dst_path, root_dir=eff_root, create_parents=True)
    tmp_name = f".tx_sym_{secrets.token_hex(8)}"
    tmp_created = False
    try:
        os.symlink(target, tmp_name, dir_fd=dir_fd)
        tmp_created = True
        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_created = False
        try:
            os.fsync(dir_fd)
        except OSError:
            pass
    except BaseException:
        if tmp_created:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        raise
    finally:
        _close_fd_quiet(dir_fd)


def _verify_host_entry_matches(
    workspace_real: str,
    rel_path: str,
    expected_entry: dict[str, Any] | None,
    *,
    expected_is_dir: bool = False,
) -> tuple[bool, str]:
    """Verify a live host entry matches expected snapshot metadata via ``O_DIRECTORY | O_NOFOLLOW``."""
    dst = os.path.normpath(os.path.join(workspace_real, rel_path))
    if not _is_within(dst, workspace_real):
        return False, f"path escapes workspace: {rel_path}"
    try:
        dir_fd, leaf = _open_parent_dir_fd_nofollow(dst, root_dir=workspace_real, create_parents=False)
    except FileNotFoundError:
        if expected_entry is None and not expected_is_dir:
            return True, ""
        return False, f"parent directory vanished for {rel_path}"
    except OSError as exc:
        return False, f"parent directory unreadable or replaced by symlink for {rel_path}: {exc}"
    try:
        try:
            st = os.stat(leaf, dir_fd=dir_fd, follow_symlinks=False)
        except FileNotFoundError:
            if expected_entry is None and not expected_is_dir:
                return True, ""
            return False, f"missing on host: {rel_path}"
        if expected_entry is None:
            if expected_is_dir and stat.S_ISDIR(st.st_mode):
                return True, ""
            return False, f"unexpected host entry appeared: {rel_path}"
        if expected_entry["kind"] == "symlink":
            if not stat.S_ISLNK(st.st_mode):
                return False, f"expected symlink on host: {rel_path}"
            if os.readlink(leaf, dir_fd=dir_fd) != expected_entry["target"]:
                return False, f"symlink target changed on host: {rel_path}"
            return True, ""
        if expected_entry["kind"] == "file":
            if not stat.S_ISREG(st.st_mode):
                return False, f"expected regular file on host: {rel_path}"
            if stat.S_IMODE(st.st_mode) != int(expected_entry["mode"]):
                return False, f"file mode changed on host: {rel_path}"
            if st.st_size != int(expected_entry["size"]):
                return False, f"file size changed on host: {rel_path}"
            o_nofollow = getattr(os, "O_NOFOLLOW", 0)
            o_nonblock = getattr(os, "O_NONBLOCK", 0)
            o_cloexec = getattr(os, "O_CLOEXEC", 0)
            fd = os.open(leaf, os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec, dir_fd=dir_fd)
            try:
                fst = os.fstat(fd)
                if not stat.S_ISREG(fst.st_mode):
                    return False, f"file replaced with non-regular entry on host: {rel_path}"
                digest = hashlib.sha256()
                total = 0
                while True:
                    chunk = os.read(fd, COPY_CHUNK_BYTES)
                    if not chunk:
                        break
                    digest.update(chunk)
                    total += len(chunk)
            finally:
                _close_fd_quiet(fd)
            if total != int(expected_entry["size"]) or digest.hexdigest() != str(expected_entry["sha256"]):
                return False, f"file content changed on host: {rel_path}"
            return True, ""
        return False, f"unsupported expected kind for {rel_path}"
    except OSError as exc:
        return False, f"cannot verify host entry {rel_path}: {exc}"
    finally:
        _close_fd_quiet(dir_fd)


def _prune_empty_dirs(
    workspace_real: str,
    candidate_dirs: set[str],
    *,
    pruned_out: list[tuple[str, int]] | None = None,
) -> None:
    for rel_dir in sorted(candidate_dirs, key=lambda p: p.count("/"), reverse=True):
        cur = rel_dir
        while cur and cur != ".":
            full = os.path.join(workspace_real, cur)
            if not _is_within(full, workspace_real) or full == workspace_real:
                break
            try:
                st = _stat_nofollow_dirfd(full, root_dir=workspace_real)
            except OSError:
                break
            if st is None or not stat.S_ISDIR(st.st_mode):
                break
            try:
                dir_mode = stat.S_IMODE(st.st_mode)
                if not _rmdir_nofollow(full, root_dir=workspace_real):
                    break
                if pruned_out is not None:
                    pruned_out.append((cur, dir_mode))
            except OSError:
                break
            parent = os.path.dirname(cur)
            if parent == cur:
                break
            cur = parent


def _ensure_parent_dirs_tracked(workspace_real: str, rel_path: str, created_dirs: list[str]) -> None:
    """Create missing parent directories for rel_path via ``dir_fd`` while recording newly created paths."""
    parts = rel_path.split("/")[:-1]
    if not parts:
        return
    o_directory = getattr(os, "O_DIRECTORY", 0)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_cloexec = getattr(os, "O_CLOEXEC", 0)
    flags = os.O_RDONLY | o_directory | o_nofollow | o_cloexec
    cur_rel = ""
    cur_fd = os.open(workspace_real, flags)
    try:
        for part in parts:
            cur_rel = f"{cur_rel}/{part}" if cur_rel else part
            if part in ("", ".", ".."):
                raise TxError("COMMIT_FAILED", f"Invalid parent directory segment: {cur_rel}")
            try:
                next_fd = os.open(part, flags, dir_fd=cur_fd)
            except FileNotFoundError:
                os.mkdir(part, 0o755, dir_fd=cur_fd)
                created_dirs.append(cur_rel)
                next_fd = os.open(part, flags, dir_fd=cur_fd)
            _close_fd_quiet(cur_fd)
            cur_fd = next_fd
    finally:
        _close_fd_quiet(cur_fd)


def _backup_host_for_rollback(
    workspace_real: str,
    rollback_dir: Path,
    affected_paths: list[str],
    *,
    expected_host: dict[str, dict[str, Any]] | None = None,
    case_rename_writes: set[str] | None = None,
) -> dict[str, dict[str, Any]]:
    """Snapshot pre-commit host entries for all affected paths into rollback_dir."""
    if (rollback_dir / "journal.json").exists():
        raise TxError(
            "COMMIT_ROLLBACK_FAILED",
            f"Refusing to overwrite existing rollback journal at {rollback_dir}",
        )
    if rollback_dir.exists():
        _rmtree_force(rollback_dir)
    rollback_dir.mkdir(parents=True, exist_ok=False)
    os.chmod(rollback_dir, 0o700)

    records: dict[str, dict[str, Any]] = {}
    for idx, rel_path in enumerate(affected_paths):
        if case_rename_writes and rel_path in case_rename_writes:
            records[rel_path] = {"kind": "missing"}
            continue
        dst = os.path.normpath(os.path.join(workspace_real, rel_path))
        try:
            dir_fd, leaf = _open_parent_dir_fd_nofollow(dst, root_dir=workspace_real, create_parents=False)
        except FileNotFoundError:
            if expected_host is not None and rel_path in expected_host:
                raise TxError("HOST_DRIFT_CONFLICT", f"Host entry vanished before backup: {rel_path}")
            records[rel_path] = {"kind": "missing"}
            continue
        except NotADirectoryError as exc:
            _ensure_no_symlink_parents(workspace_real, rel_path)
            if expected_host is not None and rel_path in expected_host:
                raise TxError("HOST_DRIFT_CONFLICT", f"Host entry parent is not a directory before backup: {rel_path}") from exc
            records[rel_path] = {"kind": "missing"}
            continue
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise TxError("SYMLINK_ESCAPE_REJECTED", f"Symlink parent encountered during backup: {rel_path}") from exc
            raise
        try:
            try:
                st = os.stat(leaf, dir_fd=dir_fd, follow_symlinks=False)
            except FileNotFoundError:
                if expected_host is not None and rel_path in expected_host:
                    raise TxError("HOST_DRIFT_CONFLICT", f"Host entry vanished before backup: {rel_path}")
                records[rel_path] = {"kind": "missing"}
                continue
            if stat.S_ISLNK(st.st_mode):
                target = os.readlink(leaf, dir_fd=dir_fd)
                if expected_host is not None:
                    exp = expected_host.get(rel_path)
                    if exp is None or exp["kind"] != "symlink" or exp["target"] != target:
                        raise TxError("HOST_DRIFT_CONFLICT", f"Host symlink changed before backup: {rel_path}")
                records[rel_path] = {
                    "kind": "symlink",
                    "target": target,
                }
            elif stat.S_ISREG(st.st_mode):
                mode = stat.S_IMODE(st.st_mode)
                exp_sha: str | None = None
                if expected_host is not None:
                    exp = expected_host.get(rel_path)
                    if exp is None or exp["kind"] != "file" or int(exp["mode"]) != mode or int(exp["size"]) != st.st_size:
                        raise TxError("HOST_DRIFT_CONFLICT", f"Host file changed before backup: {rel_path}")
                    exp_sha = str(exp["sha256"])
                bak_path = rollback_dir / f"{idx:06d}.bak"
                try:
                    _write_file_atomic_direct(
                        dst,
                        os.fspath(bak_path),
                        0o600,
                        expected_sha256=exp_sha,
                        parent_root=os.fspath(rollback_dir),
                    )
                except TxError as exc:
                    if exp_sha is not None and "SHA-256 mismatch" in exc.message:
                        raise TxError(
                            "HOST_DRIFT_CONFLICT",
                            f"Host file content changed during backup: {rel_path}",
                        ) from exc
                    raise
                records[rel_path] = {
                    "kind": "file",
                    "mode": mode,
                    "backup": os.fspath(bak_path),
                }
            elif stat.S_ISDIR(st.st_mode):
                if expected_host is not None and rel_path in expected_host:
                    raise TxError("HOST_DRIFT_CONFLICT", f"Host entry replaced with directory before backup: {rel_path}")
                records[rel_path] = {
                    "kind": "dir",
                    "mode": stat.S_IMODE(st.st_mode),
                }
            else:
                raise TxError("COMMIT_FAILED", f"Refusing to commit over special host entry: {rel_path}")
        finally:
            _close_fd_quiet(dir_fd)

    _write_json_atomic(rollback_dir / "journal.json", records)
    return records


def _rollback_host_mutations(
    workspace_real: str,
    backup_records: dict[str, dict[str, Any]],
    mutated_paths: list[str],
    created_dirs: list[str],
    pruned_dirs: list[tuple[str, int]],
    *,
    expected_host: dict[str, dict[str, Any]] | None = None,
    expected_written: dict[str, dict[str, Any]] | None = None,
) -> None:
    """Restore host workspace entries from undo journal after a mid-commit error.

    Collects per-path errors and conflicts so one bad path never prevents other
    paths from restoring, and never clobbers concurrent host edits or removes
    unexpected host directories.
    """
    parent_restore_modes: dict[str, int] = {}
    rollback_errors: list[str] = []

    def _safe_stat_for_rollback(dst: str, rel_path: str) -> os.stat_result | None:
        try:
            return _stat_nofollow_dirfd(dst, root_dir=workspace_real)
        except NotADirectoryError:
            _ensure_no_symlink_parents(workspace_real, rel_path)
            return None

    def _ensure_parent_writable(path: str) -> None:
        parent = os.path.dirname(path)
        if not _is_within(parent, workspace_real):
            return
        if parent == workspace_real:
            pst = os.lstat(parent)
            if stat.S_ISDIR(pst.st_mode):
                pmode = stat.S_IMODE(pst.st_mode)
                if (pmode & 0o700) != 0o700:
                    if parent not in parent_restore_modes:
                        parent_restore_modes[parent] = pmode
                    os.chmod(parent, pmode | 0o700)
            return
        pst = _stat_nofollow_dirfd(parent, root_dir=workspace_real)
        if pst is not None and stat.S_ISDIR(pst.st_mode):
            pmode = stat.S_IMODE(pst.st_mode)
            if (pmode & 0o700) != 0o700:
                if parent not in parent_restore_modes:
                    parent_restore_modes[parent] = pmode
                _chmod_nofollow(parent, pmode | 0o700, root_dir=workspace_real, allow_dir=True)

    reversed_mutated: list[str] = []
    seen_mutated: set[str] = set()
    for rel_path in reversed(mutated_paths):
        if rel_path in seen_mutated:
            continue
        seen_mutated.add(rel_path)
        reversed_mutated.append(rel_path)

    # Phase 1: remove newly added paths & unlink files/symlinks blocking directory restoration.
    for rel_path in reversed_mutated:
        rec = backup_records.get(rel_path)
        if rec is None:
            continue
        kind = rec["kind"]
        if kind not in ("missing", "dir"):
            continue
        dst = os.path.normpath(os.path.join(workspace_real, rel_path))
        if not _is_within(dst, workspace_real):
            rollback_errors.append(f"{rel_path}: rollback path escapes workspace")
            continue
        try:
            _ensure_parent_writable(dst)
            st = _safe_stat_for_rollback(dst, rel_path)
            if st is None:
                continue
            if kind == "missing":
                if stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode):
                    rollback_errors.append(
                        f"{rel_path}: unexpected directory at added path during rollback; left intact"
                    )
                    continue
                if expected_written is not None and rel_path in expected_written:
                    ok_w, _reason_w = _verify_host_entry_matches(
                        workspace_real, rel_path, expected_written[rel_path]
                    )
                    if not ok_w:
                        rollback_errors.append(
                            f"{rel_path}: concurrent host edit at added path during rollback; left intact"
                        )
                        continue
                _unlink_nofollow(dst, root_dir=workspace_real)
            elif kind == "dir":
                if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                    if expected_written is not None and rel_path in expected_written:
                        ok_w, _reason_w = _verify_host_entry_matches(
                            workspace_real, rel_path, expected_written[rel_path]
                        )
                        if not ok_w:
                            rollback_errors.append(
                                f"{rel_path}: concurrent host entry blocking dir restore; left intact"
                            )
                            continue
                    _unlink_nofollow(dst, root_dir=workspace_real)
        except BaseException as exc:
            rollback_errors.append(f"{rel_path}: phase1 failed: {exc}")

    for rel_dir, _ in sorted(pruned_dirs, key=lambda item: item[0].count("/")):
        full_dir = os.path.normpath(os.path.join(workspace_real, rel_dir))
        if not _is_within(full_dir, workspace_real):
            rollback_errors.append(f"{rel_dir}: rollback directory escapes workspace")
            continue
        try:
            _ensure_parent_writable(full_dir)
            st = _safe_stat_for_rollback(full_dir, rel_dir)
            if st is not None and (stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode)):
                rollback_errors.append(
                    f"{rel_dir}: concurrent host entry blocking pruned dir restore; left intact"
                )
                continue
        except BaseException as exc:
            rollback_errors.append(f"{rel_dir}: phase1 pruned-dir blocker failed: {exc}")

    # Phase 2: remove newly created empty directories deepest-first.
    for rel_dir in sorted(set(created_dirs), key=lambda p: p.count("/"), reverse=True):
        full_dir = os.path.normpath(os.path.join(workspace_real, rel_dir))
        if not _is_within(full_dir, workspace_real):
            continue
        try:
            _ensure_parent_writable(full_dir)
            st = _safe_stat_for_rollback(full_dir, rel_dir)
            if st is not None and stat.S_ISDIR(st.st_mode):
                try:
                    _rmdir_nofollow(full_dir, root_dir=workspace_real)
                except OSError:
                    pass
        except BaseException as exc:
            rollback_errors.append(f"{rel_dir}: phase2 failed: {exc}")

    # Phase 3: recreate pruned directories shallowest-first with writable mode.
    pruned_modes: dict[str, int] = {}
    for rel_dir, dmode in sorted(pruned_dirs, key=lambda item: item[0].count("/")):
        full_dir = os.path.normpath(os.path.join(workspace_real, rel_dir))
        pruned_modes[rel_dir] = dmode
        try:
            _ensure_parent_writable(full_dir)
            st = _safe_stat_for_rollback(full_dir, rel_dir)
            if st is None:
                _mkdir_nofollow(full_dir, dmode | 0o700, root_dir=workspace_real)
                _chmod_nofollow(full_dir, dmode | 0o700, root_dir=workspace_real, allow_dir=True)
        except BaseException as exc:
            rollback_errors.append(f"{rel_dir}: phase3 failed: {exc}")

    # Phase 4: restore pre-existing file, symlink, and dir backups.
    for rel_path in reversed_mutated:
        rec = backup_records.get(rel_path)
        if rec is None or rec["kind"] == "missing":
            continue
        dst = os.path.normpath(os.path.join(workspace_real, rel_path))
        kind = rec["kind"]
        try:
            _ensure_parent_writable(dst)
            st = _safe_stat_for_rollback(dst, rel_path)
            if kind == "file":
                if st is not None:
                    if stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode):
                        _rmdir_nofollow(dst, root_dir=workspace_real)
                    else:
                        orig_entry = expected_host.get(rel_path) if expected_host is not None else None
                        if orig_entry is not None:
                            ok_orig, _ = _verify_host_entry_matches(workspace_real, rel_path, orig_entry)
                            if ok_orig:
                                continue
                        written_entry = expected_written.get(rel_path) if expected_written is not None else None
                        if orig_entry is not None or written_entry is not None:
                            ok_written = False
                            if written_entry is not None:
                                ok_written, _ = _verify_host_entry_matches(workspace_real, rel_path, written_entry)
                            if not ok_written:
                                rollback_errors.append(
                                    f"{rel_path}: concurrent host modification detected during rollback; left intact"
                                )
                                continue
                _write_file_atomic_direct(
                    rec["backup"],
                    dst,
                    int(rec["mode"]),
                    parent_root=workspace_real,
                )
            elif kind == "symlink":
                if st is not None:
                    if stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode):
                        _rmdir_nofollow(dst, root_dir=workspace_real)
                    else:
                        orig_entry = expected_host.get(rel_path) if expected_host is not None else None
                        if orig_entry is not None:
                            ok_orig, _ = _verify_host_entry_matches(workspace_real, rel_path, orig_entry)
                            if ok_orig:
                                continue
                        written_entry = expected_written.get(rel_path) if expected_written is not None else None
                        if orig_entry is not None or written_entry is not None:
                            ok_written = False
                            if written_entry is not None:
                                ok_written, _ = _verify_host_entry_matches(workspace_real, rel_path, written_entry)
                            if not ok_written:
                                rollback_errors.append(
                                    f"{rel_path}: concurrent host symlink modification detected during rollback; left intact"
                                )
                                continue
                _replace_symlink_atomic(dst, rec["target"], root_dir=workspace_real)
            elif kind == "dir":
                if st is not None and (stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode)):
                    if expected_written is not None and rel_path in expected_written:
                        ok_w, _ = _verify_host_entry_matches(workspace_real, rel_path, expected_written[rel_path])
                        if not ok_w:
                            rollback_errors.append(
                                f"{rel_path}: concurrent host entry blocking dir restore; left intact"
                            )
                            continue
                    _unlink_nofollow(dst, root_dir=workspace_real)
                    st = None
                dmode = int(rec["mode"])
                if st is None:
                    _mkdir_nofollow(dst, dmode | 0o700, root_dir=workspace_real)
                _chmod_nofollow(dst, dmode | 0o700, root_dir=workspace_real, allow_dir=True)
                pruned_modes[rel_path] = dmode
        except BaseException as exc:
            rollback_errors.append(f"{rel_path}: phase4 failed: {exc}")

    # Phase 5: restore exact directory modes deepest-first.
    for rel_dir, dmode in sorted(pruned_modes.items(), key=lambda item: item[0].count("/"), reverse=True):
        full_dir = os.path.normpath(os.path.join(workspace_real, rel_dir))
        try:
            st = _safe_stat_for_rollback(full_dir, rel_dir)
            if st is not None and stat.S_ISDIR(st.st_mode):
                _chmod_nofollow(full_dir, dmode, root_dir=workspace_real, allow_dir=True)
        except BaseException as exc:
            rollback_errors.append(f"{rel_dir}: phase5 dir mode restore failed: {exc}")

    for parent_path, pmode in sorted(parent_restore_modes.items(), key=lambda item: item[0].count("/"), reverse=True):
        try:
            if parent_path == workspace_real:
                pst = os.lstat(parent_path)
                if stat.S_ISDIR(pst.st_mode):
                    os.chmod(parent_path, pmode)
                continue
            pst = _stat_nofollow_dirfd(parent_path, root_dir=workspace_real)
            if pst is not None and stat.S_ISDIR(pst.st_mode):
                _chmod_nofollow(parent_path, pmode, root_dir=workspace_real, allow_dir=True)
        except BaseException as exc:
            rollback_errors.append(f"{parent_path}: phase5 parent mode restore failed: {exc}")

    if rollback_errors:
        raise TxError("COMMIT_ROLLBACK_FAILED", "; ".join(rollback_errors[:10]))


def tx_begin(
    workspace: Path | str,
    *,
    state_dir: Path | str | None = None,
    require_os_sandbox: bool = True,
    allow_linked_worktree: bool = False,
) -> TxSession:
    """Create an isolated transactional sandbox copy of workspace."""
    workspace_real = os.path.realpath(os.fspath(workspace))
    if not os.path.isdir(workspace_real):
        raise TxError("INVALID_POLICY", f"Workspace does not exist or is not a directory: {workspace_real}")
    if not isinstance(require_os_sandbox, bool):
        raise TxError("INVALID_POLICY", "require_os_sandbox must be a bool")
    if not isinstance(allow_linked_worktree, bool):
        raise TxError("INVALID_POLICY", "allow_linked_worktree must be a bool")

    seatbelt_usable = _is_sandbox_exec_usable()
    if require_os_sandbox and not seatbelt_usable:
        raise TxError("SANDBOX_UNAVAILABLE", f"macOS Seatbelt ({SANDBOX_EXEC_PATH}) is unavailable or unusable")

    state_dir_real = _resolve_state_dir(state_dir)
    if _same_path_case(state_dir_real.as_posix(), workspace_real):
        raise TxError("INVALID_POLICY", "state_dir cannot be the same directory as workspace")
    exclude_rel: str | None = None
    if _is_within_case(state_dir_real.as_posix(), workspace_real):
        rel = os.path.relpath(state_dir_real.as_posix(), workspace_real)
        exclude_rel = _validate_exclude_rel(rel.replace(os.sep, "/"))

    stripped_root_gitfile = _check_git_safety(
        workspace_real,
        allow_linked_worktree=allow_linked_worktree,
        exclude_rel=exclude_rel,
    )

    session_id = f"tx_{_now_ms()}_{secrets.token_hex(6)}"
    sdir = _session_dir(state_dir_real, session_id)
    sandbox_dir = sdir / "workspace"
    home_dir = sdir / "home"
    tmp_dir = sdir / "tmp"

    sdir.mkdir(parents=True, exist_ok=False)
    home_dir.mkdir(parents=True, exist_ok=True)
    tmp_dir.mkdir(parents=True, exist_ok=True)

    try:
        special_rels: list[str] = []
        baseline = _snapshot_tree(
            workspace_real,
            exclude_rel=exclude_rel,
            special_out=special_rels,
            exclude_root_git=stripped_root_gitfile,
        )
        sandbox_real_str = os.path.realpath(os.fspath(sandbox_dir))
        used_cow = _clone_tree_cp_cow(workspace_real, sandbox_real_str, exclude_rel, special_rels=special_rels)
        if not used_cow:
            _clone_tree_copytree(workspace_real, sandbox_real_str, exclude_rel, special_rels=special_rels)
        if stripped_root_gitfile:
            cloned_root_git = _find_child_ci(sandbox_real_str, ".git")
            if cloned_root_git is not None and os.path.lexists(cloned_root_git):
                if os.path.isdir(cloned_root_git) and not os.path.islink(cloned_root_git):
                    _rmtree_force(cloned_root_git)
                else:
                    os.unlink(cloned_root_git)

        if seatbelt_usable:
            isolation_level = "seatbelt_apfs_cow" if used_cow else "seatbelt_copy"
        else:
            isolation_level = "unsandboxed_copy"

        created_at_ms = _now_ms()
        session = TxSession(
            session_id=session_id,
            workspace=workspace_real,
            sandbox_dir=sandbox_real_str,
            session_dir=os.path.realpath(os.fspath(sdir)),
            isolation_level=isolation_level,
            created_at_ms=created_at_ms,
            state="open",
        )
        meta = {
            "session_id": session.session_id,
            "workspace": session.workspace,
            "sandbox_dir": session.sandbox_dir,
            "session_dir": session.session_dir,
            "home_dir": os.path.realpath(os.fspath(home_dir)),
            "tmp_dir": os.path.realpath(os.fspath(tmp_dir)),
            "isolation_level": session.isolation_level,
            "created_at_ms": session.created_at_ms,
            "state": session.state,
            "exclude_rel": exclude_rel,
            "stripped_root_gitfile": stripped_root_gitfile,
            "baseline_specials": sorted(set(special_rels)),
        }
        _write_json_atomic(sdir / "baseline.json", baseline)
        _write_json_atomic(sdir / "session.json", meta)
        return session
    except BaseException:
        _rmtree_force(sdir)
        raise


def tx_exec(
    session_id: str,
    cmd: list[str] | str,
    policy: SandboxPolicy | None = None,
    *,
    state_dir: Path | str | None = None,
    env_extra: dict[str, str] | None = None,
    shell: bool = False,
) -> SandboxExecResult:
    """Execute a command inside an open transaction session's sandbox."""
    state_dir_real, sdir, _meta_initial = _load_session_record(session_id, state_dir)
    with _session_lock(sdir):
        state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
        if meta.get("state") != "open":
            raise TxError("INVALID_POLICY", f"Session {session_id} is not open (state={meta.get('state')!r})")
        effective_policy = SandboxPolicy() if policy is None else policy
        deny_controls = (
            os.fspath(sdir / "session.json"),
            os.fspath(sdir / "baseline.json"),
            os.fspath(state_dir_real / "audit.jsonl"),
            os.fspath(sdir / ".tx.lock"),
        )
        return run_sandboxed_command(
            Path(meta["sandbox_dir"]),
            cmd,
            effective_policy,
            env_extra=env_extra,
            shell=shell,
            home_dir=Path(meta["home_dir"]),
            tmp_dir=Path(meta["tmp_dir"]),
            isolation_level_hint=meta.get("isolation_level"),
            _deny_write_paths=deny_controls,
        )


def tx_diff(
    session_id: str,
    *,
    state_dir: Path | str | None = None,
) -> BlastRadius:
    """Compute the BlastRadius between session baseline and current sandbox state."""
    _state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
    if meta.get("state") != "open":
        raise TxError("INVALID_POLICY", f"Session {session_id} is not open (state={meta.get('state')!r})")
    baseline = json.loads((sdir / "baseline.json").read_text(encoding="utf-8"))
    stripped_root_gitfile = bool(meta.get("stripped_root_gitfile", False))
    sandbox_specials: list[str] = []
    sandbox_now = _snapshot_tree(
        meta["sandbox_dir"],
        exclude_rel=None,
        special_out=sandbox_specials,
        exclude_root_git=stripped_root_gitfile,
    )
    if sandbox_specials:
        raise TxError(
            "SPECIAL_FILE_REJECTED",
            f"Refusing special file(s) in sandbox: {', '.join(sorted(set(sandbox_specials))[:5])}",
        )
    return _diff_snapshots(
        baseline,
        sandbox_now,
        sandbox_root=os.path.realpath(meta["sandbox_dir"]),
        workspace_root=os.path.realpath(meta["workspace"]),
    )


def tx_commit(
    session_id: str,
    *,
    allow_sensitive: bool = False,
    drift_mode: str = "whole",
    protected_paths: Sequence[str] | None = None,
    allow_permission_changes: bool = True,
    commit_gate: Callable[[BlastRadius], None] | None = None,
    state_dir: Path | str | None = None,
    telemetry_meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Validate and apply sandbox changes back to the host workspace.

    Per-file replacement uses atomic ``os.replace``. Before mutating host paths,
    affected entries are snapshotted into an undo journal under the session
    directory so in-process mid-commit errors automatically roll back cleanly.
    This is a user-space rollback mechanism, not kernel-crash / power-loss ACID.
    """
    _validate_drift_mode(drift_mode)
    validated_protected = _validate_protected_paths(protected_paths)
    validated_telemetry = _validate_telemetry_meta(telemetry_meta)
    if not isinstance(allow_permission_changes, bool):
        raise TxError("INVALID_POLICY", "allow_permission_changes must be a bool")
    if commit_gate is not None and not callable(commit_gate):
        raise TxError("INVALID_POLICY", "commit_gate must be callable or None")
    state_dir_real, sdir, _meta_initial = _load_session_record(session_id, state_dir)
    with _session_lock(sdir):
        _state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
        if meta.get("state") != "open":
            raise TxError("COMMIT_FAILED", f"Session {session_id} is already {meta.get('state')!r}")

        workspace_real = os.path.realpath(meta["workspace"])
        sandbox_real = os.path.realpath(meta["sandbox_dir"])
        if not os.path.isdir(workspace_real) or not os.path.isdir(sandbox_real):
            raise TxError("COMMIT_FAILED", "Session workspace or sandbox_dir is missing")
        if _same_path_case(workspace_real, sandbox_real):
            raise TxError("COMMIT_FAILED", "Session workspace and sandbox_dir must be distinct")
        exclude_rel = _validate_exclude_rel(meta.get("exclude_rel"))
        stripped_root_gitfile = bool(meta.get("stripped_root_gitfile", False))
        baseline = json.loads((sdir / "baseline.json").read_text(encoding="utf-8"))

        baseline_specials = set(meta.get("baseline_specials") or [])
        host_specials: list[str] = []
        host_now = _snapshot_tree(
            workspace_real,
            exclude_rel=exclude_rel,
            special_out=host_specials,
            exclude_root_git=stripped_root_gitfile,
        )
        new_host_specials = sorted(set(host_specials) - baseline_specials)
        if new_host_specials:
            raise TxError(
                "SPECIAL_FILE_REJECTED",
                f"Refusing commit due to new special file(s) in host workspace: {', '.join(new_host_specials[:5])}",
            )
        ignored_unrelated_drift: list[str] = []
        if drift_mode == "whole":
            if host_now != baseline:
                drift = _diff_snapshots(baseline, host_now)
                drifted_paths = sorted(
                    set(drift.added)
                    | set(drift.modified)
                    | set(drift.deleted)
                    | set(drift.permission_changes)
                    | set(drift.symlink_changes)
                )
                preview = ", ".join(drifted_paths[:5])
                raise TxError(
                    "HOST_DRIFT_CONFLICT",
                    f"Host workspace changed since tx_begin ({len(drifted_paths)} path(s): {preview})"
                    "; re-base from updated host or retry with drift_mode='touched' for unrelated drift",
                )
            sandbox_specials: list[str] = []
            sandbox_now = _snapshot_tree(
                sandbox_real,
                exclude_rel=None,
                special_out=sandbox_specials,
                exclude_root_git=stripped_root_gitfile,
            )
            if sandbox_specials:
                raise TxError(
                    "SPECIAL_FILE_REJECTED",
                    f"Refusing to commit special file(s) from sandbox: {', '.join(sorted(set(sandbox_specials))[:5])}",
                )
            blast = _diff_snapshots(
                baseline,
                sandbox_now,
                sandbox_root=sandbox_real,
                workspace_root=workspace_real,
            )
        else:
            sandbox_specials = []
            sandbox_now = _snapshot_tree(
                sandbox_real,
                exclude_rel=None,
                special_out=sandbox_specials,
                exclude_root_git=stripped_root_gitfile,
            )
            if sandbox_specials:
                raise TxError(
                    "SPECIAL_FILE_REJECTED",
                    f"Refusing to commit special file(s) from sandbox: {', '.join(sorted(set(sandbox_specials))[:5])}",
                )
            blast = _diff_snapshots(
                baseline,
                sandbox_now,
                sandbox_root=sandbox_real,
                workspace_root=workspace_real,
            )
            if host_now != baseline:
                drift = _diff_snapshots(baseline, host_now)
                drifted_paths = sorted(
                    set(drift.added)
                    | set(drift.modified)
                    | set(drift.deleted)
                    | set(drift.permission_changes)
                    | set(drift.symlink_changes)
                )
                sandbox_touched = sorted(
                    set(blast.added)
                    | set(blast.modified)
                    | set(blast.deleted)
                    | set(blast.permission_changes)
                    | set(blast.symlink_changes)
                )
                touched_keys: set[str] = set()
                for rel_path in sandbox_touched:
                    touched_keys.add(_norm_rel_key(rel_path))
                    entry = sandbox_now.get(rel_path)
                    if entry is not None and entry["kind"] == "symlink":
                        touched_keys.update(
                            _collect_symlink_resolution_keys(sandbox_real, rel_path, entry["target"])
                        )
                        touched_keys.update(
                            _collect_symlink_resolution_keys(workspace_real, rel_path, entry["target"])
                        )
                conflicting_paths: list[str] = []
                for dp in drifted_paths:
                    dp_key = _norm_rel_key(dp)
                    if any(_paths_overlap_case(tk, dp_key) for tk in touched_keys):
                        conflicting_paths.append(dp)
                if conflicting_paths:
                    preview = ", ".join(conflicting_paths[:5])
                    raise TxError(
                        "HOST_DRIFT_CONFLICT",
                        f"Host workspace drifted on conflicting path(s) ({len(conflicting_paths)}): {preview}"
                        "; re-base from updated host file",
                    )
                ignored_unrelated_drift = drifted_paths

        # Never allow sandbox changes to touch a nested state_dir (or its ancestor path),
        # matching case-insensitively so APFS case aliases cannot bypass the guard.
        if exclude_rel:
            exclude_key = _norm_rel_key(exclude_rel)
            if exclude_key:
                all_changed = sorted(
                    set(blast.added)
                    | set(blast.modified)
                    | set(blast.deleted)
                    | set(blast.permission_changes)
                    | set(blast.symlink_changes)
                )
                state_dir_touched = []
                for p in all_changed:
                    p_key = _norm_rel_key(p)
                    if (
                        p_key == exclude_key
                        or p_key.startswith(exclude_key + "/")
                        or exclude_key.startswith(p_key + "/")
                    ):
                        state_dir_touched.append(p)
                if state_dir_touched:
                    raise TxError(
                        "COMMIT_FAILED",
                        f"Refusing to commit changes touching nested state_dir: {', '.join(state_dir_touched[:5])}",
                    )

        # Re-check all added, modified, or newly escaping symlinks against the host workspace root.
        host_escaping: list[str] = list(blast.escaping_symlinks)
        symlinks_to_check = set(blast.added) | set(blast.modified) | set(blast.symlink_changes) | set(blast.escaping_symlinks)
        for rel_path in symlinks_to_check:
            entry = sandbox_now.get(rel_path)
            if entry is not None and entry["kind"] == "symlink":
                if _check_symlink_target_for_host(workspace_real, sandbox_real, rel_path, entry["target"]):
                    if rel_path not in host_escaping:
                        host_escaping.append(rel_path)
        host_escaping.sort()
        if host_escaping:
            blast.escaping_symlinks = host_escaping
            raise TxError(
                "SYMLINK_ESCAPE_REJECTED",
                f"Refusing to commit escaping symlink(s): {', '.join(host_escaping[:5])}",
            )

        if blast.sensitive_paths_touched and not allow_sensitive:
            raise TxError(
                "SENSITIVE_PATH_REJECTED",
                f"Refusing to commit sensitive path(s): {', '.join(blast.sensitive_paths_touched[:5])}",
            )

        all_touched = sorted(
            set(blast.added)
            | set(blast.modified)
            | set(blast.deleted)
            | set(blast.permission_changes)
            | set(blast.symlink_changes)
        )
        if validated_protected:
            protected_hits = [
                p for p in all_touched
                if any(_matches_protected_pattern(p, pat) for pat in validated_protected)
            ]
            if protected_hits:
                raise TxError(
                    "PROTECTED_PATH_REJECTED",
                    f"Refusing to commit protected path(s): {', '.join(protected_hits[:5])}",
                )

        if not allow_permission_changes and blast.permission_changes:
            raise TxError(
                "PERMISSION_CHANGE_REJECTED",
                f"Refusing to commit permission change(s): {', '.join(blast.permission_changes[:5])}",
            )

        deleted_parent_dirs: set[str] = set()
        # Freeze plan tuples before running commit_gate so callback mutations cannot desync checks.
        deleted = tuple(blast.deleted)
        deleted_set = set(deleted)
        deleted_keys = {_norm_rel_key(p) for p in deleted_set}
        to_write = tuple(
            sorted(set(blast.added) | set(blast.modified) | (set(blast.symlink_changes) & set(sandbox_now.keys())))
        )
        handled_writes = set(to_write)
        chmod_only = tuple(sorted(p for p in blast.permission_changes if p not in handled_writes and p in sandbox_now))
        affected_paths = sorted(deleted_set | handled_writes | set(chmod_only))
        case_rename_writes = {
            p for p in to_write if p not in host_now and _norm_rel_key(p) in deleted_keys
        }

        def _has_deleted_ancestor(rel_path: str) -> bool:
            parts = rel_path.split("/")[:-1]
            cur = ""
            for part in parts:
                cur = f"{cur}/{part}" if cur else part
                if _norm_rel_key(cur) in deleted_keys:
                    return True
            return False

        expected_dir_keys_to_replace: set[str] = set()
        for rel_path in to_write:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                continue
            _ensure_no_symlink_parents(workspace_real, rel_path)
            if rel_path in case_rename_writes or _has_deleted_ancestor(rel_path):
                continue
            try:
                st_pre = _stat_nofollow_dirfd(dst, root_dir=workspace_real)
            except (NotADirectoryError, OSError) as exc:
                if isinstance(exc, NotADirectoryError) or exc.errno == errno.ELOOP:
                    raise TxError("COMMIT_FAILED", f"Invalid or symlink parent for write target: {rel_path}") from exc
                raise
            if st_pre is not None and stat.S_ISDIR(st_pre.st_mode):
                expected_dir_keys_to_replace.add(_norm_rel_key(rel_path))

        if commit_gate is not None:
            try:
                commit_gate(blast)
            except TxError:
                raise
            except Exception as exc:
                raise TxError("COMMIT_GATE_REJECTED", f"Commit gate rejected transaction: {exc}") from exc

            # Close commit_gate host-edit race window before backup or any host mutation.
            if drift_mode == "whole":
                post_gate_specials: list[str] = []
                host_after_gate = _snapshot_tree(
                    workspace_real,
                    exclude_rel=exclude_rel,
                    special_out=post_gate_specials,
                    exclude_root_git=stripped_root_gitfile,
                )
                new_pg_specials = sorted(set(post_gate_specials) - baseline_specials)
                if new_pg_specials:
                    raise TxError(
                        "SPECIAL_FILE_REJECTED",
                        f"Host workspace gained special file(s) during commit_gate: {', '.join(new_pg_specials[:5])}",
                    )
                if host_after_gate != host_now:
                    drift_pg = _diff_snapshots(host_now, host_after_gate)
                    drifted_pg = sorted(
                        set(drift_pg.added)
                        | set(drift_pg.modified)
                        | set(drift_pg.deleted)
                        | set(drift_pg.permission_changes)
                        | set(drift_pg.symlink_changes)
                    )
                    preview_pg = ", ".join(drifted_pg[:5])
                    raise TxError(
                        "HOST_DRIFT_CONFLICT",
                        f"Host workspace changed during commit_gate ({len(drifted_pg)} path(s): {preview_pg})",
                    )
            gate_mismatches: list[str] = []
            for rel_path in affected_paths:
                if rel_path in case_rename_writes or (rel_path in handled_writes and _has_deleted_ancestor(rel_path)):
                    continue
                ok, reason = _verify_host_entry_matches(
                    workspace_real,
                    rel_path,
                    host_now.get(rel_path),
                    expected_is_dir=(_norm_rel_key(rel_path) in expected_dir_keys_to_replace),
                )
                if not ok:
                    gate_mismatches.append(reason)
            if gate_mismatches:
                raise TxError(
                    "HOST_DRIFT_CONFLICT",
                    f"Host workspace changed during commit_gate ({len(gate_mismatches)} path(s): {', '.join(gate_mismatches[:5])})",
                )

        # Pre-validate every path before mutating the host workspace so failures never leave partial deletes.
        for rel_path in deleted:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved delete path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)
        for rel_path in to_write:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved write path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)
            if rel_path in case_rename_writes or _has_deleted_ancestor(rel_path):
                continue
            try:
                st_check = _stat_nofollow_dirfd(dst, root_dir=workspace_real)
            except (NotADirectoryError, OSError) as exc:
                if isinstance(exc, NotADirectoryError) or exc.errno == errno.ELOOP:
                    raise TxError("COMMIT_FAILED", f"Invalid or symlink parent for write target: {rel_path}") from exc
                raise
            if st_check is not None and stat.S_ISDIR(st_check.st_mode):
                # Only safe if all remaining direct/nested entries are scheduled for deletion.
                prefix = _norm_rel_key(rel_path) + "/"
                for host_rel in host_now:
                    if _norm_rel_key(host_rel).startswith(prefix) and host_rel not in deleted_set:
                        raise TxError(
                            "COMMIT_FAILED",
                            f"Refusing to replace non-empty directory with file/symlink: {rel_path}",
                        )
        for rel_path in chmod_only:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved chmod path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)

        rollback_dir = sdir / "rollback"
        backup_records = _backup_host_for_rollback(
            workspace_real,
            rollback_dir,
            affected_paths,
            expected_host=host_now,
            case_rename_writes=case_rename_writes,
        )
        mutated_paths: list[str] = []
        created_dirs: list[str] = []
        pruned_dirs: list[tuple[str, int]] = []

        try:
            # 1. Remove deleted files and symlinks first (handles file -> dir replacements).
            for rel_path in deleted:
                dst = os.path.normpath(os.path.join(workspace_real, rel_path))
                _ensure_no_symlink_parents(workspace_real, rel_path)
                ok, reason = _verify_host_entry_matches(
                    workspace_real,
                    rel_path,
                    host_now.get(rel_path),
                )
                if not ok:
                    raise TxError("HOST_DRIFT_CONFLICT", f"Host target changed before delete: {reason}")
                mutated_paths.append(rel_path)
                _unlink_nofollow(dst, root_dir=workspace_real)
                parent = os.path.dirname(rel_path)
                if parent and parent != ".":
                    deleted_parent_dirs.add(parent)

            # 2. Prune directories emptied by deletions (handles dir -> file/symlink replacements).
            if deleted_parent_dirs:
                _prune_empty_dirs(workspace_real, deleted_parent_dirs, pruned_out=pruned_dirs)
            pruned_dir_keys = {_norm_rel_key(rel_dir) for rel_dir, _ in pruned_dirs}

            # 3. Also handle case where a new file/symlink replaces an existing empty directory.
            for rel_path in to_write:
                dst = os.path.normpath(os.path.join(workspace_real, rel_path))
                _ensure_no_symlink_parents(workspace_real, rel_path)
                rk = _norm_rel_key(rel_path)
                ok, reason = _verify_host_entry_matches(
                    workspace_real,
                    rel_path,
                    host_now.get(rel_path),
                    expected_is_dir=(rk in expected_dir_keys_to_replace and rk not in pruned_dir_keys),
                )
                if not ok:
                    raise TxError("HOST_DRIFT_CONFLICT", f"Host target changed before write: {reason}")
                st_dst = _stat_nofollow_dirfd(dst, root_dir=workspace_real)
                if st_dst is not None and stat.S_ISDIR(st_dst.st_mode):
                    dmode = stat.S_IMODE(st_dst.st_mode)
                    pruned_dirs.append((rel_path, dmode))
                    _rmdir_nofollow(dst, root_dir=workspace_real)
                _ensure_parent_dirs_tracked(workspace_real, rel_path, created_dirs)
                mutated_paths.append(rel_path)
                entry = sandbox_now[rel_path]
                src = os.path.join(sandbox_real, rel_path)
                if entry["kind"] == "symlink":
                    _replace_symlink_atomic(dst, entry["target"], root_dir=workspace_real)
                else:
                    tok_sha = _ACTIVE_COPY_SHA256.set(str(entry["sha256"]))
                    tok_root = _ACTIVE_WRITE_ROOT.set(workspace_real)
                    tok_link = _ACTIVE_COPY_REQUIRE_SINGLE_LINK.set(
                        not _is_sensitive_path(rel_path) and is_env_template_path(rel_path)
                    )
                    try:
                        _write_file_atomic_from_sandbox(src, dst, int(entry["mode"]))
                    finally:
                        _ACTIVE_COPY_REQUIRE_SINGLE_LINK.reset(tok_link)
                        _ACTIVE_WRITE_ROOT.reset(tok_root)
                        _ACTIVE_COPY_SHA256.reset(tok_sha)

            # 4. Apply permission-only updates without following symlinks.
            for rel_path in chmod_only:
                dst = os.path.normpath(os.path.join(workspace_real, rel_path))
                _ensure_no_symlink_parents(workspace_real, rel_path)
                entry = sandbox_now[rel_path]
                if entry["kind"] == "file":
                    ok, reason = _verify_host_entry_matches(
                        workspace_real,
                        rel_path,
                        host_now.get(rel_path),
                    )
                    if not ok:
                        raise TxError("HOST_DRIFT_CONFLICT", f"Host target changed before chmod: {reason}")
                    mutated_paths.append(rel_path)
                    _chmod_nofollow(dst, int(entry["mode"]), root_dir=workspace_real)
        except BaseException as exc:
            try:
                _rollback_host_mutations(
                    workspace_real,
                    backup_records,
                    mutated_paths,
                    created_dirs,
                    pruned_dirs,
                    expected_host=host_now,
                    expected_written=sandbox_now,
                )
            except BaseException as rb_exc:
                meta["state"] = "rollback_failed"
                meta["rollback_failed_at_ms"] = _now_ms()
                _write_json_atomic(sdir / "session.json", meta)
                _append_audit_record(
                    state_dir_real,
                    {
                        "event": "commit_rollback_failed",
                        "session_id": session_id,
                        "workspace": workspace_real,
                        "error": str(exc),
                        "rollback_error": str(rb_exc),
                        "timestamp_ms": _now_ms(),
                    },
                )
                raise TxError(
                    "COMMIT_ROLLBACK_FAILED",
                    f"Commit failed ({exc}) and rollback encountered error (backup preserved at {rollback_dir}): {rb_exc}",
                ) from rb_exc
            _rmtree_force(rollback_dir)
            _append_audit_record(
                state_dir_real,
                {
                    "event": "commit_rolled_back",
                    "session_id": session_id,
                    "workspace": workspace_real,
                    "error": str(exc),
                    "restored_paths": len(set(mutated_paths)),
                    "timestamp_ms": _now_ms(),
                },
            )
            if isinstance(exc, TxError):
                code = exc.code if exc.code == "HOST_DRIFT_CONFLICT" else "COMMIT_FAILED"
                raise TxError(
                    code,
                    f"{exc.message} (rolled back cleanly)",
                ) from exc
            if isinstance(exc, OSError):
                raise TxError(
                    "COMMIT_FAILED",
                    f"Failed applying changes to workspace (rolled back cleanly): {exc}",
                ) from exc
            raise

        committed_at_ms = _now_ms()
        meta["state"] = "committed"
        meta["committed_at_ms"] = committed_at_ms
        _write_json_atomic(sdir / "session.json", meta)

        commit_audit_record: dict[str, Any] = {
            "event": "commit",
            "session_id": session_id,
            "workspace": workspace_real,
            "isolation_level": meta["isolation_level"],
            "allow_sensitive": allow_sensitive,
            "drift_mode": drift_mode,
            "protected_paths": list(validated_protected),
            "allow_permission_changes": allow_permission_changes,
            "ignored_unrelated_drift": list(ignored_unrelated_drift),
            "timestamp_ms": committed_at_ms,
            "blast_radius": blast.to_dict(),
        }
        if validated_telemetry is not None:
            commit_audit_record.update(validated_telemetry)
            commit_audit_record["policy_notices"] = list(blast.policy_notices)
        audit_path = _append_audit_record(state_dir_real, commit_audit_record)

        _rmtree_force(rollback_dir)
        _rmtree_force(meta["sandbox_dir"])
        _rmtree_force(meta["home_dir"])
        _rmtree_force(meta["tmp_dir"])

        noop = not (
            blast.added
            or blast.modified
            or blast.deleted
            or blast.permission_changes
            or blast.symlink_changes
        )

        return {
            "session_id": session_id,
            "workspace": workspace_real,
            "status": "committed",
            "noop": noop,
            "isolation_level": meta["isolation_level"],
            "blast_radius": blast.to_dict(),
            "audit_log": os.fspath(audit_path),
            "drift_mode": drift_mode,
            "protected_paths": list(validated_protected),
            "allow_permission_changes": allow_permission_changes,
            "ignored_unrelated_drift": list(ignored_unrelated_drift),
        }


def tx_abort(
    session_id: str,
    *,
    state_dir: Path | str | None = None,
    telemetry_meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Discard an ephemeral transaction session without touching the host workspace."""
    validated_telemetry = _validate_telemetry_meta(telemetry_meta)
    state_dir_real, sdir, _meta_initial = _load_session_record(session_id, state_dir)
    with _session_lock(sdir):
        _state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
        if meta.get("state") == "committed":
            raise TxError("INVALID_POLICY", f"Cannot abort already committed session {session_id}")
        if meta.get("state") == "rollback_failed" or (sdir / "rollback" / "journal.json").exists():
            raise TxError(
                "INVALID_POLICY",
                f"Cannot abort session {session_id} after failed rollback; backup preserved at {sdir / 'rollback'}",
            )
        workspace_real = meta["workspace"]
        isolation_level = meta["isolation_level"]
        aborted_at_ms = _now_ms()

    _rmtree_force(sdir)

    abort_audit_record: dict[str, Any] = {
        "event": "abort",
        "session_id": session_id,
        "workspace": workspace_real,
        "isolation_level": isolation_level,
        "timestamp_ms": aborted_at_ms,
    }
    if validated_telemetry is not None:
        abort_audit_record.update(validated_telemetry)
        abort_audit_record["policy_notices"] = []
    audit_path = _append_audit_record(state_dir_real, abort_audit_record)

    return {
        "session_id": session_id,
        "workspace": workspace_real,
        "status": "aborted",
        "isolation_level": isolation_level,
        "audit_log": os.fspath(audit_path),
    }


def tx_run(
    workspace: Path | str,
    cmd: list[str] | str,
    policy: SandboxPolicy | None = None,
    *,
    auto_commit: bool = False,
    commit_on_failure: bool = False,
    allow_sensitive: bool = False,
    drift_mode: str = "whole",
    protected_paths: Sequence[str] | None = None,
    allow_permission_changes: bool = True,
    commit_gate: Callable[[BlastRadius], None] | None = None,
    state_dir: Path | str | None = None,
    env_extra: dict[str, str] | None = None,
    shell: bool = False,
    allow_linked_worktree: bool = False,
) -> dict[str, Any]:
    """Run a single command transactionally and either commit or abort.

    When ``auto_commit=True``, commit is refused if the command exits non-zero
    or times out unless ``commit_on_failure=True`` is explicitly set.
    """
    _validate_drift_mode(drift_mode)
    _validate_protected_paths(protected_paths)
    if not isinstance(allow_permission_changes, bool):
        raise TxError("INVALID_POLICY", "allow_permission_changes must be a bool")
    if commit_gate is not None and not callable(commit_gate):
        raise TxError("INVALID_POLICY", "commit_gate must be callable or None")
    if not isinstance(commit_on_failure, bool):
        raise TxError("INVALID_POLICY", "commit_on_failure must be a bool")
    effective_policy = SandboxPolicy() if policy is None else policy
    session = tx_begin(
        workspace,
        state_dir=state_dir,
        require_os_sandbox=effective_policy.require_os_sandbox,
        allow_linked_worktree=allow_linked_worktree,
    )
    session_closed = False
    try:
        result = tx_exec(
            session.session_id,
            cmd,
            effective_policy,
            state_dir=state_dir,
            env_extra=env_extra,
            shell=shell,
        )
        blast = tx_diff(session.session_id, state_dir=state_dir)
        succeeded = (result.returncode == 0) and (not result.timed_out)
        if auto_commit and (succeeded or commit_on_failure):
            commit_info = tx_commit(
                session.session_id,
                allow_sensitive=allow_sensitive,
                drift_mode=drift_mode,
                protected_paths=protected_paths,
                allow_permission_changes=allow_permission_changes,
                commit_gate=commit_gate,
                state_dir=state_dir,
            )
            session_closed = True
            return {
                "session_id": session.session_id,
                "status": "committed",
                "isolation_level": result.isolation_level,
                "exec_result": {
                    "returncode": result.returncode,
                    "stdout": result.stdout,
                    "stderr": result.stderr,
                    "timed_out": result.timed_out,
                    "isolation_level": result.isolation_level,
                    "duration_ms": result.duration_ms,
                },
                "blast_radius": blast.to_dict(),
                "commit": commit_info,
            }
        abort_info = tx_abort(session.session_id, state_dir=state_dir)
        session_closed = True
        payload: dict[str, Any] = {
            "session_id": session.session_id,
            "status": "aborted",
            "isolation_level": result.isolation_level,
            "exec_result": {
                "returncode": result.returncode,
                "stdout": result.stdout,
                "stderr": result.stderr,
                "timed_out": result.timed_out,
                "isolation_level": result.isolation_level,
                "duration_ms": result.duration_ms,
            },
            "blast_radius": blast.to_dict(),
            "abort": abort_info,
        }
        if auto_commit and not succeeded:
            payload["auto_commit_refused"] = True
            payload["auto_commit_refused_reason"] = (
                "timed_out" if result.timed_out else f"returncode={result.returncode}"
            )
        return payload
    finally:
        if not session_closed:
            try:
                tx_abort(session.session_id, state_dir=state_dir)
            except TxError:
                pass
