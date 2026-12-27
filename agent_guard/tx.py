"""Transactional APFS-COW + macOS Seatbelt command execution.

Zero external dependencies; Python 3.11+ standard library only.
All timeouts, durations, and byte deltas use exact integer arithmetic.
"""

from __future__ import annotations

import errno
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
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SANDBOX_EXEC_PATH = "/usr/bin/sandbox-exec"
DEFAULT_TIMEOUT_MS = 30_000
MAX_CAPTURE_BYTES = 16 * 1024 * 1024
POLL_SLICE_MS = 50
EXIT_DRAIN_MS = 20
REAP_WAIT_SECONDS = 2
COPY_CHUNK_BYTES = 65_536

VALID_NETWORK_MODES = frozenset({"deny", "allow"})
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
    "com.apple.system.notification_center",
    "com.apple.CoreServices.coreservicesd",
    "com.apple.cfprefsd.daemon",
    "com.apple.cfprefsd.agent",
    "com.apple.SecurityServer",
    "com.apple.trustd",
    "com.apple.bsd.dirhelper",
)

_SENSITIVE_BASENAMES = frozenset({".env", "id_rsa", "id_ed25519", ".netrc"})
_SENSITIVE_DIRS = frozenset({".ssh", ".aws"})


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


def _is_sensitive_path(rel_path: str) -> bool:
    normalized = rel_path.replace("\\", "/")
    while normalized.startswith("./"):
        normalized = normalized[2:]
    parts = [p for p in normalized.split("/") if p]
    if not parts:
        return False
    parts_lower = [p.lower() for p in parts]
    if len(parts_lower) >= 2 and parts_lower[0] == ".git" and parts_lower[1] in {"hooks", "config"}:
        return True
    for part in parts_lower[:-1]:
        if part in _SENSITIVE_DIRS:
            return True
    basename_lower = parts_lower[-1]
    if basename_lower in _SENSITIVE_BASENAMES:
        return True
    if basename_lower.startswith(".env."):
        return True
    if basename_lower.endswith(".pem") or basename_lower.endswith(".key"):
        return True
    return False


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


def _is_sandbox_exec_usable() -> bool:
    if not (os.path.isfile(SANDBOX_EXEC_PATH) and os.access(SANDBOX_EXEC_PATH, os.X_OK)):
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
        return False
    return proc.returncode == 0


def _build_seatbelt_profile(
    sandbox_real: str,
    home_real: str,
    tmp_real: str,
    policy: SandboxPolicy,
) -> str:
    extra_write_reals = _dedupe_preserve_order(
        [os.path.realpath(p) for p in policy.allow_write_extra]
    )
    runtime_reads = _runtime_read_subpaths()
    read_subpaths = _dedupe_preserve_order(
        list(_SYSTEM_READ_SUBPATHS)
        + runtime_reads
        + [sandbox_real, home_real, tmp_real]
        + extra_write_reals
    )
    exec_map_subpaths = _dedupe_preserve_order(
        list(_SYSTEM_READ_SUBPATHS)
        + runtime_reads
        + [sandbox_real, home_real, tmp_real]
        + extra_write_reals
    )
    write_subpaths = _dedupe_preserve_order([sandbox_real, tmp_real, home_real] + extra_write_reals)
    metadata_literals = _ancestor_literals(read_subpaths)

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
    for sub in read_subpaths:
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


def _read_nonblocking(fd: int, buf: bytearray) -> bool:
    """Read available bytes from fd. Returns True if EOF or fatal error reached."""
    while True:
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


def _close_fd_quiet(fd: int) -> None:
    try:
        os.close(fd)
    except OSError:
        pass


def _normalize_command(cmd: list[str] | str, shell: bool) -> list[str]:
    if shell:
        if isinstance(cmd, str):
            return ["/bin/sh", "-c", cmd]
        if isinstance(cmd, list) and cmd and all(isinstance(part, str) for part in cmd):
            return ["/bin/sh", "-c", " ".join(cmd)]
        raise TxError("INVALID_POLICY", "With shell=True, cmd must be a string or non-empty list of strings")
    if not isinstance(cmd, list) or not cmd or not all(isinstance(part, str) and part for part in cmd):
        raise TxError("INVALID_POLICY", "With shell=False, cmd must be a non-empty list of non-empty strings")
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
            profile_text = _build_seatbelt_profile(sandbox_real, home_real, tmp_real, policy)
            profile_path.write_text(profile_text, encoding="utf-8")
            launch_argv = [SANDBOX_EXEC_PATH, "-f", os.path.realpath(os.fspath(profile_path))] + argv
            if isolation_level_hint in SEATBELT_ISOLATION_LEVELS:
                isolation_level = isolation_level_hint
            else:
                isolation_level = "seatbelt_direct"
        else:
            launch_argv = argv
            isolation_level = "unsandboxed_copy"

        env = os.environ.copy()
        env["HOME"] = home_real
        env["TMPDIR"] = tmp_real
        env["TEMP"] = tmp_real
        env["TMP"] = tmp_real
        env["GIT_CONFIG_NOSYSTEM"] = "1"
        if env_extra:
            for key, val in env_extra.items():
                if not isinstance(key, str) or not isinstance(val, str):
                    raise TxError("INVALID_POLICY", "env_extra keys and values must be strings")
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
                        # Final drain before closing on HUP/ERR.
                        if not eof:
                            _read_nonblocking(fd, buf)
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

    def _on_error(func: Any, fpath: str, _exc_info: Any) -> None:
        try:
            os.chmod(fpath, 0o700)
        except OSError:
            pass
        try:
            parent = os.path.dirname(fpath)
            if parent:
                os.chmod(parent, 0o700)
        except OSError:
            pass
        func(fpath)

    shutil.rmtree(target, onerror=_on_error)


def _check_git_safety(workspace_real: str) -> None:
    git_path = os.path.join(workspace_real, ".git")
    if not os.path.lexists(git_path):
        return

    if os.path.islink(git_path):
        target_real = os.path.realpath(git_path)
        if not _is_within(target_real, workspace_real):
            raise TxError(
                "LINKED_GIT_UNSAFE",
                f".git symlink points outside workspace ({target_real})",
            )

    if os.path.isfile(git_path):
        snippet = ""
        try:
            with open(git_path, "r", encoding="utf-8", errors="replace") as fh:
                snippet = fh.read(256).strip()
        except OSError:
            pass
        raise TxError(
            "LINKED_GIT_UNSAFE",
            f".git is a file (linked worktree or submodule: {snippet!r})",
        )

    commondir = os.path.join(git_path, "commondir")
    if os.path.lexists(commondir):
        raise TxError("LINKED_GIT_UNSAFE", ".git/commondir detected; refusing to clone linked repository")

    alternates = os.path.join(git_path, "objects", "info", "alternates")
    if os.path.lexists(alternates):
        raise TxError(
            "LINKED_GIT_UNSAFE",
            ".git/objects/info/alternates detected; refusing to clone repository with shared object store",
        )

    if os.path.isdir(git_path):
        for dirpath, dirnames, filenames in os.walk(git_path, topdown=True, followlinks=False):
            for name in list(dirnames) + list(filenames):
                full = os.path.join(dirpath, name)
                if os.path.islink(full):
                    target_real = os.path.realpath(full)
                    if not _is_within(target_real, workspace_real):
                        rel = os.path.relpath(full, workspace_real)
                        raise TxError(
                            "LINKED_GIT_UNSAFE",
                            f"Git metadata symlink escapes workspace: {rel} -> {target_real}",
                        )
                    if name in dirnames:
                        dirnames.remove(name)


def _symlink_escapes(root_real: str, rel_path: str, raw_target: str) -> bool:
    link_full = os.path.join(root_real, rel_path)
    link_parent = os.path.dirname(link_full)
    if os.path.isabs(raw_target):
        lexical = os.path.normpath(raw_target)
    else:
        lexical = os.path.normpath(os.path.join(link_parent, raw_target))
    if not _is_within(lexical, root_real):
        return True
    resolved = os.path.realpath(link_full)
    if not _is_within(resolved, root_real):
        return True
    return False


def _hash_file_nofollow(path: str) -> tuple[str, int]:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags)
    try:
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


def _snapshot_tree(root_real: str, exclude_rel: str | None = None) -> dict[str, dict[str, Any]]:
    snapshot: dict[str, dict[str, Any]] = {}
    excluded_norm = exclude_rel.replace("\\", "/").strip("/") if exclude_rel else None

    def _is_excluded(rel_posix: str) -> bool:
        if not excluded_norm:
            return False
        return rel_posix == excluded_norm or rel_posix.startswith(excluded_norm + "/")

    for dirpath, dirnames, filenames in os.walk(root_real, topdown=True, followlinks=False):
        dirnames.sort()
        filenames.sort()

        kept_dirs: list[str] = []
        for dname in dirnames:
            full = os.path.join(dirpath, dname)
            rel_posix = os.path.relpath(full, root_real).replace(os.sep, "/")
            if _is_excluded(rel_posix):
                continue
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
        dirnames[:] = kept_dirs

        for fname in filenames:
            full = os.path.join(dirpath, fname)
            rel_posix = os.path.relpath(full, root_real).replace(os.sep, "/")
            if _is_excluded(rel_posix):
                continue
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
                sha256_hex, size = _hash_file_nofollow(full)
                snapshot[rel_posix] = {
                    "kind": "file",
                    "sha256": sha256_hex,
                    "mode": stat.S_IMODE(st.st_mode),
                    "size": size,
                }
    return snapshot


def _clone_tree_cp_cow(src_real: str, dst_real: str, exclude_rel: str | None) -> bool:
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
            return True

        os.makedirs(dst_real, exist_ok=True)
        excluded_parts = tuple(p for p in exclude_rel.replace("\\", "/").split("/") if p)

        def _clone_recursive(cur_src: str, cur_dst: str, cur_parts: tuple[str, ...]) -> bool:
            os.makedirs(cur_dst, exist_ok=True)
            for entry in os.scandir(cur_src):
                child_parts = cur_parts + (entry.name,)
                if child_parts == excluded_parts:
                    continue
                child_src = os.path.join(cur_src, entry.name)
                child_dst = os.path.join(cur_dst, entry.name)
                if len(child_parts) < len(excluded_parts) and excluded_parts[: len(child_parts)] == child_parts:
                    if not _clone_recursive(child_src, child_dst, child_parts):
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
        return True
    except OSError:
        _rmtree_force(dst_real)
        return False


def _clone_tree_copytree(src_real: str, dst_real: str, exclude_rel: str | None) -> None:
    excluded_abs = os.path.normpath(os.path.join(src_real, exclude_rel)) if exclude_rel else None

    def _ignore(directory: str, names: list[str]) -> set[str]:
        if excluded_abs is None:
            return set()
        ignored: set[str] = set()
        for name in names:
            cand = os.path.normpath(os.path.join(directory, name))
            if cand == excluded_abs:
                ignored.add(name)
        return ignored

    shutil.copytree(src_real, dst_real, symlinks=True, ignore=_ignore)


def _diff_snapshots(
    baseline: dict[str, dict[str, Any]],
    current: dict[str, dict[str, Any]],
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

    symlink_changes = sorted(set(symlink_changes))
    escaping_symlinks = sorted(set(escaping_symlinks))
    all_touched = set(added) | set(modified) | set(deleted) | set(permission_changes) | set(symlink_changes)
    sensitive_paths_touched = sorted(p for p in all_touched if _is_sensitive_path(p))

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
    )


def _session_dir(state_dir_real: Path, session_id: str) -> Path:
    if not session_id or "/" in session_id or "\\" in session_id or session_id in {".", ".."}:
        raise TxError("SESSION_NOT_FOUND", f"Invalid session_id: {session_id!r}")
    return state_dir_real / "sessions" / session_id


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
    lexical = os.path.normpath(os.path.join(host_parent, raw_target))
    if not _is_within(lexical, workspace_real):
        return True
    resolved_in_sandbox = os.path.realpath(os.path.join(sandbox_real, rel_path))
    if not _is_within(resolved_in_sandbox, sandbox_real):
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


def _write_file_atomic_from_sandbox(src_path: str, dst_path: str, mode: int) -> None:
    parent = os.path.dirname(dst_path)
    os.makedirs(parent, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=parent, prefix=".tx_tmp_")
    try:
        src_flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
        src_fd = os.open(src_path, src_flags)
        try:
            with os.fdopen(fd, "wb") as dst_fh:
                while True:
                    chunk = os.read(src_fd, COPY_CHUNK_BYTES)
                    if not chunk:
                        break
                    dst_fh.write(chunk)
                dst_fh.flush()
                os.fsync(dst_fh.fileno())
        finally:
            _close_fd_quiet(src_fd)
        os.chmod(tmp_name, mode)
        os.replace(tmp_name, dst_path)
    except BaseException:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _replace_symlink_atomic(dst_path: str, target: str) -> None:
    parent = os.path.dirname(dst_path)
    os.makedirs(parent, exist_ok=True)
    tmp_name = os.path.join(parent, f".tx_sym_{secrets.token_hex(8)}")
    try:
        os.symlink(target, tmp_name)
        os.replace(tmp_name, dst_path)
    except BaseException:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _prune_empty_dirs(workspace_real: str, candidate_dirs: set[str]) -> None:
    for rel_dir in sorted(candidate_dirs, key=lambda p: p.count("/"), reverse=True):
        cur = rel_dir
        while cur and cur != ".":
            full = os.path.join(workspace_real, cur)
            if not _is_within(full, workspace_real) or full == workspace_real:
                break
            if os.path.islink(full) or not os.path.isdir(full):
                break
            try:
                os.rmdir(full)
            except OSError:
                break
            parent = os.path.dirname(cur)
            if parent == cur:
                break
            cur = parent


def tx_begin(
    workspace: Path | str,
    *,
    state_dir: Path | str | None = None,
    require_os_sandbox: bool = True,
) -> TxSession:
    """Create an isolated transactional sandbox copy of workspace."""
    workspace_real = os.path.realpath(os.fspath(workspace))
    if not os.path.isdir(workspace_real):
        raise TxError("INVALID_POLICY", f"Workspace does not exist or is not a directory: {workspace_real}")
    if not isinstance(require_os_sandbox, bool):
        raise TxError("INVALID_POLICY", "require_os_sandbox must be a bool")

    seatbelt_usable = _is_sandbox_exec_usable()
    if require_os_sandbox and not seatbelt_usable:
        raise TxError("SANDBOX_UNAVAILABLE", f"macOS Seatbelt ({SANDBOX_EXEC_PATH}) is unavailable or unusable")

    _check_git_safety(workspace_real)

    state_dir_real = _resolve_state_dir(state_dir)
    exclude_rel: str | None = None
    if _is_within(state_dir_real.as_posix(), workspace_real):
        rel = os.path.relpath(state_dir_real.as_posix(), workspace_real)
        if rel != ".":
            exclude_rel = rel.replace(os.sep, "/")

    session_id = f"tx_{_now_ms()}_{secrets.token_hex(6)}"
    sdir = _session_dir(state_dir_real, session_id)
    sandbox_dir = sdir / "workspace"
    home_dir = sdir / "home"
    tmp_dir = sdir / "tmp"

    sdir.mkdir(parents=True, exist_ok=False)
    home_dir.mkdir(parents=True, exist_ok=True)
    tmp_dir.mkdir(parents=True, exist_ok=True)

    try:
        baseline = _snapshot_tree(workspace_real, exclude_rel=exclude_rel)
        sandbox_real_str = os.path.realpath(os.fspath(sandbox_dir))
        used_cow = _clone_tree_cp_cow(workspace_real, sandbox_real_str, exclude_rel)
        if not used_cow:
            _clone_tree_copytree(workspace_real, sandbox_real_str, exclude_rel)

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
    _state_dir_real, _sdir, meta = _load_session_record(session_id, state_dir)
    if meta.get("state") != "open":
        raise TxError("INVALID_POLICY", f"Session {session_id} is not open (state={meta.get('state')!r})")
    effective_policy = SandboxPolicy() if policy is None else policy
    return run_sandboxed_command(
        Path(meta["sandbox_dir"]),
        cmd,
        effective_policy,
        env_extra=env_extra,
        shell=shell,
        home_dir=Path(meta["home_dir"]),
        tmp_dir=Path(meta["tmp_dir"]),
        isolation_level_hint=meta.get("isolation_level"),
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
    sandbox_now = _snapshot_tree(meta["sandbox_dir"], exclude_rel=None)
    return _diff_snapshots(baseline, sandbox_now)


def tx_commit(
    session_id: str,
    *,
    allow_sensitive: bool = False,
    state_dir: Path | str | None = None,
) -> dict[str, Any]:
    """Validate and atomically apply sandbox changes back to the host workspace."""
    state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
    if meta.get("state") != "open":
        raise TxError("COMMIT_FAILED", f"Session {session_id} is already {meta.get('state')!r}")

    workspace_real = meta["workspace"]
    sandbox_real = meta["sandbox_dir"]
    exclude_rel = meta.get("exclude_rel")
    baseline = json.loads((sdir / "baseline.json").read_text(encoding="utf-8"))

    host_now = _snapshot_tree(workspace_real, exclude_rel=exclude_rel)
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
            f"Host workspace changed since tx_begin ({len(drifted_paths)} path(s): {preview})",
        )

    sandbox_now = _snapshot_tree(sandbox_real, exclude_rel=None)
    blast = _diff_snapshots(baseline, sandbox_now)

    # Never allow sandbox changes to touch a nested state_dir (or its ancestor path).
    if exclude_rel:
        exclude_norm = exclude_rel.replace("\\", "/").strip("/")
        if exclude_norm:
            all_changed = sorted(
                set(blast.added)
                | set(blast.modified)
                | set(blast.deleted)
                | set(blast.permission_changes)
                | set(blast.symlink_changes)
            )
            state_dir_touched = [
                p
                for p in all_changed
                if p == exclude_norm
                or p.startswith(exclude_norm + "/")
                or exclude_norm.startswith(p + "/")
            ]
            if state_dir_touched:
                raise TxError(
                    "COMMIT_FAILED",
                    f"Refusing to commit changes touching nested state_dir: {', '.join(state_dir_touched[:5])}",
                )

    # Re-check all added or modified symlinks against the host workspace root.
    host_escaping: list[str] = list(blast.escaping_symlinks)
    for rel_path in set(blast.added) | set(blast.modified) | set(blast.symlink_changes):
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

    deleted_parent_dirs: set[str] = set()
    to_write = sorted(set(blast.added) | set(blast.modified) | (set(blast.symlink_changes) & set(sandbox_now.keys())))
    handled_writes = set(to_write)
    chmod_only = sorted(p for p in blast.permission_changes if p not in handled_writes and p in sandbox_now)

    try:
        # 1. Remove deleted files and symlinks first (handles file -> dir replacements).
        for rel_path in blast.deleted:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved delete path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)
            if os.path.lexists(dst):
                os.unlink(dst)
                parent = os.path.dirname(rel_path)
                if parent and parent != ".":
                    deleted_parent_dirs.add(parent)

        # 2. Prune directories emptied by deletions (handles dir -> file/symlink replacements).
        if deleted_parent_dirs:
            _prune_empty_dirs(workspace_real, deleted_parent_dirs)

        # 3. Also handle case where a new file/symlink replaces an existing empty directory.
        for rel_path in to_write:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved write path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)
            if os.path.isdir(dst) and not os.path.islink(dst):
                os.rmdir(dst)
            entry = sandbox_now[rel_path]
            src = os.path.join(sandbox_real, rel_path)
            if entry["kind"] == "symlink":
                _replace_symlink_atomic(dst, entry["target"])
            else:
                _write_file_atomic_from_sandbox(src, dst, int(entry["mode"]))

        # 4. Apply permission-only updates.
        for rel_path in chmod_only:
            dst = os.path.normpath(os.path.join(workspace_real, rel_path))
            if not _is_within(dst, workspace_real):
                raise TxError("COMMIT_FAILED", f"Resolved chmod path escapes workspace: {rel_path}")
            _ensure_no_symlink_parents(workspace_real, rel_path)
            entry = sandbox_now[rel_path]
            if entry["kind"] == "file":
                os.chmod(dst, int(entry["mode"]))
    except TxError:
        raise
    except OSError as exc:
        raise TxError("COMMIT_FAILED", f"Failed applying changes to workspace: {exc}") from exc

    committed_at_ms = _now_ms()
    meta["state"] = "committed"
    meta["committed_at_ms"] = committed_at_ms
    _write_json_atomic(sdir / "session.json", meta)

    audit_path = _append_audit_record(
        state_dir_real,
        {
            "event": "commit",
            "session_id": session_id,
            "workspace": workspace_real,
            "isolation_level": meta["isolation_level"],
            "allow_sensitive": allow_sensitive,
            "timestamp_ms": committed_at_ms,
            "blast_radius": blast.to_dict(),
        },
    )

    _rmtree_force(meta["sandbox_dir"])
    _rmtree_force(meta["home_dir"])
    _rmtree_force(meta["tmp_dir"])

    return {
        "session_id": session_id,
        "workspace": workspace_real,
        "status": "committed",
        "isolation_level": meta["isolation_level"],
        "blast_radius": blast.to_dict(),
        "audit_log": os.fspath(audit_path),
    }


def tx_abort(
    session_id: str,
    *,
    state_dir: Path | str | None = None,
) -> dict[str, Any]:
    """Discard an ephemeral transaction session without touching the host workspace."""
    state_dir_real, sdir, meta = _load_session_record(session_id, state_dir)
    workspace_real = meta["workspace"]
    isolation_level = meta["isolation_level"]
    aborted_at_ms = _now_ms()

    _rmtree_force(sdir)

    audit_path = _append_audit_record(
        state_dir_real,
        {
            "event": "abort",
            "session_id": session_id,
            "workspace": workspace_real,
            "isolation_level": isolation_level,
            "timestamp_ms": aborted_at_ms,
        },
    )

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
    allow_sensitive: bool = False,
    state_dir: Path | str | None = None,
    env_extra: dict[str, str] | None = None,
    shell: bool = False,
) -> dict[str, Any]:
    """Run a single command transactionally and either commit or abort."""
    effective_policy = SandboxPolicy() if policy is None else policy
    session = tx_begin(
        workspace,
        state_dir=state_dir,
        require_os_sandbox=effective_policy.require_os_sandbox,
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
        if auto_commit:
            commit_info = tx_commit(
                session.session_id,
                allow_sensitive=allow_sensitive,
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
        return {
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
    finally:
        if not session_closed:
            try:
                tx_abort(session.session_id, state_dir=state_dir)
            except TxError:
                pass
