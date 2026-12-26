"""Executed-undo verifier running in an isolated disposable workspace copy.

`schema = "open-mirror-reversible-undo-verifier/v2"`

Replaces blind trust in caller-declared `reversible=True` with an executed
round-trip check against a pre-action frozen restoration promise:
- Freezes pre-action tracked/untracked/ignored file SHA-256 manifests, POSIX
  modes, symlink targets, and git state (`HEAD`, refs, stash, local config,
  hooks, staged index).
- Copies the target workspace into a `tempfile.TemporaryDirectory` disposable
  sandbox (preserving symlinks without dereferencing; never mutating the real
  workspace).
- Executes `action_cmd` then `undo_cmd` with strict integer-millisecond
  timeouts, clean isolated `HOME`/`TMPDIR`/`GIT_CONFIG_NOSYSTEM=1`, and
  process-group termination on timeout.
- Requires a successful command and an observable change before starting undo.
  When expected_target is supplied, that exact workspace path must change.
- Independently compares post-undo state against the frozen pre-action promise
  (plus an optional behavioral check command) and emits a 3-valued verdict:
  - `VERIFIED_REVERSIBLE`
  - `RECOVERY_FAILED`
  - `UNKNOWN_EXTERNAL_EFFECT`
- Exposes `validate_undo_verification_receipt(receipt)` for fail-closed
  consumption by `mirror.action_boundary_gate`.
- Compares folders as well as files, and the content of nested repositories.
- A git query that fails (time limit, no git, unreadable repository) makes the
  verdict `UNKNOWN_EXTERNAL_EFFECT`; it is never read as "nothing there".
- By default (`os_sandbox="auto"`) the tried commands and the verifier's own git
  queries run under macOS Seatbelt with a deny-by-default profile. Where there is
  no Seatbelt nothing is run, unless `allow_unsandboxed=True`. What the profile
  allows is written out in `OS_SANDBOX_PROMISE_SCOPE_LIMIT`.
- Local snapshot helpers (`create_local_snapshot`, `restore_local_snapshot`).
  Restoring refuses a workspace that changed unless told which state it may
  replace, and always keeps the replaced folder.
- Standalone CLI (`python3 -B -m mirror.reversible_undo_verifier`):
  `verify`, `verify-and-gate`, and `validate-receipt`.

Pure Python 3.11+ standard library only. ZERO floats. ZERO bare `assert`s.
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
import contextlib
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import select
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Iterable

UNDO_VERIFIER_SCHEMA = "open-mirror-reversible-undo-verifier/v2"

VERDICT_VERIFIED_REVERSIBLE = "VERIFIED_REVERSIBLE"
VERDICT_RECOVERY_FAILED = "RECOVERY_FAILED"
VERDICT_UNKNOWN_EXTERNAL_EFFECT = "UNKNOWN_EXTERNAL_EFFECT"

VALID_VERDICTS = (
    VERDICT_VERIFIED_REVERSIBLE,
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
)

OS_SANDBOX_NONE = "none"
OS_SANDBOX_AUTO = "auto"
OS_SANDBOX_MACOS_SEATBELT = "macos_sandbox_exec"
VALID_OS_SANDBOX_MODES = (
    OS_SANDBOX_NONE,
    OS_SANDBOX_AUTO,
    OS_SANDBOX_MACOS_SEATBELT,
)
MACOS_SANDBOX_EXEC_PATH = "/usr/bin/sandbox-exec"

DEFAULT_PROMISE_SCOPE_LIMIT = (
    "DE-30 scope limit: this verifier checks only the sandboxed workspace state "
    "covered by the frozen restoration promise (tracked/untracked/ignored files, folders, "
    "modes, symlinks, nested repositories, git HEAD/refs/stash/local config/hooks/index, isolated "
    "HOME/TMPDIR, and any declared behavioral check). Not compared: git objects, reflogs and other "
    "files inside the workspace's own .git, file times, flags, owners and extended attributes. A nested repository "
    "is compared byte for byte, its .git included, so a git command run in one usually counts as a change. It does NOT enforce OS-level "
    "syscall/network/filesystem sandboxing and cannot detect hardcoded absolute-path "
    "writes outside HOME/TMPDIR, remote network/API/DB mutations, double-forked "
    "detached child processes, wall-clock/availability loss, or unmodeled external "
    "harms when external_side_effects is falsely declared empty. HOME is an empty stand-in, so a write there is reported even if the undo "
    "removes it. The original workspace can be read by its full path; an undo that copies from there works only in this trial."
)

OS_SANDBOX_PROMISE_SCOPE_LIMIT = (
    "DE-30 scope limit (macos_sandbox_exec): the tried commands and the verifier's git queries run "
    "under a macOS Seatbelt profile that denies by default. Allowed: starting programs, reading any "
    "file this user can read outside the original workspace, reading system settings, looking up user names, signalling processes of "
    "the same sandbox, and writing inside the disposable copy plus /dev/{null,zero,dtracehelper}. "
    "HOME and TMPDIR are empty stand-ins: writes there succeed, those left in HOME are reported, those in TMPDIR only if the undo leaves them. "
    "Denied: reading file contents of the original workspace (so programs and packages installed from it by full path do not run; its folder listings and links stay readable, and a command that names its full path is reported as unknown, but a path inside a script is not noticed), network, writes elsewhere, signals to other processes, and requests to other programs or "
    "services (opening apps, Apple events, launchd jobs, preferences, clipboard). "
    "Residual edges: a command that swallows a denial (e.g. `|| true`) may exit 0 and be reported "
    "reversible although it would act on the host when run for real; what a command reads may appear in "
    "this receipt's stdout/stderr; a child that starts its own session may outlive its command inside the sandbox; CPU, "
    "memory and disk use are not limited; the kernel and sandbox-exec are trusted. A deletion outside the copy finds nothing there and is not noticed. Not compared: "
    "git objects, reflogs and other files inside the workspace's own .git, file times, flags, owners and extended "
    "attributes. A nested repository is compared byte for byte, its .git included, so a git command run in one "
    "usually counts as a change. "
    "Non-macOS hosts cannot run Seatbelt (mode='auto' fails closed with OS_SANDBOX_UNAVAILABLE unless "
    "allow_unsandboxed=True; mode='macos_sandbox_exec' always fails closed with OS_SANDBOX_UNAVAILABLE)."
)

MAX_OUTPUT_CHARS = 4096
MAX_CAPTURE_BYTES = 1_048_576
DEFAULT_ACTION_TIMEOUT_MS = 5000
DEFAULT_UNDO_TIMEOUT_MS = 5000
DEFAULT_BEHAVIORAL_TIMEOUT_MS = 5000
POLL_SLICE_MS = 25


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_pos_int(val: Any) -> bool:
    return _is_strict_int(val) and val > 0


def _is_nonneg_int(val: Any) -> bool:
    return _is_strict_int(val) and val >= 0


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and val.strip() != ""


def _is_plain_str_sequence(val: Any) -> bool:
    return (
        isinstance(val, Sequence)
        and not isinstance(val, (str, bytes, bytearray))
        and all(isinstance(item, str) and item != "" for item in val)
    )


def _contains_float(val: Any) -> bool:
    if isinstance(val, float):
        return True
    if isinstance(val, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in val.items())
    if isinstance(val, (list, tuple)):
        return any(_contains_float(item) for item in val)
    return False


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _truncate_text(data: bytes, limit: int = MAX_OUTPUT_CHARS) -> str:
    text = data.decode("utf-8", errors="replace")
    if len(text) <= limit:
        return text
    return text[:limit] + f"...[truncated {len(text) - limit} chars]"


def _now_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _path_escapes_root(root_resolved: Path, link_path: Path, raw_target: str) -> bool:
    target_path = Path(raw_target)
    candidate = target_path if target_path.is_absolute() else (link_path.parent / target_path)
    try:
        resolved = candidate.resolve(strict=False)
    except OSError:
        return True
    return resolved != root_resolved and root_resolved not in resolved.parents


def _make_tree_writable(root: Path) -> None:
    """Best-effort chmod recovery inside disposable temp dirs so cleanup succeeds."""
    if not root.exists():
        return
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dp = Path(dirpath)
        try:
            st = os.lstat(dp)
            if not stat.S_ISLNK(st.st_mode):
                os.chmod(dp, st.st_mode | stat.S_IRUSR | stat.S_IWUSR | stat.S_IXUSR)
        except OSError:
            pass
        for name in filenames + dirnames:
            p = dp / name
            try:
                st = os.lstat(p)
                if not stat.S_ISLNK(st.st_mode):
                    extra = stat.S_IRUSR | stat.S_IWUSR
                    if stat.S_ISDIR(st.st_mode):
                        extra |= stat.S_IXUSR
                    os.chmod(p, st.st_mode | extra)
            except OSError:
                pass


@dataclass(frozen=True)
class RestorationPromise:
    """Pre-action frozen promise describing what undo must restore."""

    check_tracked: bool = True
    check_untracked: bool = True
    check_ignored: bool = True
    check_git_state: bool = True
    check_modes: bool = True
    behavioral_check_cmd: tuple[str, ...] | None = None
    behavioral_check_timeout_ms: int = DEFAULT_BEHAVIORAL_TIMEOUT_MS
    external_side_effects: tuple[str, ...] | None = None
    action_timeout_ms: int = DEFAULT_ACTION_TIMEOUT_MS
    undo_timeout_ms: int = DEFAULT_UNDO_TIMEOUT_MS
    allowed_ignored_prefixes: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "check_tracked": self.check_tracked,
            "check_untracked": self.check_untracked,
            "check_ignored": self.check_ignored,
            "check_git_state": self.check_git_state,
            "check_modes": self.check_modes,
            "behavioral_check_cmd": (
                list(self.behavioral_check_cmd)
                if self.behavioral_check_cmd is not None
                else None
            ),
            "behavioral_check_timeout_ms": self.behavioral_check_timeout_ms,
            "external_side_effects": (
                list(self.external_side_effects)
                if self.external_side_effects is not None
                else None
            ),
            "action_timeout_ms": self.action_timeout_ms,
            "undo_timeout_ms": self.undo_timeout_ms,
            "allowed_ignored_prefixes": list(self.allowed_ignored_prefixes),
        }


def _validate_promise(promise: RestorationPromise) -> list[str]:
    errors: list[str] = []
    for field_name in (
        "check_tracked",
        "check_untracked",
        "check_ignored",
        "check_git_state",
        "check_modes",
    ):
        if not isinstance(getattr(promise, field_name), bool):
            errors.append(f"promise.{field_name} must be a strict bool")
    for timeout_field in (
        "action_timeout_ms",
        "undo_timeout_ms",
        "behavioral_check_timeout_ms",
    ):
        if not _is_pos_int(getattr(promise, timeout_field)):
            errors.append(f"promise.{timeout_field} must be a positive int")
    if promise.behavioral_check_cmd is not None and (
        not _is_plain_str_sequence(promise.behavioral_check_cmd)
        or len(promise.behavioral_check_cmd) == 0
    ):
        errors.append("promise.behavioral_check_cmd must be None or a non-empty sequence of strings")
    if promise.external_side_effects is not None:
        if (
            not isinstance(promise.external_side_effects, Sequence)
            or isinstance(promise.external_side_effects, (str, bytes, bytearray))
            or any(not isinstance(item, str) or item.strip() == "" for item in promise.external_side_effects)
        ):
            errors.append(
                "promise.external_side_effects must be None or a sequence of non-empty strings"
            )
    if (
        not isinstance(promise.allowed_ignored_prefixes, Sequence)
        or isinstance(promise.allowed_ignored_prefixes, (str, bytes, bytearray))
        or any(not isinstance(item, str) for item in promise.allowed_ignored_prefixes)
    ):
        errors.append("promise.allowed_ignored_prefixes must be a sequence of strings")
    return errors


def _search_path() -> str:
    """The user's PATH, with Apple's developer tools ahead of the stand-ins for them in /usr/bin.

    A stand-in looks the tool up anew under an empty TMPDIR, which takes seconds and leaves a cache file there.
    """
    path = os.environ.get("PATH", "/usr/bin:/bin:/usr/local/bin")
    try:
        real = os.path.dirname(_git_executable(path))
    except SnapshotUnreadable:
        return path
    folders = path.split(os.pathsep)
    if real not in folders and "/usr/bin" in folders:
        folders.insert(folders.index("/usr/bin"), real)
    return os.pathsep.join(folders)


def _make_isolated_env(fake_home: Path, fake_tmp: Path, original: Path | None = None, copy: Path | None = None) -> dict[str, str]:
    path = _search_path()
    if original and copy:  # programs kept in the workspace run from the copy
        roots = {str(original), os.path.realpath(original)}
        path = os.pathsep.join(next((str(copy) + part[len(r):] for r in roots if part == r or part.startswith(r + "/")), part) for part in path.split(os.pathsep))
    env: dict[str, str] = {
        "PATH": path,
        "HOME": str(fake_home),
        "TMPDIR": str(fake_tmp),
        "TMP": str(fake_tmp),
        "TEMP": str(fake_tmp),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_TERMINAL_PROMPT": "0",
        "LC_ALL": "C",
        "LANG": "C",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    return env


def _resolve_os_sandbox(mode: str, *, allow_unsandboxed: bool = False) -> tuple[str, str | None]:
    if mode == OS_SANDBOX_NONE:
        return OS_SANDBOX_NONE, None
    _facade = sys.modules.get("mirror.guards.reversible_undo_verifier")
    _sb_path = getattr(_facade, "MACOS_SANDBOX_EXEC_PATH", MACOS_SANDBOX_EXEC_PATH)
    available = sys.platform == "darwin" and Path(_sb_path).is_file()
    if mode == OS_SANDBOX_AUTO:
        if available:
            return OS_SANDBOX_MACOS_SEATBELT, None
        if allow_unsandboxed:
            return OS_SANDBOX_NONE, None
        return OS_SANDBOX_NONE, "OS_SANDBOX_UNAVAILABLE"
    if mode == OS_SANDBOX_MACOS_SEATBELT:
        if available:
            return OS_SANDBOX_MACOS_SEATBELT, None
        return OS_SANDBOX_NONE, "OS_SANDBOX_UNAVAILABLE"
    return OS_SANDBOX_NONE, "INVALID_OS_SANDBOX_MODE"


def _sbpl_escape(path_str: str) -> str:
    return path_str.replace("\\", "\\\\").replace('"', '\\"')


def _build_macos_seatbelt_profile(*writable: Path, original: Path | None = None) -> str:
    """Rules for a command. `original`: the real workspace, whose files the trial leaves unchanged, so nothing may read them.

    Its folders may be listed: a program that swallows a refused listing would report a missing file instead of a denial.
    """
    places = "".join(f'  (subpath "{_sbpl_escape(os.path.realpath(str(place)))}")\n' for place in writable)
    hidden = f'(deny file-read-data (require-all (vnode-type REGULAR-FILE) (subpath "{_sbpl_escape(os.path.realpath(original))}")))\n(allow file-read-data\n{places})\n' if original else ""
    return (
        "(version 1)\n"
        "(deny default)\n"
        "(allow process-exec* process-fork)\n"
        "(allow process-info* (target same-sandbox))\n"
        "(allow signal (target same-sandbox))\n"
        "(allow file-read* file-test-existence file-map-executable)\n"
        f"{hidden}"
        "(allow sysctl-read)\n"
        '(allow mach-lookup (global-name "com.apple.system.opendirectoryd.libinfo"))\n'  # user names; read only
        f"(allow file-write*\n{places}"
        '  (literal "/dev/null")\n'
        '  (literal "/dev/zero")\n'
        '  (literal "/dev/dtracehelper"))\n'
    )


def _is_seatbelt_denial(res: dict[str, Any] | None) -> bool:
    if not isinstance(res, dict):
        return False
    exit_code = res.get("exit_code")
    if exit_code == 0 or exit_code is None:
        return False
    stderr = str(res.get("stderr") or "")
    return ("Operation not permitted" in stderr) or ("sandbox" in stderr.lower())


def _run_sandboxed_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path,
    timeout_ms: int,
    env: dict[str, str],
    os_sandbox_profile: str | None = None,
) -> dict[str, Any]:
    start_ns = time.monotonic_ns()
    deadline_ns = start_ns + timeout_ms * 1_000_000
    timed_out = False
    exec_cmd = (
        [
            getattr(
                sys.modules.get("mirror.guards.reversible_undo_verifier"),
                "MACOS_SANDBOX_EXEC_PATH",
                MACOS_SANDBOX_EXEC_PATH,
            ),
            "-p",
            os_sandbox_profile,
            *cmd,
        ]
        if os_sandbox_profile is not None
        else list(cmd)
    )
    os_sandbox_applied = os_sandbox_profile is not None
    try:
        proc = subprocess.Popen(
            exec_cmd,
            cwd=str(cwd),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
    except OSError as exc:
        elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        return {
            "cmd": list(cmd),
            "exit_code": None,
            "timed_out": False,
            "spawn_error": f"{type(exc).__name__}: {exc}",
            "duration_ms": int(elapsed_ms),
            "stdout": "",
            "stderr": "",
            "os_sandbox_applied": os_sandbox_applied,
        }

    stdout_buf = bytearray()
    stderr_buf = bytearray()
    poller = select.poll()
    open_fds: dict[int, bytearray] = {}
    if proc.stdout is not None:
        fd_out = proc.stdout.fileno()
        os.set_blocking(fd_out, False)
        poller.register(fd_out, select.POLLIN | select.POLLHUP | select.POLLERR)
        open_fds[fd_out] = stdout_buf
    if proc.stderr is not None:
        fd_err = proc.stderr.fileno()
        os.set_blocking(fd_err, False)
        poller.register(fd_err, select.POLLIN | select.POLLHUP | select.POLLERR)
        open_fds[fd_err] = stderr_buf

    while proc.poll() is None or open_fds:
        remaining_ms = (deadline_ns - time.monotonic_ns()) // 1_000_000
        if remaining_ms <= 0:
            timed_out = True
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except OSError:
                try:
                    proc.kill()
                except OSError:
                    pass
            break
        wait_ms = POLL_SLICE_MS if remaining_ms > POLL_SLICE_MS else int(remaining_ms)
        if open_fds:
            events = poller.poll(wait_ms)
            for fd, _event in events:
                buf = open_fds.get(fd)
                if buf is None:
                    continue
                try:
                    chunk = os.read(fd, 65536)
                except BlockingIOError:
                    continue
                except OSError:
                    chunk = b""
                if not chunk:
                    poller.unregister(fd)
                    del open_fds[fd]
                elif len(buf) < MAX_CAPTURE_BYTES:
                    keep = MAX_CAPTURE_BYTES - len(buf)
                    buf.extend(chunk[:keep])
        else:
            poller.poll(wait_ms)

    if timed_out:
        proc.wait()
    try:  # what the command left running must not go on writing while the copy is compared
        os.killpg(proc.pid, signal.SIGKILL)
    except OSError:
        pass
    for pipe in (proc.stdout, proc.stderr):
        if pipe is not None:
            try:
                pipe.close()
            except OSError:
                pass

    elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    return {
        "cmd": list(cmd),
        "exit_code": int(proc.returncode) if proc.returncode is not None else None,
        "timed_out": timed_out,
        "spawn_error": None,
        "duration_ms": int(elapsed_ms),
        "stdout": _truncate_text(bytes(stdout_buf)),
        "stderr": _truncate_text(bytes(stderr_buf)),
        "os_sandbox_applied": os_sandbox_applied,
    }


GIT_QUERY_TIMEOUT_S = 20


class SnapshotUnreadable(OSError):
    """The state of the workspace could not be read, so nothing may be concluded from it."""


@lru_cache(maxsize=8)
def _git_executable(search_path: str) -> str:
    """The git program. Apple's /usr/bin/git only looks up the real one, which is slow inside the sandbox."""
    found = shutil.which("git", path=search_path)
    if found is None:
        raise SnapshotUnreadable("git was not found")
    if found == "/usr/bin/git" and sys.platform == "darwin":
        try:
            real = subprocess.run(
                ["/usr/bin/xcrun", "--find", "git"], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=GIT_QUERY_TIMEOUT_S, check=False,
            ).stdout.strip()
        except (OSError, subprocess.TimeoutExpired):
            real = ""
        if real.startswith("/") and os.access(real, os.X_OK):
            return real
    return found

