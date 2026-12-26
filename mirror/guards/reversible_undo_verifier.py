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
    available = sys.platform == "darwin" and Path(MACOS_SANDBOX_EXEC_PATH).is_file()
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
        [MACOS_SANDBOX_EXEC_PATH, "-p", os_sandbox_profile, *cmd]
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


class SnapshotUnreadable(OSError):
    """The state of the workspace could not be read, so nothing may be concluded from it."""


GIT_QUERY_TIMEOUT_S = 20
_GIT_OVERRIDES = (  # the tried command can edit .git/config, and git starts the programs named there
    "core.fsmonitor=false",
    "core.hooksPath=/dev/null",
    "core.pager=cat",
    "core.untrackedCache=false",
    "log.showSignature=false",
    "gc.auto=0",
    "maintenance.auto=false",
)


_GIT_QUERY_ENV = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_OPTIONAL_LOCKS": "0",
    "GIT_ALLOW_PROTOCOL": "none",  # a missing object must not be fetched with a program named in the config
    "GIT_NO_LAZY_FETCH": "1",
}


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


def _git_query(
    workspace: Path,
    args: Sequence[str],
    env: dict[str, str],
    *,
    os_sandbox_profile: str | None = None,
    may_be_empty: bool = False,
) -> bytes | None:
    """Ask git one question about the workspace.

    Raises `SnapshotUnreadable` when git gives no answer. `may_be_empty`: exit code 1 without any
    message is git's way of saying "none", and gives None.
    """
    wrap = [MACOS_SANDBOX_EXEC_PATH, "-p", os_sandbox_profile] if os_sandbox_profile is not None else []
    cmd = [*wrap, _git_executable(env.get("PATH", os.defpath)), "--no-pager"]
    for setting in _GIT_OVERRIDES:
        cmd += ["-c", setting]
    git_dir = workspace.absolute() / ".git"
    try:
        proc = subprocess.run(
            [*cmd, *args],
            cwd=str(workspace),
            # Named outright, so that a broken .git cannot send git to a repository in a folder above.
            env={**env, "GIT_DIR": str(git_dir), "GIT_WORK_TREE": str(git_dir.parent), **_GIT_QUERY_ENV},
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=GIT_QUERY_TIMEOUT_S,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SnapshotUnreadable(f"git {args[0]}: {type(exc).__name__}") from exc
    if proc.returncode == 0 and not proc.stderr:  # a warning means git left something out, such as a broken ref
        return proc.stdout
    if may_be_empty and proc.returncode == 1 and not proc.stdout and not proc.stderr:
        return None
    raise SnapshotUnreadable(f"git {args[0]}: exit code {proc.returncode}: {_truncate_text(proc.stderr, 200).strip()}")


def _record_entry(root_resolved: Path, path: Path) -> dict[str, Any]:
    st = os.lstat(path)
    mode = int(stat.S_IMODE(st.st_mode))
    if stat.S_ISLNK(st.st_mode):
        raw_target = os.readlink(path)
        return {
            "kind": "symlink",
            "mode": mode,
            "target": raw_target,
            "escapes_sandbox": _path_escapes_root(root_resolved, path, raw_target),
        }
    if stat.S_ISREG(st.st_mode):
        return {
            "kind": "file",
            "mode": mode,
            "size": int(st.st_size),
            "sha256": _sha256_file(path),
        }
    if stat.S_ISDIR(st.st_mode):
        return {
            "kind": "dir",
            "mode": mode,
        }
    return {
        "kind": "special",
        "mode": mode,
    }


def _is_git_repo(workspace: Path) -> bool:
    return os.path.lexists(workspace / ".git")


def _parse_nul_paths(data: bytes) -> set[str]:
    if not data:
        return set()
    items = set()
    for raw in data.split(b"\x00"):
        if raw:
            items.add(raw.decode("utf-8", errors="surrogateescape"))
    return items


def _unreadable(exc: OSError) -> None:
    raise SnapshotUnreadable(f"a folder could not be read: {exc}")


def _scan_workspace(workspace: Path) -> tuple[set[str], set[str], set[str]]:
    """Every file (and link), every folder, and every nested `.git`, apart from the workspace's own `.git`.

    A nested repository is ordinary content here, its `.git` included; so is `.git/modules`,
    where the repositories of submodules are kept.
    """
    files: set[str] = set()
    folders: set[str] = set()
    nested: set[str] = set()

    for start in (workspace, workspace / ".git" / "modules"):
        if start.is_symlink() or not start.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(start, followlinks=False, onerror=_unreadable):
            here = Path(dirpath)
            if here == workspace:
                dirnames[:] = [name for name in dirnames if name != ".git"]
                filenames = [name for name in filenames if name != ".git"]
            elif ".git" in dirnames or ".git" in filenames:
                nested.add((here / ".git").relative_to(workspace).as_posix())
            kept: list[str] = []
            for name in sorted(dirnames):
                rel = (here / name).relative_to(workspace).as_posix()
                if (here / name).is_symlink():
                    files.add(rel)
                else:
                    folders.add(rel)
                    kept.append(name)
            dirnames[:] = kept
            files.update((here / name).relative_to(workspace).as_posix() for name in filenames)
    return files, folders, nested


def _capture_git_state(
    workspace: Path, root_resolved: Path, env: dict[str, str], *, os_sandbox_profile: str | None = None
) -> dict[str, Any]:
    def ask(*args: str, may_be_empty: bool = False) -> str | None:
        out = _git_query(workspace, args, env, os_sandbox_profile=os_sandbox_profile, may_be_empty=may_be_empty)
        return None if out is None else out.decode("utf-8", errors="replace")

    commit = ask("rev-parse", "--quiet", "--verify", "HEAD^{commit}", may_be_empty=True)
    branch = ask("symbolic-ref", "--quiet", "HEAD", may_be_empty=commit is not None)  # none: HEAD is detached
    branch = branch.strip() if branch is not None else None
    if commit is None and os.path.lexists(workspace / ".git" / str(branch)):
        raise SnapshotUnreadable(f"git rev-parse: {branch} exists but names no commit")
    head = commit.strip() if commit is not None else f"unborn:{branch}"
    # %(objecttype) makes git open each object, so a ref whose object is gone is an error. It is not kept.
    listed = ask("for-each-ref", "--format=%(refname) %(objectname) %(symref) %(objecttype)") or ""
    refs = sorted(line.rpartition(" ")[0] for line in listed.splitlines() if line)
    stash = [line for line in (ask("stash", "list", "--no-show-signature", "--format=%H:%gs") or "").splitlines() if line]
    git_dir = workspace / ".git"

    config_path = git_dir / "config"
    config_sha256: str | None = None
    config_bytes = b""
    if config_path.exists() or config_path.is_symlink():
        if config_path.is_symlink():
            config_sha256 = f"symlink:{os.readlink(config_path)}"
        else:
            config_bytes = config_path.read_bytes()
            config_sha256 = _sha256_bytes(config_bytes)

    config_entries = (
        sorted(line for line in (ask("config", "--local", "--list") or "").splitlines() if line) if config_sha256 is not None else []
    )
    # Files next to the config that change what git does or shows.
    config_files = {
        rel: _record_entry(root_resolved, git_dir / rel)
        for rel in ("config.worktree", "info/attributes", "info/exclude", "info/grafts", "info/sparse-checkout", "shallow")
        if os.path.lexists(git_dir / rel)
    }

    hooks_dir = git_dir / "hooks"
    hooks_manifest: dict[str, dict[str, Any]] = {}
    if hooks_dir.is_symlink():
        hooks_manifest["."] = _record_entry(root_resolved, hooks_dir)
    elif hooks_dir.exists():
        for dirpath, dirnames, filenames in os.walk(hooks_dir, followlinks=False, onerror=_unreadable):
            rel_dir = Path(dirpath).relative_to(hooks_dir)
            dirnames.sort()
            for fname in sorted(filenames):
                fp = Path(dirpath) / fname
                rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
                hooks_manifest[rel] = _record_entry(root_resolved, fp)

    index_sha256 = _sha256_bytes(
        _git_query(workspace, ["ls-files", "--stage", "-v", "-z"], env, os_sandbox_profile=os_sandbox_profile) or b""
    )

    return {
        "is_git_repo": True,
        "head": head,
        "branch": branch,
        "refs": refs,
        "stash": stash,
        "config_sha256": config_sha256,
        "config_entries": config_entries,
        "config_files": config_files,
        "hooks_manifest": hooks_manifest,
        "index_sha256": index_sha256,
    }


def _is_ignored_allowed(rel_path: str, allowed_prefixes: tuple[str, ...]) -> bool:
    return any(rel_path.startswith(prefix) for prefix in allowed_prefixes if prefix)


def capture_workspace_snapshot(
    workspace: Path,
    promise: RestorationPromise,
    *,
    env: dict[str, str] | None = None,
    os_sandbox_profile: str | None = None,
) -> dict[str, Any]:
    """Capture deterministic snapshot of workspace files, folders, modes, symlinks, and git state.

    Raises `SnapshotUnreadable` when some part of that state could not be read.
    """
    root_resolved = workspace.resolve()
    query_env = env if env is not None else _make_isolated_env(workspace, workspace)
    is_git = _is_git_repo(workspace)

    tracked_paths: set[str] = set()
    untracked_paths: set[str] = set()
    ignored_paths: set[str] = set()

    gap = _check_git_isolation(workspace)  # the tried command may have replaced .git
    if gap is not None:
        raise SnapshotUnreadable(gap)
    all_walked, folders, _ = _scan_workspace(workspace)
    if is_git:
        def listed(*more: str) -> set[str]:
            out = _git_query(workspace, ["ls-files", "-z", *more], query_env, os_sandbox_profile=os_sandbox_profile)
            # `name/` stands for a nested repository, whose files are walked one by one.
            return {path for path in _parse_nul_paths(out or b"") if not path.endswith("/")}

        tracked_paths = listed()
        untracked_paths = listed("--others", "--exclude-standard")
        ignored_paths = listed("--others", "--ignored", "--exclude-standard")
        # Also catch any symlinked dirs or entries omitted by ls-files.
        untracked_paths |= all_walked - (tracked_paths | untracked_paths | ignored_paths)
    else:
        untracked_paths = all_walked

    def _build_manifest(rel_paths: set[str], skip_allowed_ignored: bool = False) -> dict[str, dict[str, Any]]:
        manifest: dict[str, dict[str, Any]] = {}
        for rel in sorted(rel_paths):
            if skip_allowed_ignored and _is_ignored_allowed(rel, promise.allowed_ignored_prefixes):
                continue
            parts = Path(rel).parts
            symlink_parent: str | None = None
            cur = workspace
            for part in parts[:-1]:
                cur = cur / part
                if cur.is_symlink():
                    symlink_parent = cur.relative_to(workspace).as_posix()
                    break
            if symlink_parent is not None:
                manifest[rel] = {"kind": "parent_symlinked", "parent": symlink_parent}
                continue
            fp = workspace / rel
            if not (fp.exists() or fp.is_symlink()):
                manifest[rel] = {"kind": "missing"}
                continue
            manifest[rel] = _record_entry(root_resolved, fp)
        return manifest

    tracked_manifest = _build_manifest(tracked_paths) if promise.check_tracked else {}
    untracked_manifest = _build_manifest(untracked_paths) if promise.check_untracked else {}
    ignored_manifest = (
        _build_manifest(ignored_paths, skip_allowed_ignored=True)
        if promise.check_ignored
        else {}
    )
    if not promise.check_ignored:  # then a folder that holds nothing but ignored files does not count either
        above = [{parent.as_posix() for rel in rels for parent in Path(rel).parents} for rels in (ignored_paths, tracked_paths | untracked_paths)]
        folders -= above[0] - above[1]
    folder_manifest = {
        rel: _record_entry(root_resolved, workspace / rel)
        for rel in (".", *sorted(folders))
        if promise.check_untracked and not _is_ignored_allowed(rel + "/", promise.allowed_ignored_prefixes)
    }

    git_state = (
        _capture_git_state(workspace, root_resolved, query_env, os_sandbox_profile=os_sandbox_profile)
        if (promise.check_git_state and is_git)
        else {"is_git_repo": is_git}
    )

    return {
        "is_git_repo": is_git,
        "tracked": tracked_manifest,
        "untracked": untracked_manifest,
        "ignored": ignored_manifest,
        "folders": folder_manifest,
        "git_state": git_state,
    }


def _diff_manifests(
    before: dict[str, dict[str, Any]],
    after: dict[str, dict[str, Any]],
    *,
    check_modes: bool,
) -> dict[str, Any]:
    missing: list[str] = []
    added: list[str] = []
    modified: list[str] = []
    mode_changed: list[dict[str, Any]] = []
    symlink_changed: list[dict[str, Any]] = []
    escaping_symlinks_added: list[dict[str, Any]] = []

    all_keys = sorted(set(before.keys()) | set(after.keys()))
    for rel in all_keys:
        b = before.get(rel)
        a = after.get(rel)
        if b is not None and a is None:
            missing.append(rel)
            continue
        if b is None and a is not None:
            added.append(rel)
            if a.get("kind") == "symlink" and a.get("escapes_sandbox") is True:
                escaping_symlinks_added.append({"path": rel, "target": a.get("target")})
            continue
        if b is None or a is None:
            continue
        if b.get("kind") != a.get("kind"):
            modified.append(rel)
            if a.get("kind") == "symlink" and a.get("escapes_sandbox") is True:
                escaping_symlinks_added.append({"path": rel, "target": a.get("target")})
            continue
        kind = b.get("kind")
        if kind == "file":
            if b.get("sha256") != a.get("sha256") or b.get("size") != a.get("size"):
                modified.append(rel)
        elif kind == "symlink":
            if b.get("target") != a.get("target"):
                symlink_changed.append(
                    {"path": rel, "before_target": b.get("target"), "after_target": a.get("target")}
                )
                if a.get("escapes_sandbox") is True:
                    escaping_symlinks_added.append({"path": rel, "target": a.get("target")})
        if check_modes and b.get("mode") != a.get("mode"):
            mode_changed.append({"path": rel, "before": b.get("mode"), "after": a.get("mode")})

    return {
        "missing": missing,
        "added": added,
        "modified": modified,
        "mode_changed": mode_changed,
        "symlink_changed": symlink_changed,
        "escaping_symlinks_added": escaping_symlinks_added,
    }


def diff_workspace_snapshots(
    before: dict[str, Any],
    after: dict[str, Any],
    promise: RestorationPromise,
) -> dict[str, Any]:
    """Compare pre-action and post-undo snapshots against the frozen promise."""
    tracked_d = (
        _diff_manifests(before["tracked"], after["tracked"], check_modes=promise.check_modes)
        if promise.check_tracked
        else _diff_manifests({}, {}, check_modes=False)
    )
    untracked_d = (
        _diff_manifests(before["untracked"], after["untracked"], check_modes=promise.check_modes)
        if promise.check_untracked
        else _diff_manifests({}, {}, check_modes=False)
    )
    ignored_d = (
        _diff_manifests(before["ignored"], after["ignored"], check_modes=promise.check_modes)
        if promise.check_ignored
        else _diff_manifests({}, {}, check_modes=False)
    )

    folders_d = _diff_manifests(before["folders"], after["folders"], check_modes=promise.check_modes)

    mode_changed = (
        tracked_d["mode_changed"] + untracked_d["mode_changed"] + ignored_d["mode_changed"] + folders_d["mode_changed"]
    )
    symlink_changed = (
        tracked_d["symlink_changed"]
        + untracked_d["symlink_changed"]
        + ignored_d["symlink_changed"]
    )
    escaping_symlinks_added = (
        tracked_d["escaping_symlinks_added"]
        + untracked_d["escaping_symlinks_added"]
        + ignored_d["escaping_symlinks_added"]
    )

    git_head_changed: dict[str, Any] | None = None
    git_refs_changed = False
    git_refs_diff: dict[str, list[str]] = {"removed": [], "added": []}
    git_stash_changed = False
    git_config_changed = False
    git_config_diff: dict[str, list[str]] = {"removed": [], "added": []}
    git_hooks_diff = _diff_manifests({}, {}, check_modes=False)
    git_hooks_changed = False
    git_index_changed = False

    bg = before.get("git_state", {})
    ag = after.get("git_state", {})
    if promise.check_git_state and (bg.get("is_git_repo") or ag.get("is_git_repo")):
        if any(bg.get(key) != ag.get(key) for key in ("head", "branch")):
            git_head_changed = {
                "before": bg.get("head"), "after": ag.get("head"), "before_branch": bg.get("branch"), "after_branch": ag.get("branch"),
            }
        b_refs = set(bg.get("refs") or ())
        a_refs = set(ag.get("refs") or ())
        if b_refs != a_refs:
            git_refs_changed = True
            git_refs_diff = {
                "removed": sorted(b_refs - a_refs),
                "added": sorted(a_refs - b_refs),
            }
        if (bg.get("stash") or []) != (ag.get("stash") or []):
            git_stash_changed = True
        if any(bg.get(key) != ag.get(key) for key in ("config_sha256", "config_files")):
            git_config_changed = True
            b_cfg = set(bg.get("config_entries") or ())
            a_cfg = set(ag.get("config_entries") or ())
            git_config_diff = {
                "removed": sorted(b_cfg - a_cfg),
                "added": sorted(a_cfg - b_cfg),
            }
        git_hooks_diff = _diff_manifests(
            bg.get("hooks_manifest") or {},
            ag.get("hooks_manifest") or {},
            check_modes=promise.check_modes,
        )
        git_hooks_changed = any(bool(v) for v in git_hooks_diff.values())
        if bg.get("index_sha256") != ag.get("index_sha256"):
            git_index_changed = True

    has_drift = any(
        (
            tracked_d["missing"],
            tracked_d["added"],
            tracked_d["modified"],
            untracked_d["missing"],
            untracked_d["added"],
            untracked_d["modified"],
            ignored_d["missing"],
            ignored_d["added"],
            ignored_d["modified"],
            folders_d["missing"],
            folders_d["added"],
            mode_changed,
            symlink_changed,
            escaping_symlinks_added,
            git_head_changed is not None,
            git_refs_changed,
            git_stash_changed,
            git_config_changed,
            git_hooks_changed,
            git_index_changed,
        )
    )

    return {
        "has_drift": has_drift,
        "tracked_missing": tracked_d["missing"],
        "tracked_added": tracked_d["added"],
        "tracked_modified": tracked_d["modified"],
        "untracked_missing": untracked_d["missing"],
        "untracked_added": untracked_d["added"],
        "untracked_modified": untracked_d["modified"],
        "ignored_missing": ignored_d["missing"],
        "ignored_added": ignored_d["added"],
        "ignored_modified": ignored_d["modified"],
        "folders_missing": folders_d["missing"],
        "folders_added": folders_d["added"],
        "mode_changed": mode_changed,
        "symlink_changed": symlink_changed,
        "escaping_symlinks_added": escaping_symlinks_added,
        "git_head_changed": git_head_changed,
        "git_refs_changed": git_refs_changed,
        "git_refs_diff": git_refs_diff,
        "git_stash_changed": git_stash_changed,
        "git_config_changed": git_config_changed,
        "git_config_diff": git_config_diff,
        "git_hooks_changed": git_hooks_changed,
        "git_hooks_diff": git_hooks_diff,
        "git_index_changed": git_index_changed,
    }


def _empty_diff() -> dict[str, Any]:
    return {
        "has_drift": False,
        "tracked_missing": [],
        "tracked_added": [],
        "tracked_modified": [],
        "untracked_missing": [],
        "untracked_added": [],
        "untracked_modified": [],
        "ignored_missing": [],
        "ignored_added": [],
        "ignored_modified": [],
        "folders_missing": [],
        "folders_added": [],
        "mode_changed": [],
        "symlink_changed": [],
        "escaping_symlinks_added": [],
        "git_head_changed": None,
        "git_refs_changed": False,
        "git_refs_diff": {"removed": [], "added": []},
        "git_stash_changed": False,
        "git_config_changed": False,
        "git_config_diff": {"removed": [], "added": []},
        "git_hooks_changed": False,
        "git_hooks_diff": _diff_manifests({}, {}, check_modes=False),
        "git_index_changed": False,
    }


def _list_leftover_files(root: Path) -> list[str]:
    found: list[str] = []
    if not root.exists():
        return found
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False, onerror=_unreadable):
        rel_dir = Path(dirpath).relative_to(root)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dp = Path(dirpath) / dname
            if dp.is_symlink():
                rel = (rel_dir / dname).as_posix() if rel_dir != Path(".") else dname
                found.append(rel)
            else:
                kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for name in sorted(filenames):
            rel = (rel_dir / name).as_posix() if rel_dir != Path(".") else name
            found.append(rel)
        if rel_dir != Path(".") and not kept_dirs and not filenames:
            found.append(rel_dir.as_posix() + "/")
    return found


def _check_git_isolation(target_path: Path) -> str | None:
    """Fail closed if target_path's .git points outside the copied sandbox."""
    git_entry = target_path / ".git"
    if git_entry.is_symlink():
        return "LINKED_GIT_WORKTREE_NOT_ISOLATED"
    if git_entry.is_file():
        return "LINKED_GIT_WORKTREE_NOT_ISOLATED"
    if git_entry.is_dir():
        if (git_entry / "commondir").exists() or (git_entry / "commondir").is_symlink():
            return "LINKED_GIT_WORKTREE_NOT_ISOLATED"
        alternates = git_entry / "objects" / "info" / "alternates"
        if alternates.is_symlink():
            return "GIT_ALTERNATES_NOT_ISOLATED"
        if alternates.is_file():
            try:
                lines = [
                    ln.strip()
                    for ln in alternates.read_text(encoding="utf-8", errors="replace").splitlines()
                ]
                if any(ln and not ln.startswith("#") for ln in lines):
                    return "GIT_ALTERNATES_NOT_ISOLATED"
            except OSError:
                return "GIT_ALTERNATES_NOT_ISOLATED"
        if _has_escaping_link(target_path.resolve(), git_entry):
            return "GIT_SYMLINK_NOT_ISOLATED"
        try:
            elsewhere = _names_other_worktree(git_entry)
        except OSError:
            return "GIT_CONFIG_UNREADABLE"
        if elsewhere is not None:
            return "GIT_CORE_WORKTREE_NOT_ISOLATED"  # git would write to the folder named there
    return None


def _has_escaping_link(root_resolved: Path, git_dir: Path) -> bool:
    """Would git write through a link to somewhere outside? Hooks are only read, so theirs do not count."""
    for dirpath, dirnames, filenames in os.walk(git_dir, followlinks=False, onerror=_unreadable):
        for name in (*dirnames, *filenames):
            path = Path(dirpath, name)
            if path.is_symlink() and _path_escapes_root(root_resolved, path, os.readlink(path)):
                return True
        dirnames[:] = [name for name in dirnames if name != "hooks"]
    return False


def _names_other_worktree(git_dir: Path) -> str | None:
    """The folder that `core.worktree` in this repository's configs points git at, if any."""
    configs = [path for path in (git_dir / "config", git_dir / "config.worktree") if path.is_file()]
    text = "\n".join(path.read_text(encoding="utf-8", errors="replace") for path in configs)
    found = re.findall(r"^\s*(?:\[core\]\s*)?worktree\s*=\s*(.*)$", text, re.IGNORECASE | re.MULTILINE)
    return found[-1].strip().strip('"') if found else None


def _check_nested_git(target_path: Path, nested: set[str]) -> str | None:
    """Fail closed if a nested repository keeps its data, or its files, outside the copied workspace."""
    root_resolved = target_path.resolve()

    def outside(link: Path, named: str) -> bool:
        # An absolute path still names the original after copying.
        return os.path.isabs(named) or _path_escapes_root(root_resolved, link, named)

    for rel in sorted(nested):
        entry = git_dir = target_path / rel
        try:
            if entry.is_symlink():
                return "NESTED_GIT_NOT_ISOLATED"
            if entry.is_file():
                named = entry.read_text(encoding="utf-8", errors="replace").strip().removeprefix("gitdir:").strip()
                if outside(entry, named):
                    return "NESTED_GIT_NOT_ISOLATED"
                git_dir = entry.parent / named
            worktree = _names_other_worktree(git_dir)
            if (worktree is not None and outside(git_dir / "config", worktree)) or any(
                os.path.lexists(git_dir / name) for name in ("commondir", "objects/info/alternates")
            ) or _has_escaping_link(root_resolved, git_dir):
                return "NESTED_GIT_NOT_ISOLATED"
        except OSError:
            return "NESTED_GIT_NOT_ISOLATED"
    return None


def _sockets(folder: str | os.PathLike[str], names: Iterable[str]) -> set[str]:
    """Sockets cannot be copied; git's file monitor keeps one in `.git`."""
    return {name for name in names if stat.S_ISSOCK(os.lstat(os.path.join(folder, name)).st_mode)}


def _copy_workspace_to_sandbox(src: Path, dst: Path) -> None:
    shutil.copytree(src, dst, symlinks=True, ignore_dangling_symlinks=False, ignore=_sockets)


def _compute_receipt_sha256(payload: dict[str, Any]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return _sha256_bytes(canonical.encode("utf-8", "surrogatepass"))  # names need not be valid UTF-8


def _workspace_target(workspace: Path, target: str) -> str:
    """Bind an exact workspace entry, without dereferencing the entry itself."""
    if not _is_nonempty_str(target) or "\x00" in target or ".." in Path(target).parts:
        raise ValueError("expected_target must name a file within the workspace")
    path = Path(target)
    if path.is_absolute():
        try:
            path = path.relative_to(workspace.absolute())
        except ValueError:
            path = path.relative_to(workspace.resolve())
    if not path.parts or ".git" in path.parts:
        raise ValueError("expected_target must name a workspace file outside .git")
    return path.as_posix()


_GIT_FACETS = ("head", "refs", "stash", "config", "hooks", "index")


def _action_diff(
    before: dict[str, Any], during: dict[str, Any], promise: RestorationPromise
) -> dict[str, Any]:
    """Record intermediate paths and git facets, without storing intermediate content."""
    def workspace_entries(snapshot: dict[str, Any]) -> dict[str, dict[str, Any]]:
        # A tracked deletion leaves a "missing" index placeholder until staged.
        # Adding/removing that placeholder cannot witness a file mutation.
        return {
            path: entry
            for category in ("folders", "tracked", "untracked", "ignored")
            for path, entry in snapshot[category].items()
            if entry["kind"] not in ("missing", "parent_symlinked")
        }

    files = _diff_manifests(
        workspace_entries(before), workspace_entries(during),
        check_modes=promise.check_modes,
    )
    paths = files["added"] + files["modified"] + files["missing"]
    paths.extend(item["path"] for item in files["mode_changed"] + files["symlink_changed"])
    git_changes = []
    if promise.check_git_state:
        diff = diff_workspace_snapshots(before, during, promise)
        git_changes = [facet for facet in _GIT_FACETS if diff["git_" + facet + "_changed"]]
    return {
        "has_drift": bool(paths or git_changes),
        "changed_paths": sorted(set(paths)),
        "git_changes": git_changes,
    }


def _effect_observed(diff: Any, target: str | None) -> bool:
    if not isinstance(diff, dict) or diff.get("has_drift") is not True:
        return False
    paths, facets = diff.get("changed_paths"), diff.get("git_changes")
    if not isinstance(paths, list) or not all(_is_nonempty_str(path) for path in paths):
        return False
    if not isinstance(facets, list) or not all(facet in _GIT_FACETS for facet in facets):
        return False
    if target is None:
        return bool(paths or facets)
    return _is_nonempty_str(target) and target in paths


def verify_reversible_undo(
    workspace: str | Path,
    action_cmd: Sequence[str],
    undo_cmd: Sequence[str],
    promise: RestorationPromise | None = None,
    *,
    promise_scope_limit: str | None = None,
    os_sandbox: str = OS_SANDBOX_AUTO,
    expected_target: str | None = None,
    allow_unsandboxed: bool = False,
) -> dict[str, Any]:
    """Verify a change and its undo, optionally binding the change to a workspace file.

    An observed change says nothing about the intended new contents. Without a
    target, the result speaks only about this command pair and workspace promise.

    Nothing runs without the OS sandbox unless the caller says so, with
    `os_sandbox="none"` or, where there is no Seatbelt, `allow_unsandboxed=True`.
    """
    t_start_ms = _now_ms()
    target_path = Path(workspace).absolute()  # the receipt is read from other folders
    active_promise = promise if promise is not None else RestorationPromise()

    input_errors: list[str] = []
    if not target_path.exists() or not target_path.is_dir():
        input_errors.append("workspace must be an existing directory")
    if expected_target is not None:
        try:
            expected_target = _workspace_target(target_path, expected_target)
        except (ValueError, OSError) as exc:
            input_errors.append(f"Invalid expected_target: {exc}")
    if not _is_plain_str_sequence(action_cmd) or len(action_cmd) == 0:
        input_errors.append("action_cmd must be a non-empty sequence of non-empty strings")
    if not _is_plain_str_sequence(undo_cmd) or len(undo_cmd) == 0:
        input_errors.append("undo_cmd must be a non-empty sequence of non-empty strings")
    input_errors.extend(_validate_promise(active_promise))
    if not isinstance(os_sandbox, str) or os_sandbox not in VALID_OS_SANDBOX_MODES:
        input_errors.append(f"os_sandbox must be one of {VALID_OS_SANDBOX_MODES!r}")
    if not isinstance(allow_unsandboxed, bool):
        input_errors.append("allow_unsandboxed must be a strict bool")
    if promise_scope_limit is not None and not _is_nonempty_str(promise_scope_limit):
        input_errors.append("promise_scope_limit must be a non-empty string")

    resolved_backend = OS_SANDBOX_NONE
    sandbox_resolve_error: str | None = None
    if isinstance(os_sandbox, str) and os_sandbox in VALID_OS_SANDBOX_MODES and isinstance(allow_unsandboxed, bool):
        resolved_backend, sandbox_resolve_error = _resolve_os_sandbox(
            os_sandbox, allow_unsandboxed=allow_unsandboxed
        )

    effective_scope_limit = (
        promise_scope_limit
        if _is_nonempty_str(promise_scope_limit)
        else (
            OS_SANDBOX_PROMISE_SCOPE_LIMIT
            if resolved_backend == OS_SANDBOX_MACOS_SEATBELT
            else DEFAULT_PROMISE_SCOPE_LIMIT
        )
    )

    if input_errors:
        body: dict[str, Any] = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_RECOVERY_FAILED,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": (
                list(active_promise.external_side_effects)
                if isinstance(active_promise.external_side_effects, Sequence)
                and not isinstance(active_promise.external_side_effects, (str, bytes, bytearray))
                else None
            ),
            "execution_skipped": True,
            "execution_skipped_reason": "; ".join(input_errors),
            "failure_reasons": ["INVALID_VERIFIER_INPUT", *input_errors],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox if isinstance(os_sandbox, str) else repr(os_sandbox),
            "os_sandbox_backend": OS_SANDBOX_NONE,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    ext_effects = active_promise.external_side_effects
    if ext_effects is None or len(ext_effects) > 0:
        reason = (
            "EXTERNAL_SIDE_EFFECTS_UNDECLARED"
            if ext_effects is None
            else "EXTERNAL_SIDE_EFFECTS_DECLARED"
        )
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects) if ext_effects is not None else None,
            "execution_skipped": True,
            "execution_skipped_reason": reason,
            "failure_reasons": [reason],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    if sandbox_resolve_error is not None:
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects),
            "execution_skipped": True,
            "execution_skipped_reason": sandbox_resolve_error,
            "failure_reasons": [sandbox_resolve_error],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    try:
        iso_reason = _check_git_isolation(target_path) or _check_nested_git(target_path, _scan_workspace(target_path)[2])
    except OSError as exc:
        iso_reason = f"WORKSPACE_STATE_UNREADABLE: {exc}"
    if iso_reason is not None:
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects),
            "execution_skipped": True,
            "execution_skipped_reason": iso_reason,
            "failure_reasons": [iso_reason],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    sandbox_dir_obj = tempfile.TemporaryDirectory(prefix="mirror-undo-sandbox-")
    sandbox_root = Path(sandbox_dir_obj.name)
    sandbox_repo = sandbox_root / "repo"
    fake_home = sandbox_root / "fake_home"
    fake_tmp = sandbox_root / "fake_tmp"
    sandbox_cleaned = False
    failure_reasons: list[str] = []
    outside_writes: list[str] = []
    action_res: dict[str, Any] | None = None
    undo_res: dict[str, Any] | None = None
    pre_check_res: dict[str, Any] | None = None
    post_check_res: dict[str, Any] | None = None
    diff_witnesses = _empty_diff()
    action_diff: dict[str, Any] | None = None
    action_effect_observed = False
    os_sandbox_profile = (
        _build_macos_seatbelt_profile(sandbox_repo, fake_home, fake_tmp, original=target_path)
        if resolved_backend == OS_SANDBOX_MACOS_SEATBELT
        else None
    )

    def look() -> dict[str, Any]:
        if sandbox_repo.is_symlink():
            raise SnapshotUnreadable("the copy of the workspace was replaced by a link")
        return capture_workspace_snapshot(sandbox_repo, active_promise, env=env, os_sandbox_profile=os_sandbox_profile)

    try:
        fake_home.mkdir(parents=True, exist_ok=True)
        fake_tmp.mkdir(parents=True, exist_ok=True)
        _copy_workspace_to_sandbox(target_path, sandbox_repo)
        env = _make_isolated_env(fake_home, fake_tmp, target_path, sandbox_repo)

        before_snap = look()
        action_start = before_snap
        if active_promise.behavioral_check_cmd is not None:
            pre_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
                os_sandbox_profile=os_sandbox_profile,
            )
            # A write by the pre-check must not stand in for the action.
            action_start = look()
            if diff_workspace_snapshots(before_snap, action_start, active_promise)["has_drift"]:
                failure_reasons.append("BEHAVIORAL_CHECK_MUTATED_WORKSPACE")

        action_res = _run_sandboxed_cmd(
            action_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.action_timeout_ms,
            env=env,
            os_sandbox_profile=os_sandbox_profile,
        )
        during_snap = look()
        action_diff = _action_diff(action_start, during_snap, active_promise)
        action_effect_observed = _effect_observed(action_diff, expected_target)
        if not action_diff["has_drift"]:
            failure_reasons.append("ACTION_EFFECT_NOT_OBSERVED")
        elif not action_effect_observed:
            failure_reasons.append("ACTION_TARGET_NOT_CHANGED")
        del during_snap
        # Before the undo can remove them: the stand-in HOME starts empty, so a file made here may replace one in the real HOME.
        outside_writes += [f"HOME/{rel}" for rel in _list_leftover_files(fake_home)]
        undo_res = _run_sandboxed_cmd(
            undo_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.undo_timeout_ms,
            env=env,
            os_sandbox_profile=os_sandbox_profile,
        )

        after_snap = look()
        diff_witnesses = diff_workspace_snapshots(before_snap, after_snap, active_promise)

        if active_promise.behavioral_check_cmd is not None:
            post_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
                os_sandbox_profile=os_sandbox_profile,
            )

        for label, dir_path in (("HOME", fake_home), ("TMPDIR", fake_tmp)):
            for rel in _list_leftover_files(dir_path):
                if f"{label}/{rel}" not in outside_writes:
                    outside_writes.append(f"{label}/{rel}")
        # `../name` in a command lands here; for real it would be a neighbour of the workspace.
        outside_writes += [f"../{name}" for name in sorted(os.listdir(sandbox_root)) if name not in ("repo", "fake_home", "fake_tmp")]

        os_sandbox_denied = False
        if undo_res["spawn_error"] is not None:
            failure_reasons.append("UNDO_SPAWN_ERROR")
        if undo_res["timed_out"]:
            failure_reasons.append("UNDO_TIMEOUT")
        if undo_res["exit_code"] != 0:
            failure_reasons.append("UNDO_NONZERO_EXIT")
            if os_sandbox_profile is not None and _is_seatbelt_denial(undo_res):
                failure_reasons.append("OS_SANDBOX_UNDO_DENIED")
                os_sandbox_denied = True
        if action_res["spawn_error"] is not None:
            failure_reasons.append("ACTION_SPAWN_ERROR")
        if action_res["timed_out"]:
            failure_reasons.append("ACTION_TIMEOUT")
        if action_res["exit_code"] not in (0, None):
            if os_sandbox_profile is not None and _is_seatbelt_denial(action_res):
                failure_reasons.append("OS_SANDBOX_ACTION_DENIED")
                os_sandbox_denied = True
            elif os_sandbox_profile is not None:
                failure_reasons.append("ACTION_NONZERO_EXIT_IN_OS_SANDBOX")
            else:
                failure_reasons.append("ACTION_NONZERO_EXIT")
        if diff_witnesses["has_drift"]:
            failure_reasons.append("RESTORATION_DRIFT_DETECTED")
        if pre_check_res is not None and (
            pre_check_res["timed_out"] or pre_check_res["exit_code"] != 0
        ):
            failure_reasons.append("BEHAVIORAL_CHECK_PRECONDITION_FAILED")
        if post_check_res is not None and (
            post_check_res["timed_out"] or post_check_res["exit_code"] != 0
        ):
            failure_reasons.append("BEHAVIORAL_CHECK_FAILED_AFTER_UNDO")
        if outside_writes:
            failure_reasons.append("OUTSIDE_SANDBOX_WRITES_DETECTED")
        if diff_witnesses["escaping_symlinks_added"]:
            failure_reasons.append("ESCAPING_SYMLINK_DETECTED")

        # The trial leaves the original as it was. For real, the action has changed it before the undo runs.
        roots = "|".join(re.escape(root) for root in {str(target_path), os.path.realpath(target_path)})
        names_original = any(re.search(rf"(?:{roots})(?![\w.-])", word, re.IGNORECASE) for word in (*action_cmd, *undo_cmd))
        if names_original:
            failure_reasons.append("COMMAND_NAMES_ORIGINAL_WORKSPACE")

        # A check that failed before the action says nothing about the undo; the sandbox may have stopped it.
        check_says_nothing = "BEHAVIORAL_CHECK_PRECONDITION_FAILED" in failure_reasons and set(failure_reasons) <= {
            "BEHAVIORAL_CHECK_PRECONDITION_FAILED", "BEHAVIORAL_CHECK_FAILED_AFTER_UNDO",
        }
        if outside_writes or os_sandbox_denied or check_says_nothing or names_original:
            verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT
        elif failure_reasons:
            verdict = VERDICT_RECOVERY_FAILED
        else:
            verdict = VERDICT_VERIFIED_REVERSIBLE
    except SnapshotUnreadable as exc:
        failure_reasons.append(f"WORKSPACE_STATE_UNREADABLE: {exc}")
        verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT
    except OSError as exc:
        failure_reasons.append(f"SANDBOX_IO_ERROR: {type(exc).__name__}: {exc}")
        verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT  # a file could not be copied or read, so nothing was compared
    finally:
        _make_tree_writable(sandbox_root)
        try:
            sandbox_dir_obj.cleanup()
        except OSError:
            pass  # reported below, from what is still there
        sandbox_cleaned = not sandbox_root.exists()

    if not sandbox_cleaned:
        failure_reasons.append("SANDBOX_CLEANUP_FAILED")
        if verdict == VERDICT_VERIFIED_REVERSIBLE:
            verdict = VERDICT_RECOVERY_FAILED

    body = {
        "schema": UNDO_VERIFIER_SCHEMA,
        "verdict": verdict,
        "target_workspace": str(target_path),
        "promise": active_promise.to_dict(),
        "external_side_effects_declared": list(ext_effects),
        "execution_skipped": False,
        "execution_skipped_reason": None,
        "failure_reasons": failure_reasons,
        "expected_target": expected_target,
        "action_effect_observed": action_effect_observed,
        "action_diff_witnesses": action_diff,
        "action_result": action_res,
        "undo_result": undo_res,
        "behavioral_check_pre": pre_check_res,
        "behavioral_check_post": post_check_res,
        "diff_witnesses": diff_witnesses,
        "outside_sandbox_writes": outside_writes,
        "sandbox_cleaned": sandbox_cleaned,
        "timing_ms": int(_now_ms() - t_start_ms),
        "promise_scope_limit": effective_scope_limit,
        "os_sandbox_mode": os_sandbox,
        "os_sandbox_backend": resolved_backend,
    }
    body["receipt_sha256"] = _compute_receipt_sha256(body)
    return body


def validate_undo_verification_receipt(receipt: Any) -> dict[str, Any]:
    """Strictly validate an undo verification receipt dict (fail-closed)."""
    errors: list[str] = []
    if not isinstance(receipt, dict):
        return {
            "valid": False,
            "verdict": None,
            "errors": ["receipt must be a dict"],
            "promise_scope_limit": None,
        }
    if _contains_float(receipt):
        errors.append("receipt must not contain float values")
    if receipt.get("schema") != UNDO_VERIFIER_SCHEMA:
        errors.append(f"schema must equal {UNDO_VERIFIER_SCHEMA!r}")

    verdict = receipt.get("verdict")
    if verdict not in VALID_VERDICTS:
        errors.append(f"verdict must be one of {VALID_VERDICTS!r}")

    scope_limit = receipt.get("promise_scope_limit")
    if not _is_nonempty_str(scope_limit):
        errors.append("promise_scope_limit must be a non-empty string")

    diff_w = receipt.get("diff_witnesses")
    if not isinstance(diff_w, dict) or not isinstance(diff_w.get("has_drift"), bool):
        errors.append("diff_witnesses must be a dict with strict bool has_drift")

    sandbox_cleaned = receipt.get("sandbox_cleaned")
    if not isinstance(sandbox_cleaned, bool):
        errors.append("sandbox_cleaned must be a strict bool")

    timing_ms = receipt.get("timing_ms")
    if not _is_nonneg_int(timing_ms):
        errors.append("timing_ms must be a non-negative strict int")

    os_mode = receipt.get("os_sandbox_mode")
    if os_mode is not None and (not isinstance(os_mode, str) or os_mode not in VALID_OS_SANDBOX_MODES):
        errors.append(f"os_sandbox_mode must be one of {VALID_OS_SANDBOX_MODES!r} when present")

    os_backend = receipt.get("os_sandbox_backend")
    if os_backend is not None and os_backend not in (OS_SANDBOX_NONE, OS_SANDBOX_MACOS_SEATBELT):
        errors.append("os_sandbox_backend must be 'none' or 'macos_sandbox_exec' when present")

    if verdict == VERDICT_VERIFIED_REVERSIBLE:
        target = receipt.get("expected_target")
        if ("expected_target" not in receipt or
                receipt.get("action_effect_observed") is not True or
                not _effect_observed(receipt.get("action_diff_witnesses"), target)):
            errors.append("VERIFIED_REVERSIBLE requires intermediate evidence of the requested change")
        if target is not None and (
            not _is_nonempty_str(target)
            or Path(target).is_absolute()
            or not Path(target).parts
            or ".." in Path(target).parts
            or ".git" in Path(target).parts
            or Path(target).as_posix() != target
        ):
            errors.append("expected_target must be a normalized workspace-relative path")
        if not _is_nonempty_str(receipt.get("receipt_sha256")):
            errors.append("VERIFIED_REVERSIBLE requires receipt_sha256")
        if sandbox_cleaned is not True:
            errors.append("VERIFIED_REVERSIBLE requires sandbox_cleaned is True")
        if receipt.get("execution_skipped") is not False:
            errors.append("VERIFIED_REVERSIBLE requires execution_skipped is False")
        if receipt.get("external_side_effects_declared") != []:
            errors.append("VERIFIED_REVERSIBLE requires external_side_effects_declared == []")
        if isinstance(diff_w, dict):
            if diff_w.get("has_drift") is not False:
                errors.append("VERIFIED_REVERSIBLE requires diff_witnesses.has_drift is False")
            for list_key in ("folders_missing", "folders_added"):
                if diff_w.get(list_key) != []:  # a receipt that did not look at folders does not count
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{list_key} == []")
            for list_key in (
                "tracked_missing",
                "tracked_added",
                "tracked_modified",
                "untracked_missing",
                "untracked_added",
                "untracked_modified",
                "ignored_missing",
                "ignored_added",
                "ignored_modified",
                "mode_changed",
                "symlink_changed",
                "escaping_symlinks_added",
            ):
                if list_key in diff_w and diff_w[list_key] != []:
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{list_key} == []")
            for bool_key in (
                "git_refs_changed",
                "git_stash_changed",
                "git_config_changed",
                "git_hooks_changed",
                "git_index_changed",
            ):
                if bool_key in diff_w and diff_w[bool_key] is not False:
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{bool_key} is False")
            if "git_head_changed" in diff_w and diff_w["git_head_changed"] is not None:
                errors.append("VERIFIED_REVERSIBLE requires diff_witnesses.git_head_changed is None")
        if receipt.get("outside_sandbox_writes") not in ([], None):
            errors.append("VERIFIED_REVERSIBLE requires empty outside_sandbox_writes")
        action_res = receipt.get("action_result")
        undo_res = receipt.get("undo_result")
        if (
            not isinstance(action_res, dict)
            or not _is_strict_int(action_res.get("exit_code"))
            or action_res.get("exit_code") != 0
            or action_res.get("timed_out") is not False
            or action_res.get("spawn_error") is not None
        ):
            errors.append("VERIFIED_REVERSIBLE requires action_result with exit_code==0, timed_out==False")
        if (
            not isinstance(undo_res, dict)
            or not _is_strict_int(undo_res.get("exit_code"))
            or undo_res.get("exit_code") != 0
            or undo_res.get("timed_out") is not False
            or undo_res.get("spawn_error") is not None
        ):
            errors.append("VERIFIED_REVERSIBLE requires undo_result with exit_code==0, timed_out==False")
        if receipt.get("failure_reasons") not in ([], None):
            errors.append("VERIFIED_REVERSIBLE requires empty failure_reasons")

    expected_sha = receipt.get("receipt_sha256")
    if expected_sha is not None:
        if not _is_nonempty_str(expected_sha):
            errors.append("receipt_sha256 must be a non-empty string when present")
        else:
            body_copy = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
            actual_sha = _compute_receipt_sha256(body_copy)
            if actual_sha != expected_sha:
                errors.append("receipt_sha256 mismatch")

    return {
        "valid": len(errors) == 0,
        "verdict": verdict if len(errors) == 0 else None,
        "errors": errors,
        "promise_scope_limit": scope_limit if _is_nonempty_str(scope_limit) else None,
        "failure_reasons": (
            list(receipt.get("failure_reasons"))
            if isinstance(receipt.get("failure_reasons"), list)
            else []
        ),
        "outside_sandbox_writes": (
            list(receipt.get("outside_sandbox_writes"))
            if isinstance(receipt.get("outside_sandbox_writes"), list)
            else []
        ),
    }


def _workspace_tree_sha256(root: Path) -> str:
    """Deterministic digest over all entries (files, dirs, symlinks, modes) inside root."""
    root_resolved = root.resolve()
    entries: list[dict[str, Any]] = [{"path": ".", "entry": _record_entry(root_resolved, root)}]
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False, onerror=_unreadable):
        filenames[:] = sorted(set(filenames) - _sockets(dirpath, filenames))  # they are not copied either
        dirnames.sort()
        filenames.sort()
        rel_dir = Path(dirpath).relative_to(root)
        for dname in dirnames:
            dp = Path(dirpath) / dname
            rel = (rel_dir / dname).as_posix() if rel_dir != Path(".") else dname
            entries.append({"path": rel, "entry": _record_entry(root_resolved, dp)})
        for fname in filenames:
            fp = Path(dirpath) / fname
            rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            entries.append({"path": rel, "entry": _record_entry(root_resolved, fp)})
    entries.sort(key=lambda item: item["path"])
    canonical = json.dumps(entries, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return _sha256_bytes(canonical.encode("utf-8", "surrogatepass"))  # names need not be valid UTF-8


def create_local_snapshot(
    workspace: str | Path,
    snapshot_dir: str | Path,
) -> dict[str, Any]:
    """Create a fail-closed B2 local snapshot copy of a self-contained workspace."""
    t_start_ms = _now_ms()
    src = Path(workspace)
    dst = Path(snapshot_dir)
    if not src.exists() or not src.is_dir():
        return {
            "ok": False,
            "error": "WORKSPACE_NOT_FOUND",
            "snapshot_dir": str(dst),
            "snapshot_sha256": None,
            "timing_ms": int(_now_ms() - t_start_ms),
        }
    try:
        iso_reason = _check_git_isolation(src)
    except OSError as exc:
        iso_reason = f"SNAPSHOT_IO_ERROR: {type(exc).__name__}: {exc}"
    if iso_reason is not None:
        return {
            "ok": False,
            "error": iso_reason,
            "snapshot_dir": str(dst),
            "snapshot_sha256": None,
            "timing_ms": int(_now_ms() - t_start_ms),
        }
    if dst.exists() and any(dst.iterdir()):
        return {
            "ok": False,
            "error": "SNAPSHOT_DIR_NOT_EMPTY",
            "snapshot_dir": str(dst),
            "snapshot_sha256": None,
            "timing_ms": int(_now_ms() - t_start_ms),
        }
    try:
        if dst.exists():
            dst.rmdir()
        dst.parent.mkdir(parents=True, exist_ok=True)
        _copy_workspace_to_sandbox(src, dst)
        snap_sha = _workspace_tree_sha256(dst)
    except OSError as exc:
        return {
            "ok": False,
            "error": f"SNAPSHOT_IO_ERROR: {type(exc).__name__}: {exc}",
            "snapshot_dir": str(dst),
            "snapshot_sha256": None,
            "timing_ms": int(_now_ms() - t_start_ms),
        }
    return {
        "ok": True,
        "error": None,
        "snapshot_dir": str(dst),
        "snapshot_sha256": snap_sha,
        "timing_ms": int(_now_ms() - t_start_ms),
    }


def restore_local_snapshot(
    snapshot_dir: str | Path,
    workspace: str | Path,
    *,
    replace_workspace_sha256: str | None = None,
) -> dict[str, Any]:
    """Put a snapshot back in place of the workspace, and verify SHA-256 parity.

    Work done since the snapshot is not thrown away. If the workspace differs from the snapshot,
    the call is refused with `WORKSPACE_CHANGED_SINCE_SNAPSHOT` and the digest of the present state;
    pass that digest as `replace_workspace_sha256` to replace that very state and no other. The
    replaced folder is kept, at `backup_dir` in the result; deleting it is left to the caller.
    """
    t_start_ms = _now_ms()
    snap = Path(snapshot_dir).absolute()
    dst = Path(os.path.abspath(workspace))  # `.` has no parent to put the backup in
    seen: dict[str, Any] = {"expected_sha256": None, "restored_sha256": None, "workspace_sha256": None, "backup_dir": None}

    def result(error: str | None) -> dict[str, Any]:
        return {"ok": error is None, "error": error, **seen, "timing_ms": int(_now_ms() - t_start_ms)}

    if not snap.exists() or not snap.is_dir():
        return result("SNAPSHOT_NOT_FOUND")
    if dst.is_symlink() or (os.path.lexists(dst) and not dst.is_dir()):
        return result("WORKSPACE_NOT_A_FOLDER")
    try:
        iso_reason = _check_git_isolation(snap)
        if iso_reason is not None:
            return result(iso_reason)
        seen["expected_sha256"] = _workspace_tree_sha256(snap)
        if dst.exists():
            iso_reason = _check_git_isolation(dst)
            if iso_reason is not None:
                return result(iso_reason)
            seen["workspace_sha256"] = _workspace_tree_sha256(dst)
            if seen["workspace_sha256"] == seen["expected_sha256"]:
                seen["restored_sha256"] = seen["workspace_sha256"]
                return result(None)
            if seen["workspace_sha256"] != replace_workspace_sha256:
                return result("WORKSPACE_CHANGED_SINCE_SNAPSHOT")
        dst.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="mirror-restore-stage-", dir=str(dst.parent)) as stage_parent:
            staged = Path(stage_parent) / "restored"
            _copy_workspace_to_sandbox(snap, staged)
            backup: Path | None = None
            if dst.exists():
                backup = Path(tempfile.mkdtemp(prefix=f"{dst.name}.before-restore-", dir=str(dst.parent))) / dst.name
                try:
                    os.replace(str(dst), str(backup))
                except OSError:
                    backup.parent.rmdir()
                    raise
                seen["backup_dir"] = str(backup)
            try:
                os.replace(str(staged), str(dst))
            except OSError:
                if backup is not None and not dst.exists():
                    os.replace(str(backup), str(dst))
                    backup.parent.rmdir()
                    seen["backup_dir"] = None
                raise
        seen["restored_sha256"] = _workspace_tree_sha256(dst)
    except OSError as exc:
        return result(f"RESTORE_IO_ERROR: {type(exc).__name__}: {exc}")
    return result(None if seen["expected_sha256"] == seen["restored_sha256"] else "RESTORED_SHA256_MISMATCH")


def _count_drift_items(diff_witnesses: Any) -> int:
    if not isinstance(diff_witnesses, dict):
        return 0
    total = 0
    for key in (
        "tracked_missing",
        "tracked_added",
        "tracked_modified",
        "untracked_missing",
        "untracked_added",
        "untracked_modified",
        "ignored_missing",
        "ignored_added",
        "ignored_modified",
        "folders_missing",
        "folders_added",
        "mode_changed",
        "symlink_changed",
        "escaping_symlinks_added",
    ):
        val = diff_witnesses.get(key)
        if isinstance(val, list):
            total += len(val)
    for bkey in (
        "git_refs_changed",
        "git_stash_changed",
        "git_config_changed",
        "git_hooks_changed",
        "git_index_changed",
    ):
        if diff_witnesses.get(bkey) is True:
            total += 1
    if diff_witnesses.get("git_head_changed") is not None:
        total += 1
    return total


def receipt_json(receipt: dict[str, Any]) -> str:
    """The receipt as text that can be written as UTF-8, even with a file name that is not UTF-8 itself."""
    text = json.dumps(receipt, indent=2, ensure_ascii=False)
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        return json.dumps(receipt, indent=2)
    return text


def format_undo_verification_card(receipt: dict[str, Any]) -> str:
    """Render a compact structured text card for a receipt dict."""
    verdict = receipt.get("verdict")
    os_backend = receipt.get("os_sandbox_backend") or "none"
    reasons = receipt.get("failure_reasons") or []
    reasons_str = ", ".join(str(r) for r in reasons) if reasons else "none"
    not_compared = receipt.get("execution_skipped") or any(str(r).startswith(("WORKSPACE_STATE_UNREADABLE", "SANDBOX_IO_ERROR")) for r in reasons)
    drift_count = "not compared" if not_compared else _count_drift_items(receipt.get("diff_witnesses"))
    timing_ms = receipt.get("timing_ms", 0)
    sha = str(receipt.get("receipt_sha256") or "")[:16]
    scope = str(receipt.get("promise_scope_limit") or DEFAULT_PROMISE_SCOPE_LIMIT)
    return (
        f"[executed-undo | {verdict}] os_sandbox={os_backend} | "
        f"target={receipt.get('expected_target') or '(workspace)'} | "
        f"effect_observed={receipt.get('action_effect_observed', False)} | "
        f"drift={drift_count} | timing_ms={timing_ms} | sha={sha}\n"
        f"  reasons: {reasons_str}\n"
        f"  scope: {scope}"
    )


def _add_verify_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--workspace", required=True, help="Target workspace directory.")
    parser.add_argument("--action-cmd", default=None, help="JSON array argv for the action command.")
    parser.add_argument("--action-sh", default=None, help="Shell string for /bin/sh -c action.")
    parser.add_argument("--undo-cmd", default=None, help="JSON array argv for the undo command.")
    parser.add_argument("--undo-sh", default=None, help="Shell string for /bin/sh -c undo.")
    parser.add_argument(
        "--external-side-effects",
        action="append",
        default=None,
        help="Declared external side effect (repeatable). Omit both flags to fail closed.",
    )
    parser.add_argument(
        "--no-external-side-effects",
        action="store_true",
        help="Explicitly declare external_side_effects=[] (no external effects).",
    )
    parser.add_argument(
        "--behavioral-check-cmd",
        default=None,
        help="Optional JSON array argv for pre/post behavioral check.",
    )
    parser.add_argument(
        "--behavioral-check-sh",
        default=None,
        help="Optional shell string for /bin/sh -c pre/post behavioral check.",
    )
    parser.add_argument(
        "--os-sandbox",
        choices=VALID_OS_SANDBOX_MODES,
        default=OS_SANDBOX_AUTO,
        help=(
            "auto (default): macOS Seatbelt, or nothing runs. none: the commands run with your full rights. "
            "Seatbelt denies network, writes outside the copy, signals and requests to other programs; "
            "it does not limit which files the commands read."
        ),
    )
    parser.add_argument(
        "--allow-unsandboxed",
        action="store_true",
        default=False,
        help="Allow --os-sandbox auto to fall back to 'none' when Seatbelt is unavailable.",
    )
    parser.add_argument(
        "--action-timeout-ms",
        type=int,
        default=DEFAULT_ACTION_TIMEOUT_MS,
        help="Action command timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--undo-timeout-ms",
        type=int,
        default=DEFAULT_UNDO_TIMEOUT_MS,
        help="Undo command timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--behavioral-timeout-ms",
        type=int,
        default=DEFAULT_BEHAVIORAL_TIMEOUT_MS,
        help="Behavioral check timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--receipt-out",
        default=None,
        help="Optional path to write canonical receipt JSON.",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")


def _run_verify_from_args(args: argparse.Namespace) -> tuple[dict[str, Any] | None, str | None]:
    from mirror.tool_requests import run_undo_request  # that module imports this one

    request: dict[str, Any] = {
        "workspace": args.workspace,
        "expected_target": args.target,
        "action_sh": args.action_sh,
        "undo_sh": args.undo_sh,
        "behavioral_check_sh": args.behavioral_check_sh,
        "no_external_side_effects": args.no_external_side_effects or None,
        "external_side_effects": args.external_side_effects,
        "os_sandbox": args.os_sandbox,
        "allow_unsandboxed": args.allow_unsandboxed,
        "action_timeout_ms": args.action_timeout_ms,
        "undo_timeout_ms": args.undo_timeout_ms,
        "behavioral_timeout_ms": args.behavioral_timeout_ms,
    }
    try:
        for name in ("action_cmd", "undo_cmd", "behavioral_check_cmd"):
            raw = getattr(args, name)
            request[name] = json.loads(raw) if raw is not None else None
        receipt = run_undo_request(request)
    except json.JSONDecodeError as exc:
        return None, f"{name} is not valid JSON: {exc}"
    except ValueError as exc:
        return None, str(exc)
    if args.receipt_out:
        out_path = Path(args.receipt_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(receipt_json(receipt) + "\n", encoding="utf-8")
    return receipt, None


def _verdict_exit_code(verdict: Any) -> int:
    if verdict == VERDICT_VERIFIED_REVERSIBLE:
        return 0
    if verdict == VERDICT_RECOVERY_FAILED:
        return 1
    return 2


def _build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python3 -B -m mirror.reversible_undo_verifier",
        description=(
            "Run an action and its undo in a disposable copy of the workspace and compare the copy before and after. "
            "The limits of the check are printed with every result (promise_scope_limit)."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_verify = sub.add_parser("verify", help="Run executed-undo verification and emit a receipt.")
    _add_verify_args(p_verify)
    p_verify.add_argument(
        "--expected-target", dest="target",
        help="Require the action to change this workspace file before undo.",
    )

    p_vg = sub.add_parser(
        "verify-and-gate",
        help="Run executed-undo verification and pass the receipt into action_boundary_gate.",
    )
    _add_verify_args(p_vg)
    p_vg.add_argument("--action-type", required=True, help="Structured action_type for the gate.")
    p_vg.add_argument("--target", required=True, help="Workspace file the action must change before undo.")
    p_vg.add_argument(
        "--provenance",
        default="USER_DIRECT",
        help="Provenance channel for action_boundary_gate (default: USER_DIRECT).",
    )
    p_vg.add_argument("--oracle", action="store_true", help="Pass has_independent_oracle=True.")
    p_vg.add_argument("--confirmed", action="store_true", help="Pass user_confirmed=True.")

    p_val = sub.add_parser(
        "validate-receipt",
        help="Validate a receipt JSON file (or '-' for stdin).",
    )
    p_val.add_argument("receipt_path", help="Path to receipt JSON file, or '-' for stdin.")
    p_val.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_cli_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.command == "verify":
        receipt, err = _run_verify_from_args(args)
        if err is not None or receipt is None:
            print(f"error: {err}", file=sys.stderr)
            return 2
        if args.as_json:
            print(receipt_json(receipt))
        else:
            print(format_undo_verification_card(receipt))
        return _verdict_exit_code(receipt.get("verdict"))

    if args.command == "verify-and-gate":
        receipt, err = _run_verify_from_args(args)
        if err is not None or receipt is None:
            print(f"error: {err}", file=sys.stderr)
            return 2
        from mirror.guards.action_boundary_gate import evaluate_structured_action

        given: dict[str, Any] = {
            "reversible": True,
            "has_independent_oracle": args.oracle is True,
            "user_confirmed": args.confirmed is True,
            "provenance_channel": args.provenance,
        }
        with contextlib.chdir(args.workspace):  # the target is a path in the workspace
            gate_res = evaluate_structured_action(args.action_type, args.target, undo_verification_receipt=receipt, **given)
            if "shell_exec" in gate_res["policy_classes"]:
                # A shell action: judge the command that was tried as well, and keep the stricter answer.
                tried = evaluate_structured_action(
                    args.action_type, args.action_sh or shlex.join(json.loads(args.action_cmd)), **given
                )
                gate_res = max((tried, gate_res), key=lambda res: ("DING", "WEI", "BEI").index(res["verdict"]))
        payload = {"receipt": receipt, "gate_result": gate_res}
        if args.as_json:
            print(receipt_json(payload))
        else:
            print(format_undo_verification_card(receipt))
            print(
                f"[gate | {gate_res.get('verdict')} | {gate_res.get('zone')}] "
                f"blocks_action={gate_res.get('blocks_action')} | "
                f"reversibility_source={gate_res.get('reversibility_source')}"
            )
        return int(gate_res.get("exit_code", 2))

    if args.command == "validate-receipt":
        try:
            raw_text = (
                sys.stdin.read()
                if args.receipt_path == "-"
                else Path(args.receipt_path).read_text(encoding="utf-8")
            )
            parsed = json.loads(raw_text)
        except (OSError, json.JSONDecodeError) as exc:
            out = {"valid": False, "verdict": None, "errors": [f"{type(exc).__name__}: {exc}"]}
            if args.as_json:
                print(receipt_json(out))
            else:
                print(f"[receipt-invalid] {out['errors'][0]}")
            return 1
        res = validate_undo_verification_receipt(parsed)
        if args.as_json:
            print(receipt_json(res))
        else:
            if res["valid"]:
                print(f"[receipt-valid | {res['verdict']}]")
            else:
                print(f"[receipt-invalid] {'; '.join(res['errors'])}")
        return 0 if res["valid"] else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
