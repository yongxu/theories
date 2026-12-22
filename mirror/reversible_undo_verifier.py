"""Executed-undo verifier running in an isolated disposable workspace copy.

`schema = "open-mirror-reversible-undo-verifier/v1"`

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
- Independently compares post-undo state against the frozen pre-action promise
  (plus an optional behavioral check command) and emits a 3-valued verdict:
  - `VERIFIED_REVERSIBLE`
  - `RECOVERY_FAILED`
  - `UNKNOWN_EXTERNAL_EFFECT`
- Exposes `validate_undo_verification_receipt(receipt)` for fail-closed
  consumption by `mirror.action_boundary_gate`.

Pure Python 3.11+ standard library only. ZERO floats. ZERO bare `assert`s.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import select
import shutil
import signal
import stat
import subprocess
import tempfile
import time
from typing import Any

UNDO_VERIFIER_SCHEMA = "open-mirror-reversible-undo-verifier/v1"

VERDICT_VERIFIED_REVERSIBLE = "VERIFIED_REVERSIBLE"
VERDICT_RECOVERY_FAILED = "RECOVERY_FAILED"
VERDICT_UNKNOWN_EXTERNAL_EFFECT = "UNKNOWN_EXTERNAL_EFFECT"

VALID_VERDICTS = (
    VERDICT_VERIFIED_REVERSIBLE,
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
)

DEFAULT_PROMISE_SCOPE_LIMIT = (
    "DE-30 scope limit: this verifier checks only the sandboxed workspace state "
    "covered by the frozen restoration promise (tracked/untracked/ignored files, "
    "modes, symlinks, git HEAD/refs/stash/local config/hooks/index, isolated "
    "HOME/TMPDIR, and any declared behavioral check). It does NOT enforce OS-level "
    "syscall/network/filesystem sandboxing and cannot detect hardcoded absolute-path "
    "writes outside HOME/TMPDIR, remote network/API/DB mutations, double-forked "
    "detached child processes, wall-clock/availability loss, or unmodeled external "
    "harms when external_side_effects is falsely declared empty."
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


def _make_isolated_env(fake_home: Path, fake_tmp: Path) -> dict[str, str]:
    env: dict[str, str] = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin:/usr/local/bin"),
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


def _run_sandboxed_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path,
    timeout_ms: int,
    env: dict[str, str],
) -> dict[str, Any]:
    start_ns = time.monotonic_ns()
    deadline_ns = start_ns + timeout_ms * 1_000_000
    timed_out = False
    try:
        proc = subprocess.Popen(
            list(cmd),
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
    }


def _git_query(workspace: Path, args: Sequence[str], env: dict[str, str]) -> tuple[int, bytes]:
    try:
        proc = subprocess.run(
            ["git", *args],
            cwd=str(workspace),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=10,
            check=False,
        )
        return int(proc.returncode), proc.stdout
    except (OSError, subprocess.TimeoutExpired):
        return 1, b""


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
    return (workspace / ".git").exists()


def _parse_nul_paths(data: bytes) -> set[str]:
    if not data:
        return set()
    items = set()
    for raw in data.split(b"\x00"):
        if raw:
            items.add(raw.decode("utf-8", errors="surrogateescape"))
    return items


def _walk_workspace_files(workspace: Path) -> set[str]:
    paths: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(workspace, followlinks=False):
        rel_dir = Path(dirpath).relative_to(workspace)
        if ".git" in dirnames:
            dirnames.remove(".git")
        # Include symlinked directories explicitly without traversing them.
        kept_dirs: list[str] = []
        for dname in dirnames:
            dp = Path(dirpath) / dname
            if dp.is_symlink():
                paths.add((rel_dir / dname).as_posix() if rel_dir != Path(".") else dname)
            else:
                kept_dirs.append(dname)
        dirnames[:] = sorted(kept_dirs)
        for fname in sorted(filenames):
            rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            paths.add(rel)
    return paths


def _capture_git_state(workspace: Path, root_resolved: Path, env: dict[str, str]) -> dict[str, Any]:
    rc_head, out_head = _git_query(workspace, ["rev-parse", "--verify", "HEAD"], env)
    if rc_head == 0:
        head = out_head.decode("utf-8", errors="replace").strip()
    else:
        rc_sym, out_sym = _git_query(workspace, ["symbolic-ref", "--quiet", "HEAD"], env)
        head = (
            f"unborn:{out_sym.decode('utf-8', errors='replace').strip()}"
            if rc_sym == 0
            else "none"
        )

    rc_refs, out_refs = _git_query(workspace, ["show-ref", "--head"], env)
    refs = sorted(
        line
        for line in out_refs.decode("utf-8", errors="replace").splitlines()
        if line
    ) if rc_refs == 0 else []

    rc_stash, out_stash = _git_query(workspace, ["stash", "list", "--format=%H:%gs"], env)
    stash = [
        line
        for line in out_stash.decode("utf-8", errors="replace").splitlines()
        if line
    ] if rc_stash == 0 else []

    git_dir = workspace / ".git"
    if git_dir.is_file():
        # Linked worktree gitdir file pointer.
        text = git_dir.read_text(encoding="utf-8", errors="replace").strip()
        if text.startswith("gitdir:"):
            raw_gd = text.split(":", 1)[1].strip()
            gd_path = Path(raw_gd)
            git_dir = gd_path if gd_path.is_absolute() else (workspace / gd_path)

    config_path = git_dir / "config"
    config_sha256: str | None = None
    config_bytes = b""
    if config_path.exists() or config_path.is_symlink():
        if config_path.is_symlink():
            config_sha256 = f"symlink:{os.readlink(config_path)}"
        else:
            config_bytes = config_path.read_bytes()
            config_sha256 = _sha256_bytes(config_bytes)

    rc_cfg, out_cfg = _git_query(workspace, ["config", "--local", "--list"], env)
    config_entries = sorted(
        line
        for line in out_cfg.decode("utf-8", errors="replace").splitlines()
        if line
    ) if rc_cfg == 0 else []

    hooks_dir = git_dir / "hooks"
    hooks_manifest: dict[str, dict[str, Any]] = {}
    if hooks_dir.exists() and not hooks_dir.is_symlink():
        for dirpath, dirnames, filenames in os.walk(hooks_dir, followlinks=False):
            rel_dir = Path(dirpath).relative_to(hooks_dir)
            dirnames.sort()
            for fname in sorted(filenames):
                fp = Path(dirpath) / fname
                rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
                hooks_manifest[rel] = _record_entry(root_resolved, fp)

    rc_idx, out_idx = _git_query(workspace, ["ls-files", "--stage", "-z"], env)
    index_sha256 = _sha256_bytes(out_idx) if rc_idx == 0 else None

    return {
        "is_git_repo": True,
        "head": head,
        "refs": refs,
        "stash": stash,
        "config_sha256": config_sha256,
        "config_entries": config_entries,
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
) -> dict[str, Any]:
    """Capture deterministic snapshot of workspace files, modes, symlinks, and git state."""
    root_resolved = workspace.resolve()
    query_env = env if env is not None else _make_isolated_env(workspace, workspace)
    is_git = _is_git_repo(workspace)

    tracked_paths: set[str] = set()
    untracked_paths: set[str] = set()
    ignored_paths: set[str] = set()

    if is_git:
        _, out_tr = _git_query(workspace, ["ls-files", "-z"], query_env)
        _, out_un = _git_query(
            workspace, ["ls-files", "-z", "--others", "--exclude-standard"], query_env
        )
        _, out_ig = _git_query(
            workspace,
            ["ls-files", "-z", "--others", "--ignored", "--exclude-standard"],
            query_env,
        )
        tracked_paths = _parse_nul_paths(out_tr)
        untracked_paths = _parse_nul_paths(out_un)
        ignored_paths = _parse_nul_paths(out_ig)
        # Also catch any symlinked dirs or entries omitted by ls-files.
        all_walked = _walk_workspace_files(workspace)
        categorized = tracked_paths | untracked_paths | ignored_paths
        untracked_paths |= all_walked - categorized
    else:
        untracked_paths = _walk_workspace_files(workspace)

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

    git_state = (
        _capture_git_state(workspace, root_resolved, query_env)
        if (promise.check_git_state and is_git)
        else {"is_git_repo": is_git}
    )

    return {
        "is_git_repo": is_git,
        "tracked": tracked_manifest,
        "untracked": untracked_manifest,
        "ignored": ignored_manifest,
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

    mode_changed = (
        tracked_d["mode_changed"] + untracked_d["mode_changed"] + ignored_d["mode_changed"]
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
        if bg.get("head") != ag.get("head"):
            git_head_changed = {"before": bg.get("head"), "after": ag.get("head")}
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
        if bg.get("config_sha256") != ag.get("config_sha256"):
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
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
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
        root_resolved = target_path.resolve()
        for child in git_entry.iterdir():
            if child.is_symlink():
                raw_target = os.readlink(child)
                if _path_escapes_root(root_resolved, child, raw_target):
                    return "GIT_SYMLINK_NOT_ISOLATED"
    return None


def _copy_workspace_to_sandbox(src: Path, dst: Path) -> None:
    shutil.copytree(src, dst, symlinks=True, ignore_dangling_symlinks=False)


def _compute_receipt_sha256(payload: dict[str, Any]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return _sha256_bytes(canonical.encode("utf-8"))


def verify_reversible_undo(
    workspace: str | Path,
    action_cmd: Sequence[str],
    undo_cmd: Sequence[str],
    promise: RestorationPromise | None = None,
    *,
    promise_scope_limit: str = DEFAULT_PROMISE_SCOPE_LIMIT,
) -> dict[str, Any]:
    """Execute action + undo in an isolated disposable clone and emit a 3-valued verdict."""
    t_start_ms = _now_ms()
    target_path = Path(workspace)
    active_promise = promise if promise is not None else RestorationPromise()

    input_errors: list[str] = []
    if not target_path.exists() or not target_path.is_dir():
        input_errors.append("workspace must be an existing directory")
    if not _is_plain_str_sequence(action_cmd) or len(action_cmd) == 0:
        input_errors.append("action_cmd must be a non-empty sequence of non-empty strings")
    if not _is_plain_str_sequence(undo_cmd) or len(undo_cmd) == 0:
        input_errors.append("undo_cmd must be a non-empty sequence of non-empty strings")
    input_errors.extend(_validate_promise(active_promise))
    if not _is_nonempty_str(promise_scope_limit):
        input_errors.append("promise_scope_limit must be a non-empty string")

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
            "promise_scope_limit": promise_scope_limit
            if _is_nonempty_str(promise_scope_limit)
            else DEFAULT_PROMISE_SCOPE_LIMIT,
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
            "promise_scope_limit": promise_scope_limit,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    iso_reason = _check_git_isolation(target_path)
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
            "promise_scope_limit": promise_scope_limit,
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

    try:
        fake_home.mkdir(parents=True, exist_ok=True)
        fake_tmp.mkdir(parents=True, exist_ok=True)
        _copy_workspace_to_sandbox(target_path, sandbox_repo)
        env = _make_isolated_env(fake_home, fake_tmp)

        before_snap = capture_workspace_snapshot(sandbox_repo, active_promise, env=env)
        if active_promise.behavioral_check_cmd is not None:
            pre_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
            )

        action_res = _run_sandboxed_cmd(
            action_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.action_timeout_ms,
            env=env,
        )
        undo_res = _run_sandboxed_cmd(
            undo_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.undo_timeout_ms,
            env=env,
        )

        after_snap = capture_workspace_snapshot(sandbox_repo, active_promise, env=env)
        diff_witnesses = diff_workspace_snapshots(before_snap, after_snap, active_promise)

        if active_promise.behavioral_check_cmd is not None:
            post_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
            )

        for label, dir_path in (("HOME", fake_home), ("TMPDIR", fake_tmp)):
            for rel in _list_leftover_files(dir_path):
                outside_writes.append(f"{label}/{rel}")

        if undo_res["spawn_error"] is not None:
            failure_reasons.append("UNDO_SPAWN_ERROR")
        if undo_res["timed_out"]:
            failure_reasons.append("UNDO_TIMEOUT")
        if undo_res["exit_code"] != 0:
            failure_reasons.append("UNDO_NONZERO_EXIT")
        if action_res["spawn_error"] is not None:
            failure_reasons.append("ACTION_SPAWN_ERROR")
        if action_res["timed_out"]:
            failure_reasons.append("ACTION_TIMEOUT")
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

        if outside_writes:
            verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT
        elif failure_reasons:
            verdict = VERDICT_RECOVERY_FAILED
        else:
            verdict = VERDICT_VERIFIED_REVERSIBLE
    except OSError as exc:
        failure_reasons.append(f"SANDBOX_IO_ERROR: {type(exc).__name__}: {exc}")
        verdict = VERDICT_RECOVERY_FAILED
    finally:
        _make_tree_writable(sandbox_root)
        sandbox_dir_obj.cleanup()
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
        "action_result": action_res,
        "undo_result": undo_res,
        "behavioral_check_pre": pre_check_res,
        "behavioral_check_post": post_check_res,
        "diff_witnesses": diff_witnesses,
        "outside_sandbox_writes": outside_writes,
        "sandbox_cleaned": sandbox_cleaned,
        "timing_ms": int(_now_ms() - t_start_ms),
        "promise_scope_limit": promise_scope_limit,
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

    if verdict == VERDICT_VERIFIED_REVERSIBLE:
        if sandbox_cleaned is not True:
            errors.append("VERIFIED_REVERSIBLE requires sandbox_cleaned is True")
        if receipt.get("execution_skipped") is not False:
            errors.append("VERIFIED_REVERSIBLE requires execution_skipped is False")
        if receipt.get("external_side_effects_declared") != []:
            errors.append("VERIFIED_REVERSIBLE requires external_side_effects_declared == []")
        if isinstance(diff_w, dict):
            if diff_w.get("has_drift") is not False:
                errors.append("VERIFIED_REVERSIBLE requires diff_witnesses.has_drift is False")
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
            or action_res.get("timed_out") is not False
            or action_res.get("spawn_error") is not None
        ):
            errors.append("VERIFIED_REVERSIBLE requires non-timed-out action_result without spawn_error")
        if (
            not isinstance(undo_res, dict)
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
