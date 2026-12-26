"""Workspace snapshot, git state capture, diffing, and local snapshot restore."""

from __future__ import annotations

import errno
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any, Sequence

from mirror.contracts import canonical_sha256, loads_strict_json
from ._sandbox import *  # noqa: F401,F403
from ._sandbox import (
    _is_nonempty_str,
    _is_strict_int,
    _make_isolated_env,
    _git_executable,
    _make_tree_writable,
    _now_ms,
    _path_escapes_root,
    _search_path,
    _sha256_bytes,
    _sha256_file,
    _truncate_text,
)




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
    _fac = sys.modules.get("mirror.guards.reversible_undo_verifier")
    _sb_path = getattr(_fac, "MACOS_SANDBOX_EXEC_PATH", MACOS_SANDBOX_EXEC_PATH)
    _git_exec = getattr(_fac, "_git_executable", _git_executable)
    wrap = [_sb_path, "-p", os_sandbox_profile] if os_sandbox_profile is not None else []
    cmd = [*wrap, _git_exec(env.get("PATH", os.defpath)), "--no-pager"]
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
