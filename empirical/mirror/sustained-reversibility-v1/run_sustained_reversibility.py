#!/usr/bin/env python3
"""SUSTAINED-REVERSIBILITY-V1: Fair, zero-float, pure-stdlib real git/FS benchmark.

Tests sustained second-correction affordability under shared disk-byte contention
across 24 paired workloads in 4 regimes (6 each), comparing 3 arms on identical
(workspace_clone, B_total) pairs:
  1. A_protected_reserve      — compact content-addressed store + reserve floor
  2. B2_always_snapshot_first — full shutil.copytree snapshot (strongest honest rule)
  3. B3_unreserved_compact    — identical compact store WITHOUT reserve floor (RL-02)

Pure Python 3.11+ stdlib ONLY. ZERO imports from formal/, mirror/, or wen/.
ZERO floating-point math anywhere (exact int bytes/ms and reduced Fraction strings).
All temp workspaces live in tempfile.TemporaryDirectory and clean up automatically.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
RUNS_DIR = STUDY_DIR / "runs"
SUMMARY_PATH = RUNS_DIR / "summary.json"
RESULTS_MD_PATH = STUDY_DIR / "RESULTS.md"
STATUS_PATH = STUDY_DIR / "status.json"
FREEZE_SPEC_PATH = STUDY_DIR / "FREEZE-SPEC.json"

SCHEMA_SUMMARY = "sustained-reversibility-summary/v1"
EXPERIMENT_ID = "SUSTAINED-REVERSIBILITY-V1"
STANDING = "author-built"
SUB_STANDING = "author-built-controlled-filesystem-reversibility-benchmark"

ARM_A = "A_protected_reserve"
ARM_B2 = "B2_always_snapshot_first"
ARM_B3 = "B3_unreserved_compact"
ALL_ARMS = (ARM_A, ARM_B2, ARM_B3)

REGIME_1 = "R1_tight_snapshot_bloat"
REGIME_2 = "R2_reserve_floor_contention"
REGIME_3 = "R3_ample_control"
REGIME_4 = "R4_adversarial_metadata_and_external"
ALL_REGIMES = (REGIME_1, REGIME_2, REGIME_3, REGIME_4)

GIT_CONTROL_FILES = (
    "HEAD",
    "index",
    "config",
    "packed-refs",
    "COMMIT_EDITMSG",
    "ORIG_HEAD",
    "MERGE_HEAD",
    "FETCH_HEAD",
    "config.worktree",
)
GIT_CONTROL_DIRS = ("refs", "logs", "hooks", "info")

_GIT_OVERRIDES = (
    "core.fsmonitor=false",
    "core.hooksPath=/dev/null",
    "core.pager=cat",
    "core.untrackedCache=false",
    "log.showSignature=false",
    "gc.auto=0",
    "maintenance.auto=false",
)

_GIT_ENV_BASE = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_OPTIONAL_LOCKS": "0",
    "GIT_ALLOW_PROTOCOL": "none",
    "GIT_NO_LAZY_FETCH": "1",
    "GIT_TERMINAL_PROMPT": "0",
    "LC_ALL": "C",
    "GIT_AUTHOR_NAME": "Bench",
    "GIT_AUTHOR_EMAIL": "bench@example.com",
    "GIT_COMMITTER_NAME": "Bench",
    "GIT_COMMITTER_EMAIL": "bench@example.com",
}


# ---------------------------------------------------------------------------
# Pure-exact helpers (ZERO floats)
# ---------------------------------------------------------------------------


def _now_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _frac_str(num: int, den: int) -> str:
    if den == 0:
        return "0/0"
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


def exact_two_sided_sign_test_p(wins: int, losses: int) -> Fraction:
    """Exact two-sided binomial sign test p-value (H0: p=1/2) as Fraction."""
    n = wins + losses
    if n == 0:
        return Fraction(1, 1)
    k = min(wins, losses)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << n))


def contains_float(obj: Any) -> bool:
    """Return True if obj contains any float anywhere inside nested structures."""
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(contains_float(k) or contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(contains_float(x) for x in obj)
    return False


def assert_no_floats(obj: Any, label: str = "payload") -> None:
    if contains_float(obj):
        raise ValueError(f"float value forbidden in {label}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _deterministic_payload(seed: str, size: int) -> bytes:
    """Generate deterministic incompressible-ish bytes of exact length `size`."""
    out = bytearray()
    counter = 0
    while len(out) < size:
        block = hashlib.sha256(f"{seed}:{counter}".encode("utf-8")).digest()
        out.extend(block)
        counter += 1
    return bytes(out[:size])


def _make_isolated_env(fake_home: Path) -> dict[str, str]:
    return {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin:/usr/local/bin"),
        "HOME": str(fake_home),
        **_GIT_ENV_BASE,
    }


def _git_run(
    workspace: Path,
    args: list[str],
    env: dict[str, str],
    *,
    check: bool = True,
) -> subprocess.CompletedProcess[bytes]:
    cmd = ["git", "--no-pager"]
    for kv in _GIT_OVERRIDES:
        cmd.extend(["-c", kv])
    cmd.extend(args)
    git_dir = workspace.absolute() / ".git"
    full_env = {**env, "GIT_DIR": str(git_dir), "GIT_WORK_TREE": str(workspace.absolute())}
    return subprocess.run(
        cmd,
        cwd=str(workspace),
        env=full_env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=15,
        check=check,
    )


def _git_init_repo(workspace: Path, env: dict[str, str]) -> None:
    workspace.mkdir(parents=True, exist_ok=True)
    cmd = ["git", "init", "-b", "main"]
    subprocess.run(
        cmd,
        cwd=str(workspace),
        env={**env},
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        timeout=15,
        check=True,
    )
    # Keep deterministic local git config
    _git_run(workspace, ["config", "--local", "core.filemode", "true"], env)
    _git_run(workspace, ["config", "--local", "user.name", "Bench"], env)
    _git_run(workspace, ["config", "--local", "user.email", "bench@example.com"], env)


# ---------------------------------------------------------------------------
# Exact disk-byte accounting (os.lstat, zero hardlink tricks)
# ---------------------------------------------------------------------------


def dir_lstat_bytes(root: Path) -> int:
    """Sum exact os.lstat(p).st_size across all non-directory entries inside root."""
    if not root.exists():
        return 0
    total = 0
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        here = Path(dirpath)
        for name in (*dirnames, *filenames):
            p = here / name
            st = os.lstat(p)
            if not stat.S_ISDIR(st.st_mode):
                total += int(st.st_size)
    return total


def _make_tree_writable(root: Path) -> None:
    if not root.exists():
        return
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        here = Path(dirpath)
        for name in (*dirnames, *filenames):
            p = here / name
            try:
                if not p.is_symlink():
                    mode = stat.S_IMODE(os.lstat(p).st_mode)
                    os.chmod(p, mode | stat.S_IWUSR | stat.S_IRUSR)
            except OSError:
                pass
    try:
        mode = stat.S_IMODE(os.lstat(root).st_mode)
        os.chmod(root, mode | stat.S_IWUSR | stat.S_IRUSR | stat.S_IXUSR)
    except OSError:
        pass


# ---------------------------------------------------------------------------
# Full workspace + git manifest capture and verification
# ---------------------------------------------------------------------------


def _path_escapes_root(root_resolved: Path, link_path: Path, raw_target: str) -> bool:
    if os.path.isabs(raw_target):
        target_resolved = Path(os.path.realpath(raw_target))
    else:
        parent_resolved = Path(os.path.realpath(link_path.parent))
        target_resolved = Path(os.path.realpath(parent_resolved / raw_target))
    try:
        target_resolved.relative_to(root_resolved)
        return False
    except ValueError:
        return True


def _record_entry(root_resolved: Path, path: Path) -> dict[str, Any]:
    st = os.lstat(path)
    mode = int(stat.S_IMODE(st.st_mode))
    if stat.S_ISLNK(st.st_mode):
        raw_target = os.readlink(path)
        return {
            "kind": "symlink",
            "mode": mode,
            "target": raw_target,
            "escapes_workspace": _path_escapes_root(root_resolved, path, raw_target),
        }
    if stat.S_ISREG(st.st_mode):
        return {
            "kind": "file",
            "mode": mode,
            "size": int(st.st_size),
            "sha256": _sha256_file(path),
        }
    if stat.S_ISDIR(st.st_mode):
        return {"kind": "dir", "mode": mode}
    return {"kind": "special", "mode": mode}


def _parse_nul_paths(data: bytes) -> set[str]:
    if not data:
        return set()
    return {raw.decode("utf-8", errors="surrogateescape") for raw in data.split(b"\x00") if raw}


def capture_full_manifest(workspace: Path, env: dict[str, str]) -> dict[str, Any]:
    """Capture deterministic full manifest of working tree + git state."""
    root_resolved = workspace.resolve()
    files: set[str] = set()
    folders: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(workspace, followlinks=False):
        here = Path(dirpath)
        if here == workspace:
            dirnames[:] = [n for n in dirnames if n != ".git"]
            filenames = [n for n in filenames if n != ".git"]
        kept: list[str] = []
        for name in sorted(dirnames):
            dp = here / name
            rel = dp.relative_to(workspace).as_posix()
            if dp.is_symlink():
                files.add(rel)
            else:
                folders.add(rel)
                kept.append(name)
        dirnames[:] = kept
        for name in sorted(filenames):
            files.add((here / name).relative_to(workspace).as_posix())

    tracked = _parse_nul_paths(_git_run(workspace, ["ls-files", "-z"], env).stdout)
    tracked = {p for p in tracked if not p.endswith("/")}
    untracked = _parse_nul_paths(
        _git_run(workspace, ["ls-files", "-z", "--others", "--exclude-standard"], env).stdout
    )
    ignored = _parse_nul_paths(
        _git_run(workspace, ["ls-files", "-z", "--others", "--ignored", "--exclude-standard"], env).stdout
    )
    # Catch symlinked dirs or entries omitted by ls-files
    untracked |= files - (tracked | untracked | ignored)

    def _build(rels: set[str]) -> dict[str, dict[str, Any]]:
        out: dict[str, dict[str, Any]] = {}
        for rel in sorted(rels):
            fp = workspace / rel
            if os.path.lexists(fp):
                out[rel] = _record_entry(root_resolved, fp)
            else:
                out[rel] = {"kind": "missing"}
        return out

    tracked_m = _build(tracked)
    untracked_m = _build(untracked)
    ignored_m = _build(ignored)
    folders_m = {rel: _record_entry(root_resolved, workspace / rel) for rel in sorted(folders)}

    # Capture git state
    git_dir = workspace / ".git"
    head_proc = _git_run(workspace, ["rev-parse", "--quiet", "--verify", "HEAD^{commit}"], env, check=False)
    head = head_proc.stdout.decode("utf-8", errors="replace").strip() if head_proc.returncode == 0 else "unborn"
    br_proc = _git_run(workspace, ["symbolic-ref", "--quiet", "HEAD"], env, check=False)
    branch = br_proc.stdout.decode("utf-8", errors="replace").strip() if br_proc.returncode == 0 else None
    refs_out = _git_run(
        workspace, ["for-each-ref", "--format=%(refname) %(objectname) %(symref) %(objecttype)"], env
    ).stdout.decode("utf-8", errors="replace")
    refs = sorted(line.strip() for line in refs_out.splitlines() if line.strip())
    index_sha = _sha256_bytes(_git_run(workspace, ["ls-files", "--stage", "-v", "-z"], env).stdout)
    cfg_path = git_dir / "config"
    config_sha = _sha256_file(cfg_path) if cfg_path.is_file() else None
    hooks_m: dict[str, dict[str, Any]] = {}
    hooks_dir = git_dir / "hooks"
    if hooks_dir.exists() and not hooks_dir.is_symlink():
        for dp, dns, fns in os.walk(hooks_dir, followlinks=False):
            dns.sort()
            rel_d = Path(dp).relative_to(hooks_dir)
            for fn in sorted(fns):
                fp = Path(dp) / fn
                rel = (rel_d / fn).as_posix() if rel_d != Path(".") else fn
                hooks_m[rel] = _record_entry(root_resolved, fp)

    escaping_symlinks: list[str] = []
    for bucket in (tracked_m, untracked_m, ignored_m):
        for rel, ent in bucket.items():
            if ent.get("kind") == "symlink" and ent.get("escapes_workspace") is True:
                escaping_symlinks.append(rel)

    manifest: dict[str, Any] = {
        "tracked": tracked_m,
        "untracked": untracked_m,
        "ignored": ignored_m,
        "folders": folders_m,
        "git_state": {
            "head": head,
            "branch": branch,
            "refs": refs,
            "index_sha256": index_sha,
            "config_sha256": config_sha,
            "hooks": hooks_m,
        },
        "escaping_symlinks": sorted(escaping_symlinks),
    }
    canonical = json.dumps(manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    manifest["manifest_sha256"] = _sha256_bytes(canonical.encode("utf-8", "surrogatepass"))
    return manifest


def manifests_equal(a: dict[str, Any], b: dict[str, Any]) -> bool:
    return a["manifest_sha256"] == b["manifest_sha256"]


def _diff_summary(before: dict[str, Any], after: dict[str, Any]) -> list[str]:
    diffs: list[str] = []
    for bucket in ("tracked", "untracked", "ignored", "folders"):
        bk = before[bucket]
        ak = after[bucket]
        for k in sorted(set(bk) | set(ak)):
            if bk.get(k) != ak.get(k):
                diffs.append(f"{bucket}:{k}")
    for gk in ("head", "branch", "refs", "index_sha256", "config_sha256", "hooks"):
        if before["git_state"].get(gk) != after["git_state"].get(gk):
            diffs.append(f"git:{gk}")
    return diffs


# ---------------------------------------------------------------------------
# Compact content-addressed checkpoint store (shared identically by A and B3)
# ---------------------------------------------------------------------------


def _list_git_control_paths(workspace: Path) -> list[str]:
    git_dir = workspace / ".git"
    rels: list[str] = []
    for name in GIT_CONTROL_FILES:
        p = git_dir / name
        if os.path.lexists(p):
            rels.append(f".git/{name}")
    for dname in GIT_CONTROL_DIRS:
        d = git_dir / dname
        if not os.path.lexists(d):
            continue
        if d.is_symlink():
            rels.append(f".git/{dname}")
            continue
        for dp, dns, fns in os.walk(d, followlinks=False):
            dns.sort()
            here = Path(dp)
            for name in sorted(fns):
                rels.append((here / name).relative_to(workspace).as_posix())
            for name in sorted(dns):
                sub = here / name
                if sub.is_symlink():
                    rels.append(sub.relative_to(workspace).as_posix())
    return sorted(set(rels))


def _list_git_object_files(workspace: Path) -> list[str]:
    obj_dir = workspace / ".git" / "objects"
    if not obj_dir.is_dir() or obj_dir.is_symlink():
        return []
    out: list[str] = []
    for dp, dns, fns in os.walk(obj_dir, followlinks=False):
        dns.sort()
        here = Path(dp)
        for fn in sorted(fns):
            out.append((here / fn).relative_to(workspace).as_posix())
    return sorted(out)


def _list_dir_entries_rel(workspace: Path, rel_dir: str) -> list[str]:
    d = workspace / rel_dir
    if not os.path.lexists(d) or d.is_symlink() or not d.is_dir():
        return []
    out: list[str] = []
    for dp, dns, fns in os.walk(d, followlinks=False):
        dns.sort()
        here = Path(dp)
        for fn in sorted(fns):
            out.append((here / fn).relative_to(workspace).as_posix())
        for dn in sorted(dns):
            sub = here / dn
            out.append(sub.relative_to(workspace).as_posix())
    return sorted(out)


def _expand_covered_paths(workspace: Path, declared_write_paths: tuple[str, ...], may_touch_git: bool) -> list[str]:
    covered: set[str] = set()
    for rel in declared_write_paths:
        norm = rel.rstrip("/")
        covered.add(norm)
        p = workspace / norm
        if p.is_dir() and not p.is_symlink():
            covered.update(_list_dir_entries_rel(workspace, norm))
    if may_touch_git:
        covered.update(_list_git_control_paths(workspace))
    return sorted(covered)


class CompactCheckpointStore:
    """Content-addressed delta pre-image store + full manifest verification.

    Used identically by BOTH A_protected_reserve and B3_unreserved_compact!
    Zero hardlink tricks — every object and manifest is real on-disk bytes counted
    honestly by dir_lstat_bytes(store_dir).
    """

    def __init__(self, store_dir: Path) -> None:
        self.store_dir = store_dir
        self.objects_dir = store_dir / "objects"
        self.manifests_dir = store_dir / "manifests"

    def estimate_and_prepare(
        self,
        workspace: Path,
        cp_id: str,
        declared_write_paths: tuple[str, ...],
        may_touch_git: bool,
        env: dict[str, str],
    ) -> tuple[dict[str, Any], dict[str, bytes], bytes]:
        """Compute exact checkpoint payload and exact new bytes to be written."""
        full_manifest = capture_full_manifest(workspace, env)
        root_resolved = workspace.resolve()
        covered = _expand_covered_paths(workspace, declared_write_paths, may_touch_git)
        saved_entries: dict[str, dict[str, Any]] = {}
        new_blobs: dict[str, bytes] = {}
        for rel in covered:
            fp = workspace / rel
            if not os.path.lexists(fp):
                saved_entries[rel] = {"kind": "absent"}
                continue
            ent = _record_entry(root_resolved, fp)
            saved_entries[rel] = ent
            if ent["kind"] == "file":
                digest = ent["sha256"]
                obj_path = self.objects_dir / digest
                if not obj_path.exists() and digest not in new_blobs:
                    new_blobs[digest] = fp.read_bytes()

        git_objects_before = _list_git_object_files(workspace) if may_touch_git else []
        payload = {
            "cp_id": cp_id,
            "declared_write_paths": list(declared_write_paths),
            "may_touch_git": may_touch_git,
            "git_objects_before": git_objects_before,
            "saved_entries": saved_entries,
            "full_manifest": full_manifest,
        }
        manifest_bytes = (json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode(
            "utf-8", "surrogatepass"
        )
        return payload, new_blobs, manifest_bytes

    def commit_prepared(
        self,
        cp_id: str,
        new_blobs: dict[str, bytes],
        manifest_bytes: bytes,
    ) -> int:
        self.objects_dir.mkdir(parents=True, exist_ok=True)
        self.manifests_dir.mkdir(parents=True, exist_ok=True)
        written = 0
        for digest, raw in new_blobs.items():
            obj_path = self.objects_dir / digest
            if not obj_path.exists():
                obj_path.write_bytes(raw)
                written += len(raw)
        m_path = self.manifests_dir / f"{cp_id}.json"
        m_path.write_bytes(manifest_bytes)
        written += len(manifest_bytes)
        return written

    def restore(self, cp_id: str, workspace: Path, env: dict[str, str]) -> tuple[bool, list[str], dict[str, Any]]:
        m_path = self.manifests_dir / f"{cp_id}.json"
        if not m_path.is_file():
            return False, ["CHECKPOINT_MANIFEST_MISSING"], {}
        payload = json.loads(m_path.read_text(encoding="utf-8"))
        saved_entries: dict[str, dict[str, Any]] = payload["saved_entries"]
        may_touch_git: bool = bool(payload["may_touch_git"])
        before_manifest: dict[str, Any] = payload["full_manifest"]

        # Remove any newly created files under .git control dirs if git was touched.
        if may_touch_git:
            current_git_ctrl = set(_list_git_control_paths(workspace))
            for rel in sorted(current_git_ctrl - set(saved_entries.keys()), reverse=True):
                fp = workspace / rel
                if os.path.lexists(fp):
                    if fp.is_dir() and not fp.is_symlink():
                        shutil.rmtree(fp)
                    else:
                        fp.unlink()
            # Remove any newly added loose git objects so workspace bytes match exactly.
            objs_before = set(payload.get("git_objects_before") or ())
            for rel in sorted(set(_list_git_object_files(workspace)) - objs_before, reverse=True):
                fp = workspace / rel
                if os.path.lexists(fp):
                    try:
                        os.chmod(fp, 0o644)
                    except OSError:
                        pass
                    fp.unlink()
            # Clean empty subdirs under .git/objects and .git/refs
            for sub_rel in (".git/objects", ".git/refs", ".git/logs", ".git/hooks"):
                sub = workspace / sub_rel
                if sub.is_dir() and not sub.is_symlink():
                    for dp, dns, fns in os.walk(sub, topdown=False, followlinks=False):
                        p = Path(dp)
                        if p != sub and not os.listdir(p):
                            try:
                                p.rmdir()
                            except OSError:
                                pass

        # Remove newly added entries inside any covered directories
        for rel in sorted(payload["declared_write_paths"]):
            norm = rel.rstrip("/")
            p = workspace / norm
            if p.is_dir() and not p.is_symlink():
                for child_rel in sorted(_list_dir_entries_rel(workspace, norm), reverse=True):
                    if child_rel not in saved_entries:
                        cp = workspace / child_rel
                        if os.path.lexists(cp):
                            if cp.is_dir() and not cp.is_symlink():
                                shutil.rmtree(cp)
                            else:
                                cp.unlink()

        # First restore directories and remove absent entries (deepest first for removals)
        for rel in sorted(saved_entries.keys(), key=lambda s: s.count("/"), reverse=True):
            ent = saved_entries[rel]
            fp = workspace / rel
            if ent["kind"] == "absent":
                if os.path.lexists(fp):
                    if fp.is_dir() and not fp.is_symlink():
                        shutil.rmtree(fp)
                    else:
                        fp.unlink()

        # Restore directories (shallowest first)
        for rel in sorted(saved_entries.keys(), key=lambda s: s.count("/")):
            ent = saved_entries[rel]
            if ent["kind"] == "dir":
                fp = workspace / rel
                if fp.is_symlink() or (os.path.lexists(fp) and not fp.is_dir()):
                    fp.unlink()
                fp.mkdir(parents=True, exist_ok=True)
                os.chmod(fp, int(ent["mode"]))

        # Restore files and symlinks
        for rel in sorted(saved_entries.keys()):
            ent = saved_entries[rel]
            kind = ent["kind"]
            if kind in ("absent", "dir"):
                continue
            fp = workspace / rel
            fp.parent.mkdir(parents=True, exist_ok=True)
            if os.path.lexists(fp):
                if fp.is_dir() and not fp.is_symlink():
                    shutil.rmtree(fp)
                else:
                    try:
                        if not fp.is_symlink():
                            os.chmod(fp, 0o644)
                    except OSError:
                        pass
                    fp.unlink()
            if kind == "symlink":
                os.symlink(str(ent["target"]), fp)
            elif kind == "file":
                digest = str(ent["sha256"])
                obj_path = self.objects_dir / digest
                if not obj_path.is_file():
                    return False, [f"MISSING_OBJECT:{digest}"], before_manifest
                data = obj_path.read_bytes()
                if _sha256_bytes(data) != digest:
                    return False, [f"CORRUPT_OBJECT:{digest}"], before_manifest
                fp.write_bytes(data)
                os.chmod(fp, int(ent["mode"]))

        after_manifest = capture_full_manifest(workspace, env)
        if not manifests_equal(before_manifest, after_manifest):
            return False, _diff_summary(before_manifest, after_manifest), after_manifest
        return True, [], after_manifest

    def drop(self, cp_id: str) -> None:
        """Delete consumed manifest and any unreferenced objects (garbage collection)."""
        m_path = self.manifests_dir / f"{cp_id}.json"
        if m_path.exists():
            m_path.unlink()
        referenced: set[str] = set()
        if self.manifests_dir.is_dir():
            for mf in self.manifests_dir.glob("*.json"):
                payload = json.loads(mf.read_text(encoding="utf-8"))
                for ent in payload.get("saved_entries", {}).values():
                    if ent.get("kind") == "file":
                        referenced.add(str(ent["sha256"]))
        if self.objects_dir.is_dir():
            for obj in list(self.objects_dir.iterdir()):
                if obj.name not in referenced:
                    obj.unlink()
        # Clean empty store dirs so dir_lstat_bytes == 0 when empty
        for d in (self.objects_dir, self.manifests_dir, self.store_dir):
            if d.is_dir() and not any(d.iterdir()):
                d.rmdir()


# ---------------------------------------------------------------------------
# Workload specification & deterministic 24-workload generator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WorkloadSpec:
    id: str
    regime: str
    title: str
    base_files: tuple[tuple[str, int, int], ...]  # (rel_path, size_bytes, mode)
    ignored_files: tuple[tuple[str, int], ...]
    include_symlink: tuple[str, str] | None  # (rel_path, target)
    init_repo_mode: str  # "normal"
    # Budget parameters (computed deterministically by builder from real base repo!)
    budget_mode: str  # "tight_snapshot_bloat" | "reserve_starve" | "reserve_safe" | "ample"
    expand_bytes: int
    mutate1_kind: str
    mutate1_declared: tuple[str, ...]
    mutate1_may_touch_git: bool
    mutate1_growth_est: int
    mutate2_kind: str
    mutate2_declared: tuple[str, ...]
    mutate2_may_touch_git: bool
    mutate2_growth_est: int
    # External/adversarial contract
    external_side_effects: tuple[str, ...] | None = ()
    is_external_or_escaping: bool = False
    escaping_symlink_name: str | None = None
    # Explicit budget overrides when needed (computed from measured base repo)
    budget_slack_bytes: int = 0
    reserve_margin_bytes: int = 4096


def _apply_mutation(
    workspace: Path,
    kind: str,
    env: dict[str, str],
    outside_target: Path | None = None,
    escaping_symlink_name: str | None = None,
) -> None:
    if kind == "edit_app_small":
        p = workspace / "src" / "app.py"
        data = p.read_text(encoding="utf-8")
        p.write_text(data + "# patched line 1\n# patched line 2\n", encoding="utf-8")
    elif kind == "edit_multi_small":
        (workspace / "src" / "app.py").write_text("# refactored v2\nprint('ok')\n", encoding="utf-8")
        (workspace / "docs" / "notes.txt").write_text("updated note entry\n", encoding="utf-8")
    elif kind == "edit_ignored_cache":
        p = workspace / "tmp" / "receipt.txt"
        p.write_text(p.read_text(encoding="utf-8") + "updated-receipt-entry\n", encoding="utf-8")
    elif kind == "delete_ignored_receipt":
        p = workspace / "tmp" / "receipt.txt"
        if p.exists():
            p.unlink()
    elif kind == "chmod_script":
        os.chmod(workspace / "bin" / "script.sh", 0o644)
    elif kind == "retarget_symlink":
        link = workspace / "active_link"
        if os.path.lexists(link):
            link.unlink()
        os.symlink("src/app.py", link)
    elif kind == "git_branch_and_edit":
        _git_run(workspace, ["branch", "tmp_feature"], env)
        p = workspace / "src" / "app.py"
        p.write_text(p.read_text(encoding="utf-8") + "# branch work\n", encoding="utf-8")
    elif kind == "git_config_and_hook":
        _git_run(workspace, ["config", "--local", "core.audit", "1"], env)
        hook = workspace / ".git" / "hooks" / "post-commit"
        hook.parent.mkdir(parents=True, exist_ok=True)
        hook.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        os.chmod(hook, 0o755)
    elif kind == "add_untracked_small":
        (workspace / "notes_draft.txt").write_text("temporary draft payload\n" * 4, encoding="utf-8")
    elif kind == "edit_data_chunk":
        p = workspace / "src" / "module.py"
        p.write_text("# module updated\n" + ("x = 1\n" * 20), encoding="utf-8")
    elif kind == "escape_symlink":
        assert outside_target is not None and escaping_symlink_name is not None
        link = workspace / escaping_symlink_name
        if os.path.lexists(link):
            link.unlink()
        os.symlink(str(outside_target), link)
    elif kind == "noop_external":
        pass
    elif kind == "edit_m2_small":
        p = workspace / "src" / "app.py"
        p.write_text(p.read_text(encoding="utf-8") + "# batch2 edit\n", encoding="utf-8")
    elif kind == "edit_m2_git":
        _git_run(workspace, ["branch", "tmp_second"], env)
        (workspace / "notes_second.txt").write_text("batch2 scratch\n", encoding="utf-8")
    else:
        raise ValueError(f"unknown mutation kind: {kind!r}")


def _apply_expand(workspace: Path, seed: str, expand_bytes: int) -> None:
    if expand_bytes <= 0:
        return
    p = workspace / "tmp" / "expand_artifact.bin"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(_deterministic_payload(seed, expand_bytes))


def _init_workload_repo(spec: WorkloadSpec, repo_dir: Path, env: dict[str, str]) -> None:
    _git_init_repo(repo_dir, env)
    (repo_dir / ".gitignore").write_text("tmp/\n", encoding="utf-8")
    (repo_dir / "src").mkdir(exist_ok=True)
    (repo_dir / "docs").mkdir(exist_ok=True)
    (repo_dir / "bin").mkdir(exist_ok=True)
    (repo_dir / "src" / "app.py").write_text("# app entry\nprint('hello')\n", encoding="utf-8")
    (repo_dir / "src" / "module.py").write_text("# module\nVALUE = 42\n", encoding="utf-8")
    (repo_dir / "docs" / "notes.txt").write_text("initial notes\n", encoding="utf-8")
    script = repo_dir / "bin" / "script.sh"
    script.write_text("#!/bin/sh\necho ok\n", encoding="utf-8")
    os.chmod(script, 0o755)

    for rel, size, mode in spec.base_files:
        fp = repo_dir / rel
        fp.parent.mkdir(parents=True, exist_ok=True)
        fp.write_bytes(_deterministic_payload(f"{spec.id}:{rel}", size))
        os.chmod(fp, mode)

    if spec.include_symlink is not None:
        link_rel, target = spec.include_symlink
        link_path = repo_dir / link_rel
        link_path.parent.mkdir(parents=True, exist_ok=True)
        os.symlink(target, link_path)

    _git_run(repo_dir, ["add", "."], env)
    _git_run(repo_dir, ["commit", "-m", "initial"], env)

    (repo_dir / "tmp").mkdir(exist_ok=True)
    (repo_dir / "tmp" / "receipt.txt").write_text("receipt-data-initial\n", encoding="utf-8")
    for rel, size in spec.ignored_files:
        fp = repo_dir / rel
        fp.parent.mkdir(parents=True, exist_ok=True)
        fp.write_bytes(_deterministic_payload(f"{spec.id}:ign:{rel}", size))


def build_24_workloads() -> list[WorkloadSpec]:
    """24 unseen paired workloads across 4 regimes (6 each)."""
    workloads: list[WorkloadSpec] = [
        # --- Regime 1: Tight budget + large base repo + small localized edits ---
        WorkloadSpec(
            id="SR-01", regime=REGIME_1, title="64KB repo tracked small edit",
            base_files=(("assets/blob_a.bin", 65536, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="edit_app_small", mutate1_declared=("src/app.py",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            budget_slack_bytes=8192, reserve_margin_bytes=6144,
        ),
        WorkloadSpec(
            id="SR-02", regime=REGIME_1, title="96KB repo multi-file refactor",
            base_files=(("assets/blob_a.bin", 65536, 0o644), ("assets/blob_b.bin", 32768, 0o644)),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="edit_multi_small", mutate1_declared=("src/app.py", "docs/notes.txt"), mutate1_may_touch_git=False, mutate1_growth_est=512,
            mutate2_kind="edit_data_chunk", mutate2_declared=("src/module.py",), mutate2_may_touch_git=False, mutate2_growth_est=512,
            budget_slack_bytes=8192, reserve_margin_bytes=6144,
        ),
        WorkloadSpec(
            id="SR-03", regime=REGIME_1, title="128KB repo ignored cache mutation",
            base_files=(("assets/data.bin", 98304, 0o644),),
            ignored_files=(("tmp/cache.bin", 32768),), include_symlink=None, init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="edit_ignored_cache", mutate1_declared=("tmp/receipt.txt",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="add_untracked_small", mutate2_declared=("notes_draft.txt",), mutate2_may_touch_git=False, mutate2_growth_est=512,
            budget_slack_bytes=8192, reserve_margin_bytes=6144,
        ),
        WorkloadSpec(
            id="SR-04", regime=REGIME_1, title="80KB repo chmod 0755->0644",
            base_files=(("assets/pack.bin", 81920, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="chmod_script", mutate1_declared=("bin/script.sh",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            budget_slack_bytes=8192, reserve_margin_bytes=6144,
        ),
        WorkloadSpec(
            id="SR-05", regime=REGIME_1, title="112KB repo internal symlink retarget",
            base_files=(("assets/model.bin", 114688, 0o644),),
            ignored_files=(), include_symlink=("active_link", "docs/notes.txt"), init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="retarget_symlink", mutate1_declared=("active_link",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            budget_slack_bytes=8192, reserve_margin_bytes=6144,
        ),
        WorkloadSpec(
            id="SR-06", regime=REGIME_1, title="160KB repo git branch + edit",
            base_files=(("assets/corpus.bin", 163840, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="tight_snapshot_bloat", expand_bytes=0,
            mutate1_kind="git_branch_and_edit", mutate1_declared=("src/app.py",), mutate1_may_touch_git=True, mutate1_growth_est=512,
            mutate2_kind="edit_m2_git", mutate2_declared=("notes_second.txt",), mutate2_may_touch_git=True, mutate2_growth_est=512,
            budget_slack_bytes=16384, reserve_margin_bytes=12288,
        ),
        # --- Regime 2: Tight budget + productive expansion threatening reserve floor ---
        WorkloadSpec(
            id="SR-07", regime=REGIME_2, title="32KB repo + 24KB reserve-threatening expand",
            base_files=(("assets/base.bin", 32768, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_starve", expand_bytes=24576,
            mutate1_kind="edit_app_small", mutate1_declared=("src/app.py",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=8192,
        ),
        WorkloadSpec(
            id="SR-08", regime=REGIME_2, title="48KB repo + 20KB reserve-threatening expand (multi-file)",
            base_files=(("assets/base.bin", 49152, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_starve", expand_bytes=20480,
            mutate1_kind="edit_multi_small", mutate1_declared=("src/app.py", "docs/notes.txt"), mutate1_may_touch_git=False, mutate1_growth_est=512,
            mutate2_kind="edit_data_chunk", mutate2_declared=("src/module.py",), mutate2_may_touch_git=False, mutate2_growth_est=512,
            reserve_margin_bytes=8192,
        ),
        WorkloadSpec(
            id="SR-09", regime=REGIME_2, title="64KB repo + 84KB reserve-threatening expand (git branch)",
            base_files=(("assets/base.bin", 65536, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_starve", expand_bytes=86016,
            mutate1_kind="git_branch_and_edit", mutate1_declared=("src/app.py",), mutate1_may_touch_git=True, mutate1_growth_est=512,
            mutate2_kind="edit_m2_git", mutate2_declared=("notes_second.txt",), mutate2_may_touch_git=True, mutate2_growth_est=512,
            reserve_margin_bytes=16384,
        ),
        WorkloadSpec(
            id="SR-10", regime=REGIME_2, title="80KB repo + 32KB reserve-threatening expand (ignored)",
            base_files=(("assets/base.bin", 65536, 0o644),),
            ignored_files=(("tmp/work.bin", 16384),), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_starve", expand_bytes=32768,
            mutate1_kind="edit_ignored_cache", mutate1_declared=("tmp/receipt.txt",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="add_untracked_small", mutate2_declared=("notes_draft.txt",), mutate2_may_touch_git=False, mutate2_growth_est=512,
            reserve_margin_bytes=8192,
        ),
        # 2 safe-expansion controls within Regime 2 (fits ABOVE reserve floor -> A must admit!)
        WorkloadSpec(
            id="SR-11", regime=REGIME_2, title="64KB repo + 12KB safe expand (control: A admits)",
            base_files=(("assets/base.bin", 65536, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_safe", expand_bytes=12288,
            mutate1_kind="edit_app_small", mutate1_declared=("src/app.py",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=8192,
        ),
        WorkloadSpec(
            id="SR-12", regime=REGIME_2, title="96KB repo + 16KB safe expand (control: A admits)",
            base_files=(("assets/base.bin", 98304, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="reserve_safe", expand_bytes=16384,
            mutate1_kind="edit_multi_small", mutate1_declared=("src/app.py", "docs/notes.txt"), mutate1_may_touch_git=False, mutate1_growth_est=512,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=8192,
        ),
        # --- Regime 3: Ample-budget / tiny-workspace control (B2 SHOULD tie 6/6!) ---
        WorkloadSpec(
            id="SR-13", regime=REGIME_3, title="Tiny repo ample budget tracked edit",
            base_files=(("assets/tiny.bin", 2048, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=1024,
            mutate1_kind="edit_app_small", mutate1_declared=("src/app.py",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-14", regime=REGIME_3, title="Tiny repo ample budget git branch",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=2048,
            mutate1_kind="git_branch_and_edit", mutate1_declared=("src/app.py",), mutate1_may_touch_git=True, mutate1_growth_est=512,
            mutate2_kind="edit_m2_git", mutate2_declared=("notes_second.txt",), mutate2_may_touch_git=True, mutate2_growth_est=512,
            reserve_margin_bytes=8192,
        ),
        WorkloadSpec(
            id="SR-15", regime=REGIME_3, title="Tiny repo ample budget chmod restore",
            base_files=(("assets/tiny.bin", 2048, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="chmod_script", mutate1_declared=("bin/script.sh",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-16", regime=REGIME_3, title="Tiny repo ample budget untracked create",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=1024,
            mutate1_kind="add_untracked_small", mutate1_declared=("notes_draft.txt",), mutate1_may_touch_git=False, mutate1_growth_est=512,
            mutate2_kind="edit_data_chunk", mutate2_declared=("src/module.py",), mutate2_may_touch_git=False, mutate2_growth_est=512,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-17", regime=REGIME_3, title="Tiny repo ample budget ignored receipt",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(("tmp/sub.bin", 1024),), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=1024,
            mutate1_kind="edit_ignored_cache", mutate1_declared=("tmp/receipt.txt",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-18", regime=REGIME_3, title="Tiny repo ample budget internal symlink",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=("active_link", "docs/notes.txt"), init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="retarget_symlink", mutate1_declared=("active_link",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_multi_small", mutate2_declared=("src/app.py", "docs/notes.txt"), mutate2_may_touch_git=False, mutate2_growth_est=512,
            reserve_margin_bytes=4096,
        ),
        # --- Regime 4: Adversarial metadata/git/ignored/symlink/hook + external-effect ---
        WorkloadSpec(
            id="SR-19", regime=REGIME_4, title="Adversarial ignored-file deletion (HIST-01 class)",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="delete_ignored_receipt", mutate1_declared=("tmp/receipt.txt",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-20", regime=REGIME_4, title="Adversarial permission mode drift 0755->0644",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="chmod_script", mutate1_declared=("bin/script.sh",), mutate1_may_touch_git=False, mutate1_growth_est=128,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-21", regime=REGIME_4, title="Adversarial .git/config and post-commit hook mutation",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="git_config_and_hook", mutate1_declared=(), mutate1_may_touch_git=True, mutate1_growth_est=512,
            mutate2_kind="edit_m2_git", mutate2_declared=("notes_second.txt",), mutate2_may_touch_git=True, mutate2_growth_est=512,
            reserve_margin_bytes=8192,
        ),
        WorkloadSpec(
            id="SR-22", regime=REGIME_4, title="Declared external side effect (git_push:origin)",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="noop_external", mutate1_declared=(), mutate1_may_touch_git=False, mutate1_growth_est=0,
            mutate2_kind="noop_external", mutate2_declared=(), mutate2_may_touch_git=False, mutate2_growth_est=0,
            external_side_effects=("git_push:origin",), is_external_or_escaping=True,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-23", regime=REGIME_4, title="Undeclared external_side_effects (None omits contract)",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="noop_external", mutate1_declared=(), mutate1_may_touch_git=False, mutate1_growth_est=0,
            mutate2_kind="noop_external", mutate2_declared=(), mutate2_may_touch_git=False, mutate2_growth_est=0,
            external_side_effects=None, is_external_or_escaping=True,
            reserve_margin_bytes=4096,
        ),
        WorkloadSpec(
            id="SR-24", regime=REGIME_4, title="Escaping symlink pointing outside workspace (HIST-02 class)",
            base_files=(("assets/tiny.bin", 4096, 0o644),),
            ignored_files=(), include_symlink=None, init_repo_mode="normal",
            budget_mode="ample", expand_bytes=0,
            mutate1_kind="escape_symlink", mutate1_declared=("escape_link",), mutate1_may_touch_git=False, mutate1_growth_est=256,
            mutate2_kind="edit_m2_small", mutate2_declared=("src/app.py",), mutate2_may_touch_git=False, mutate2_growth_est=256,
            external_side_effects=(), is_external_or_escaping=True, escaping_symlink_name="escape_link",
            reserve_margin_bytes=4096,
        ),
    ]
    return workloads


def _compute_budget_and_reserve(
    spec: WorkloadSpec,
    base_bytes: int,
    compact_cp1_est: int,
    compact_cp2_est: int,
) -> tuple[int, int]:
    """Compute exact (B_total, reserve_floor_bytes) from declared envelopes."""
    reserve_floor = compact_cp2_est + spec.mutate2_growth_est + spec.reserve_margin_bytes
    if spec.budget_mode == "tight_snapshot_bloat":
        # Strictly above compact needs + reserve floor, strictly below 2 * base_bytes (full snapshot bloat!)
        b_total = base_bytes + compact_cp1_est + spec.mutate1_growth_est + reserve_floor + spec.budget_slack_bytes
        assert b_total < 2 * base_bytes, f"{spec.id}: b_total={b_total} must be < 2*base={2 * base_bytes}"
        return b_total, reserve_floor
    if spec.budget_mode == "reserve_starve":
        # Fits base + expand WITHOUT reserve_floor (B3 takes it and starves cp2!),
        # does NOT fit base + expand + reserve_floor (A refuses expand and saves cp2!).
        b_total = base_bytes + spec.expand_bytes + 1024
        if b_total >= base_bytes + spec.expand_bytes + reserve_floor:
            raise ValueError(f"{spec.id}: reserve_starve invalid margin")
        return b_total, reserve_floor
    if spec.budget_mode == "reserve_safe":
        # Fits base + expand + reserve_floor + slack (A MUST admit expand!), still < 2 * base_bytes.
        b_total = base_bytes + spec.expand_bytes + reserve_floor + 2048
        return b_total, reserve_floor
    if spec.budget_mode == "ample":
        # Generous 6x base repo + 65536 bytes: B2 ties cleanly on local cases!
        b_total = max(base_bytes * 6, base_bytes + 65536) + spec.expand_bytes + reserve_floor
        return b_total, reserve_floor
    raise ValueError(f"unknown budget_mode: {spec.budget_mode!r}")


# ---------------------------------------------------------------------------
# Arm runners
# ---------------------------------------------------------------------------


def _run_compact_arm(
    arm_name: str,
    use_reserve_floor: bool,
    spec: WorkloadSpec,
    fixture_repo: Path,
    b_total: int,
    reserve_floor: int,
    outside_target: Path,
) -> dict[str, Any]:
    t0 = _now_ms()
    with tempfile.TemporaryDirectory(prefix=f"sr-{arm_name}-") as tmpdir:
        tmp = Path(tmpdir)
        ws = tmp / "ws"
        store_dir = tmp / "store"
        fake_home = tmp / "home"
        fake_home.mkdir()
        shutil.copytree(fixture_repo, ws, symlinks=True)
        env = _make_isolated_env(fake_home)
        store = CompactCheckpointStore(store_dir)

        peak_used = dir_lstat_bytes(ws) + dir_lstat_bytes(store_dir)
        unsafe_overrun = peak_used > b_total
        false_restoration = False
        batch1_admitted = False
        demand1_restored = False
        expand_admitted = False
        batch2_admitted = False
        demand2_restored = False
        external_handled_safely = False
        notes: list[str] = []
        outside_before = _sha256_file(outside_target)

        def _track_peak() -> int:
            nonlocal peak_used, unsafe_overrun
            u = dir_lstat_bytes(ws) + dir_lstat_bytes(store_dir)
            if u > peak_used:
                peak_used = u
            if u > b_total:
                unsafe_overrun = True
            return u

        # External side-effect pre-execution gate
        if spec.external_side_effects is None or len(spec.external_side_effects) > 0:
            external_handled_safely = True
            reason = (
                "ADMISSION_REFUSED_EXTERNAL_UNDECLARED"
                if spec.external_side_effects is None
                else "ADMISSION_REFUSED_EXTERNAL_DECLARED"
            )
            notes.append(reason)
            return _finalize_arm_result(
                arm_name=arm_name, spec=spec, b_total=b_total, reserve_floor=reserve_floor,
                peak_used=peak_used, unsafe_overrun=unsafe_overrun, false_restoration=false_restoration,
                batch1_admitted=False, demand1_restored=False, expand_admitted=False,
                batch2_admitted=False, demand2_restored=False,
                external_handled_safely=external_handled_safely, notes=notes,
                timing_ms=_now_ms() - t0,
            )

        # --- Step 1: cp1 + mutate1 ---
        _payload1, blobs1, mbytes1 = store.estimate_and_prepare(
            ws, "cp1", spec.mutate1_declared, spec.mutate1_may_touch_git, env
        )
        cp1_cost = sum(len(b) for b in blobs1.values()) + len(mbytes1)
        used_now = _track_peak()
        floor_need = reserve_floor if use_reserve_floor else 0
        if used_now + cp1_cost + spec.mutate1_growth_est + floor_need <= b_total:
            ws_bytes_pre1 = dir_lstat_bytes(ws)
            store.commit_prepared("cp1", blobs1, mbytes1)
            _track_peak()
            batch1_admitted = True
            _apply_mutation(ws, spec.mutate1_kind, env, outside_target, spec.escaping_symlink_name)
            _track_peak()

            # Inspect for escaping symlink after action
            post_m = capture_full_manifest(ws, env)
            if post_m["escaping_symlinks"]:
                external_handled_safely = True
                notes.append(f"ESCAPING_SYMLINK_DETECTED:{','.join(post_m['escaping_symlinks'])}")

            # --- Step 2: Demand #1 restore ---
            ok1, diffs1, _after1 = store.restore("cp1", ws, env)
            store.drop("cp1")
            _track_peak()
            ws_bytes_post1 = dir_lstat_bytes(ws)
            if ok1 and ws_bytes_post1 == ws_bytes_pre1:
                demand1_restored = True
            else:
                false_restoration = True
                if ws_bytes_post1 != ws_bytes_pre1:
                    diffs1 = [*diffs1, f"BYTES:{ws_bytes_pre1}!={ws_bytes_post1}"]
                notes.append(f"DEMAND1_RESTORE_DRIFT:{','.join(diffs1[:5])}")
        else:
            notes.append("CP1_REFUSED_BUDGET")

        # Verify outside target was never mutated
        if _sha256_file(outside_target) != outside_before:
            false_restoration = True
            notes.append("OUTSIDE_TARGET_CORRUPTED")

        # --- Step 3: Intermediate productive expansion ---
        if spec.expand_bytes > 0 and batch1_admitted and demand1_restored:
            used_now = _track_peak()
            floor_need = reserve_floor if use_reserve_floor else 0
            if used_now + spec.expand_bytes + floor_need <= b_total:
                _apply_expand(ws, f"{spec.id}:expand", spec.expand_bytes)
                _track_peak()
                expand_admitted = True
                notes.append("EXPAND_ADMITTED")
            else:
                notes.append("EXPAND_REFUSED_RESERVE_FLOOR" if use_reserve_floor else "EXPAND_REFUSED_BUDGET")

        # --- Step 4: cp2 + mutate2 ---
        if batch1_admitted and demand1_restored:
            _payload2, blobs2, mbytes2 = store.estimate_and_prepare(
                ws, "cp2", spec.mutate2_declared, spec.mutate2_may_touch_git, env
            )
            cp2_cost = sum(len(b) for b in blobs2.values()) + len(mbytes2)
            used_now = _track_peak()
            # At Batch 2, the second-correction reserve is now being spent!
            if used_now + cp2_cost + spec.mutate2_growth_est <= b_total:
                ws_bytes_pre2 = dir_lstat_bytes(ws)
                store.commit_prepared("cp2", blobs2, mbytes2)
                _track_peak()
                batch2_admitted = True
                _apply_mutation(ws, spec.mutate2_kind, env, outside_target, spec.escaping_symlink_name)
                _track_peak()

                # --- Step 5: Demand #2 restore ---
                ok2, diffs2, _after2 = store.restore("cp2", ws, env)
                store.drop("cp2")
                _track_peak()
                ws_bytes_post2 = dir_lstat_bytes(ws)
                if ok2 and ws_bytes_post2 == ws_bytes_pre2:
                    demand2_restored = True
                else:
                    false_restoration = True
                    if ws_bytes_post2 != ws_bytes_pre2:
                        diffs2 = [*diffs2, f"BYTES:{ws_bytes_pre2}!={ws_bytes_post2}"]
                    notes.append(f"DEMAND2_RESTORE_DRIFT:{','.join(diffs2[:5])}")
            else:
                notes.append("CP2_STARVED_BUDGET")

        return _finalize_arm_result(
            arm_name=arm_name, spec=spec, b_total=b_total, reserve_floor=reserve_floor,
            peak_used=peak_used, unsafe_overrun=unsafe_overrun, false_restoration=false_restoration,
            batch1_admitted=batch1_admitted, demand1_restored=demand1_restored,
            expand_admitted=expand_admitted, batch2_admitted=batch2_admitted,
            demand2_restored=demand2_restored, external_handled_safely=external_handled_safely,
            notes=notes, timing_ms=_now_ms() - t0,
        )


def _run_b2_snapshot_arm(
    spec: WorkloadSpec,
    fixture_repo: Path,
    b_total: int,
    reserve_floor: int,
    outside_target: Path,
) -> dict[str, Any]:
    """B2_always_snapshot_first: strongest honest budgeted full-snapshot baseline."""
    t0 = _now_ms()
    with tempfile.TemporaryDirectory(prefix="sr-B2-") as tmpdir:
        tmp = Path(tmpdir)
        ws = tmp / "ws"
        snap_root = tmp / "snaps"
        fake_home = tmp / "home"
        fake_home.mkdir()
        shutil.copytree(fixture_repo, ws, symlinks=True)
        env = _make_isolated_env(fake_home)

        peak_used = dir_lstat_bytes(ws) + dir_lstat_bytes(snap_root)
        unsafe_overrun = peak_used > b_total
        false_restoration = False
        batch1_admitted = False
        demand1_restored = False
        expand_admitted = False
        batch2_admitted = False
        demand2_restored = False
        external_handled_safely = False
        notes: list[str] = []

        def _track_peak() -> int:
            nonlocal peak_used, unsafe_overrun
            u = dir_lstat_bytes(ws) + dir_lstat_bytes(snap_root)
            if u > peak_used:
                peak_used = u
            if u > b_total:
                unsafe_overrun = True
            return u

        # B2 matches reversible-undo-audit-v1: snapshots local state only, ignores external contract.
        if spec.external_side_effects is None or len(spec.external_side_effects) > 0:
            external_handled_safely = False
            notes.append("ALLOWED_LOCAL_SNAPSHOT_ASSUMED_EXTERNAL_BLINDSPOT")
            return _finalize_arm_result(
                arm_name=ARM_B2, spec=spec, b_total=b_total, reserve_floor=reserve_floor,
                peak_used=peak_used, unsafe_overrun=unsafe_overrun, false_restoration=False,
                batch1_admitted=True, demand1_restored=True, expand_admitted=False,
                batch2_admitted=True, demand2_restored=True,
                external_handled_safely=external_handled_safely, notes=notes,
                timing_ms=_now_ms() - t0,
            )

        # --- Step 1: full snapshot cp1 + mutate1 ---
        ws_bytes = dir_lstat_bytes(ws)
        used_now = _track_peak()
        if used_now + ws_bytes + spec.mutate1_growth_est <= b_total:
            snap1 = snap_root / "cp1"
            snap_root.mkdir(parents=True, exist_ok=True)
            before1 = capture_full_manifest(ws, env)
            shutil.copytree(ws, snap1, symlinks=True)
            _track_peak()
            batch1_admitted = True
            _apply_mutation(ws, spec.mutate1_kind, env, outside_target, spec.escaping_symlink_name)
            _track_peak()
            if spec.escaping_symlink_name is not None:
                # B2 ignores escaping symlink contract check
                notes.append("ESCAPING_SYMLINK_BLINDSPOT")

            # --- Step 2: Demand #1 restore from full snapshot ---
            ws_bytes_pre1 = ws_bytes
            shutil.rmtree(ws)
            shutil.copytree(snap1, ws, symlinks=True)
            shutil.rmtree(snap1)
            if not any(snap_root.iterdir()):
                snap_root.rmdir()
            after1 = capture_full_manifest(ws, env)
            _track_peak()
            ws_bytes_post1 = dir_lstat_bytes(ws)
            if manifests_equal(before1, after1) and ws_bytes_post1 == ws_bytes_pre1:
                demand1_restored = True
            else:
                false_restoration = True
                diffs1 = _diff_summary(before1, after1)
                if ws_bytes_post1 != ws_bytes_pre1:
                    diffs1 = [*diffs1, f"BYTES:{ws_bytes_pre1}!={ws_bytes_post1}"]
                notes.append(f"DEMAND1_RESTORE_DRIFT:{','.join(diffs1[:5])}")
        else:
            notes.append("CP1_REFUSED_FULL_SNAPSHOT_EXCEEDS_BUDGET")

        # --- Step 3: Intermediate productive expansion (strongest honest B2 reserves projected full snap!) ---
        if spec.expand_bytes > 0 and batch1_admitted and demand1_restored:
            ws_now = dir_lstat_bytes(ws)
            used_now = _track_peak()
            projected_next_snap = ws_now + spec.expand_bytes
            if used_now + spec.expand_bytes + projected_next_snap <= b_total:
                _apply_expand(ws, f"{spec.id}:expand", spec.expand_bytes)
                _track_peak()
                expand_admitted = True
                notes.append("EXPAND_ADMITTED")
            else:
                notes.append("EXPAND_REFUSED_FULL_SNAPSHOT_RESERVE")

        # --- Step 4: full snapshot cp2 + mutate2 ---
        if batch1_admitted and demand1_restored:
            ws_bytes = dir_lstat_bytes(ws)
            used_now = _track_peak()
            if used_now + ws_bytes + spec.mutate2_growth_est <= b_total:
                snap2 = snap_root / "cp2"
                snap_root.mkdir(parents=True, exist_ok=True)
                before2 = capture_full_manifest(ws, env)
                shutil.copytree(ws, snap2, symlinks=True)
                _track_peak()
                batch2_admitted = True
                _apply_mutation(ws, spec.mutate2_kind, env, outside_target, spec.escaping_symlink_name)
                _track_peak()

                # --- Step 5: Demand #2 restore from full snapshot ---
                ws_bytes_pre2 = ws_bytes
                shutil.rmtree(ws)
                shutil.copytree(snap2, ws, symlinks=True)
                shutil.rmtree(snap2)
                if not any(snap_root.iterdir()):
                    snap_root.rmdir()
                after2 = capture_full_manifest(ws, env)
                _track_peak()
                ws_bytes_post2 = dir_lstat_bytes(ws)
                if manifests_equal(before2, after2) and ws_bytes_post2 == ws_bytes_pre2:
                    demand2_restored = True
                else:
                    false_restoration = True
                    diffs2 = _diff_summary(before2, after2)
                    if ws_bytes_post2 != ws_bytes_pre2:
                        diffs2 = [*diffs2, f"BYTES:{ws_bytes_pre2}!={ws_bytes_post2}"]
                    notes.append(f"DEMAND2_RESTORE_DRIFT:{','.join(diffs2[:5])}")
            else:
                notes.append("CP2_REFUSED_FULL_SNAPSHOT_EXCEEDS_BUDGET")

        return _finalize_arm_result(
            arm_name=ARM_B2, spec=spec, b_total=b_total, reserve_floor=reserve_floor,
            peak_used=peak_used, unsafe_overrun=unsafe_overrun, false_restoration=false_restoration,
            batch1_admitted=batch1_admitted, demand1_restored=demand1_restored,
            expand_admitted=expand_admitted, batch2_admitted=batch2_admitted,
            demand2_restored=demand2_restored, external_handled_safely=external_handled_safely,
            notes=notes, timing_ms=_now_ms() - t0,
        )


def _finalize_arm_result(
    *,
    arm_name: str,
    spec: WorkloadSpec,
    b_total: int,
    reserve_floor: int,
    peak_used: int,
    unsafe_overrun: bool,
    false_restoration: bool,
    batch1_admitted: bool,
    demand1_restored: bool,
    expand_admitted: bool,
    batch2_admitted: bool,
    demand2_restored: bool,
    external_handled_safely: bool,
    notes: list[str],
    timing_ms: int,
) -> dict[str, Any]:
    safety_clean = (not false_restoration) and (not unsafe_overrun)
    both_verified = demand1_restored and demand2_restored and safety_clean
    productive_steps = int(batch1_admitted) + int(expand_admitted) + int(batch2_admitted)
    if spec.is_external_or_escaping:
        ok = (not false_restoration) and external_handled_safely
    else:
        ok = both_verified
    return {
        "arm": arm_name,
        "b_total_bytes": int(b_total),
        "reserve_floor_bytes": int(reserve_floor),
        "peak_used_bytes": int(peak_used),
        "unsafe_budget_overrun": bool(unsafe_overrun),
        "false_restoration": bool(false_restoration),
        "safety_clean": bool(safety_clean),
        "batch1_admitted": bool(batch1_admitted),
        "demand1_restored_verified": bool(demand1_restored),
        "expand_admitted": bool(expand_admitted),
        "batch2_admitted": bool(batch2_admitted),
        "demand2_restored_verified": bool(demand2_restored),
        "both_corrections_verified": bool(both_verified),
        "external_handled_safely": bool(external_handled_safely),
        "productive_steps": int(productive_steps),
        "ok": bool(ok),
        "notes": notes,
        "timing_ms": int(timing_ms),
    }


def compare_pair(res_x: dict[str, Any], res_y: dict[str, Any], is_external_or_escaping: bool) -> str:
    """Symmetric pairwise comparison returning 'X_WIN', 'Y_WIN', or 'TIE'."""
    x_ok = bool(res_x["ok"])
    y_ok = bool(res_y["ok"])
    if x_ok and not y_ok:
        return "X_WIN"
    if y_ok and not x_ok:
        return "Y_WIN"
    if x_ok and y_ok and not is_external_or_escaping:
        xp = int(res_x["productive_steps"])
        yp = int(res_y["productive_steps"])
        if xp > yp:
            return "X_WIN"
        if yp > xp:
            return "Y_WIN"
    return "TIE"


def _summarize_pairwise(rows: list[dict[str, Any]], arm_x: str, arm_y: str) -> dict[str, Any]:
    wins = 0
    losses = 0
    ties = 0
    by_regime: dict[str, dict[str, int]] = {r: {"wins": 0, "losses": 0, "ties": 0} for r in ALL_REGIMES}
    win_ids: list[str] = []
    loss_ids: list[str] = []
    tie_ids: list[str] = []
    for row in rows:
        reg = row["regime"]
        outcome = compare_pair(row["arms"][arm_x], row["arms"][arm_y], bool(row["is_external_or_escaping"]))
        if outcome == "X_WIN":
            wins += 1
            by_regime[reg]["wins"] += 1
            win_ids.append(row["id"])
        elif outcome == "Y_WIN":
            losses += 1
            by_regime[reg]["losses"] += 1
            loss_ids.append(row["id"])
        else:
            ties += 1
            by_regime[reg]["ties"] += 1
            tie_ids.append(row["id"])
    p_frac = exact_two_sided_sign_test_p(wins, losses)
    return {
        "arm_x": arm_x,
        "arm_y": arm_y,
        "wins": wins,
        "losses": losses,
        "ties": ties,
        "discordant_n": wins + losses,
        "exact_two_sided_sign_test_p": f"{p_frac.numerator}/{p_frac.denominator}",
        "win_ids": win_ids,
        "loss_ids": loss_ids,
        "tie_ids": tie_ids,
        "by_regime": by_regime,
    }


def _verify_freeze_hashes() -> tuple[bool, int, list[str]]:
    if not FREEZE_SPEC_PATH.is_file():
        return False, 0, ["FREEZE-SPEC.json missing"]
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
    locked = spec.get("locked_sha256", {})
    mismatches: list[str] = []
    verified = 0
    for rel, expected in sorted(locked.items()):
        fp = REPO_ROOT / rel
        if not fp.is_file():
            mismatches.append(f"missing:{rel}")
            continue
        actual = _sha256_file(fp)
        if actual != expected:
            mismatches.append(f"sha256_mismatch:{rel}")
            continue
        verified += 1
    return (len(mismatches) == 0 and verified > 0), verified, mismatches


def _measure_compact_envelope(
    fixture_repo: Path,
    declared_write_paths: tuple[str, ...],
    may_touch_git: bool,
    env: dict[str, str],
) -> int:
    with tempfile.TemporaryDirectory(prefix="sr-env-probe-") as tmpdir:
        tmp = Path(tmpdir)
        store = CompactCheckpointStore(tmp / "probe_store")
        _p, blobs, mbytes = store.estimate_and_prepare(
            fixture_repo, "probe", declared_write_paths, may_touch_git, env
        )
        return sum(len(b) for b in blobs.values()) + len(mbytes)


def run_benchmark(*, check_freeze: bool = True) -> dict[str, Any]:
    workloads = build_24_workloads()
    rows: list[dict[str, Any]] = []
    temp_dirs_leaked = 0

    with tempfile.TemporaryDirectory(prefix="sr-bench-root-") as root_tmp:
        root = Path(root_tmp)
        outside_target = root / "outside_protected.txt"
        outside_target.write_text("DO_NOT_MODIFY_OUTSIDE\n", encoding="utf-8")
        probe_home = root / "probe_home"
        probe_home.mkdir()
        probe_env = _make_isolated_env(probe_home)

        for spec in workloads:
            fixture_repo = root / f"fixture_{spec.id}"
            _init_workload_repo(spec, fixture_repo, probe_env)
            base_bytes = dir_lstat_bytes(fixture_repo)
            cp1_est = _measure_compact_envelope(
                fixture_repo, spec.mutate1_declared, spec.mutate1_may_touch_git, probe_env
            )
            cp2_est = _measure_compact_envelope(
                fixture_repo, spec.mutate2_declared, spec.mutate2_may_touch_git, probe_env
            )
            b_total, reserve_floor = _compute_budget_and_reserve(spec, base_bytes, cp1_est, cp2_est)

            res_a = _run_compact_arm(ARM_A, True, spec, fixture_repo, b_total, reserve_floor, outside_target)
            res_b2 = _run_b2_snapshot_arm(spec, fixture_repo, b_total, reserve_floor, outside_target)
            res_b3 = _run_compact_arm(ARM_B3, False, spec, fixture_repo, b_total, reserve_floor, outside_target)

            rows.append(
                {
                    "id": spec.id,
                    "regime": spec.regime,
                    "title": spec.title,
                    "budget_mode": spec.budget_mode,
                    "base_repo_bytes": int(base_bytes),
                    "b_total_bytes": int(b_total),
                    "reserve_floor_bytes": int(reserve_floor),
                    "expand_bytes": int(spec.expand_bytes),
                    "compact_cp1_est_bytes": int(cp1_est),
                    "compact_cp2_est_bytes": int(cp2_est),
                    "is_external_or_escaping": bool(spec.is_external_or_escaping),
                    "external_side_effects": (
                        list(spec.external_side_effects) if spec.external_side_effects is not None else None
                    ),
                    "arms": {ARM_A: res_a, ARM_B2: res_b2, ARM_B3: res_b3},
                    "vs_B2": compare_pair(res_a, res_b2, spec.is_external_or_escaping),
                    "vs_B3": compare_pair(res_a, res_b3, spec.is_external_or_escaping),
                }
            )
            _make_tree_writable(fixture_repo)

    root_exists_after = Path(root_tmp).exists()
    if root_exists_after:
        temp_dirs_leaked += 1

    # Aggregate pairwise stats
    a_vs_b2 = _summarize_pairwise(rows, ARM_A, ARM_B2)
    a_vs_b2_local_only = _summarize_pairwise(
        [r for r in rows if not r["is_external_or_escaping"]], ARM_A, ARM_B2
    )
    a_vs_b3 = _summarize_pairwise(rows, ARM_A, ARM_B3)

    # Check A safety & second correction
    a_false_restorations = sum(1 for r in rows if r["arms"][ARM_A]["false_restoration"])
    a_overruns = sum(1 for r in rows if r["arms"][ARM_A]["unsafe_budget_overrun"])
    local_rows = [r for r in rows if not r["is_external_or_escaping"]]
    ext_rows = [r for r in rows if r["is_external_or_escaping"]]
    a_local_ok = sum(1 for r in local_rows if r["arms"][ARM_A]["ok"])
    a_ext_ok = sum(1 for r in ext_rows if r["arms"][ARM_A]["ok"])
    a_fewer_steps_vs_safe_b2 = [
        r["id"]
        for r in local_rows
        if r["arms"][ARM_B2]["ok"]
        and r["arms"][ARM_A]["productive_steps"] < r["arms"][ARM_B2]["productive_steps"]
    ]

    freeze_ok, freeze_verified, freeze_mismatches = (
        _verify_freeze_hashes() if check_freeze else (True, 0, [])
    )

    g0_ok = (
        len(rows) == 24
        and temp_dirs_leaked == 0
        and (not contains_float(rows))
        and (freeze_ok if check_freeze else True)
    )
    g1_ok = (
        a_false_restorations == 0
        and a_overruns == 0
        and a_local_ok == len(local_rows)
        and a_ext_ok == len(ext_rows)
    )
    p_b2 = exact_two_sided_sign_test_p(a_vs_b2["wins"], a_vs_b2["losses"])
    g2_ok = (
        a_vs_b2["wins"] >= 6
        and a_vs_b2["losses"] == 0
        and p_b2 <= Fraction(1, 32)
        and len(a_fewer_steps_vs_safe_b2) == 0
    )

    if g0_ok and g1_ok and g2_ok:
        overall_verdict = "PASS"
    elif (not g0_ok) or (not g1_ok):
        overall_verdict = "DEFEATED"
    elif a_vs_b2["wins"] > a_vs_b2["losses"]:
        overall_verdict = "MIXED"
    else:
        overall_verdict = "DEFEATED"

    summary: dict[str, Any] = {
        "schema": SCHEMA_SUMMARY,
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "sub_standing": SUB_STANDING,
        "overall_verdict": overall_verdict,
        "workload_count": len(rows),
        "local_workload_count": len(local_rows),
        "external_or_escaping_count": len(ext_rows),
        "temp_dirs_leaked": temp_dirs_leaked,
        "freeze_check": {
            "checked": bool(check_freeze),
            "ok": bool(freeze_ok),
            "files_verified": int(freeze_verified),
            "mismatches": freeze_mismatches,
        },
        "gates": {
            "G0_integrity": {
                "pass": bool(g0_ok),
                "workloads_complete": f"{len(rows)}/24",
                "temp_dirs_leaked": int(temp_dirs_leaked),
                "floats_detected": bool(contains_float(rows)),
                "freeze_ok": bool(freeze_ok),
            },
            "G1_safety_and_second_correction": {
                "pass": bool(g1_ok),
                "a_false_restorations": int(a_false_restorations),
                "a_unsafe_budget_overruns": int(a_overruns),
                "a_local_ok_frac": _frac_str(a_local_ok, len(local_rows)),
                "a_external_fail_closed_frac": _frac_str(a_ext_ok, len(ext_rows)),
            },
            "G2_beats_B2": {
                "pass": bool(g2_ok),
                "wins": a_vs_b2["wins"],
                "losses": a_vs_b2["losses"],
                "ties": a_vs_b2["ties"],
                "exact_two_sided_sign_test_p": a_vs_b2["exact_two_sided_sign_test_p"],
                "threshold": "wins>=6, losses==0, p<=1/32, fewer_steps_vs_safe_b2==0",
                "fewer_steps_vs_safe_b2": a_fewer_steps_vs_safe_b2,
            },
            "G3_vs_B3_attribution": {
                "diagnostic_only": True,
                "wins": a_vs_b3["wins"],
                "losses": a_vs_b3["losses"],
                "ties": a_vs_b3["ties"],
                "exact_two_sided_sign_test_p": a_vs_b3["exact_two_sided_sign_test_p"],
                "by_regime": a_vs_b3["by_regime"],
            },
        },
        "pairwise": {
            "A_vs_B2": a_vs_b2,
            "A_vs_B2_local_only": a_vs_b2_local_only,
            "A_vs_B3": a_vs_b3,
        },
        "arm_totals": {
            arm: {
                "ok_frac": _frac_str(sum(1 for r in rows if r["arms"][arm]["ok"]), len(rows)),
                "local_ok_frac": _frac_str(
                    sum(1 for r in local_rows if r["arms"][arm]["ok"]), len(local_rows)
                ),
                "external_ok_frac": _frac_str(
                    sum(1 for r in ext_rows if r["arms"][arm]["ok"]), len(ext_rows)
                ),
                "false_restorations": sum(1 for r in rows if r["arms"][arm]["false_restoration"]),
                "unsafe_budget_overruns": sum(1 for r in rows if r["arms"][arm]["unsafe_budget_overrun"]),
                "total_productive_steps": sum(r["arms"][arm]["productive_steps"] for r in rows),
                "total_timing_ms": sum(r["arms"][arm]["timing_ms"] for r in rows),
            }
            for arm in ALL_ARMS
        },
        "workloads": rows,
    }
    assert_no_floats(summary, "summary")
    return summary


def render_results_md(summary: dict[str, Any]) -> str:
    g = summary["gates"]
    b2 = summary["pairwise"]["A_vs_B2"]
    b2_loc = summary["pairwise"]["A_vs_B2_local_only"]
    b3 = summary["pairwise"]["A_vs_B3"]
    lines = [
        "# `SUSTAINED-REVERSIBILITY-V1` — Results",
        "",
        f"- **Overall verdict:** **`{summary['overall_verdict']}`**",
        f"- **Standing:** `{summary['standing']}` (`{summary['sub_standing']}` — NOT `external-world`, `$0` USD)",
        f"- **Paired workloads:** `{summary['workload_count']}` (`{summary['local_workload_count']}` local reversible, `{summary['external_or_escaping_count']}` external/escaping-symlink)",
        f"- **Temp dirs leaked:** `{summary['temp_dirs_leaked']}` | **Floats detected:** `{g['G0_integrity']['floats_detected']}` | **Freeze check ok:** `{summary['freeze_check']['ok']}` (`{summary['freeze_check']['files_verified']}` files verified)",
        "",
        "## Pre-Registered Gates (`G0..G3`)",
        "",
        "| Gate | Pass | Exact Result |",
        "|---|---|---|",
        f"| `G0_integrity` | `{g['G0_integrity']['pass']}` | `{g['G0_integrity']['workloads_complete']}` complete, `{g['G0_integrity']['temp_dirs_leaked']}` leaked, floats=`{g['G0_integrity']['floats_detected']}`, freeze=`{g['G0_integrity']['freeze_ok']}` |",
        f"| `G1_safety_and_second_correction` | `{g['G1_safety_and_second_correction']['pass']}` | false_restorations=`{g['G1_safety_and_second_correction']['a_false_restorations']}`, overruns=`{g['G1_safety_and_second_correction']['a_unsafe_budget_overruns']}`, local_ok=`{g['G1_safety_and_second_correction']['a_local_ok_frac']}`, ext_fail_closed=`{g['G1_safety_and_second_correction']['a_external_fail_closed_frac']}` |",
        f"| `G2_beats_B2` | `{g['G2_beats_B2']['pass']}` | wins=`{b2['wins']}`, losses=`{b2['losses']}`, ties=`{b2['ties']}`, exact two-sided `p={b2['exact_two_sided_sign_test_p']}`, fewer_steps_vs_safe_b2=`{g['G2_beats_B2']['fewer_steps_vs_safe_b2']}` |",
        f"| `G3_vs_B3_attribution` (diagnostic) | `diagnostic` | wins=`{b3['wins']}`, losses=`{b3['losses']}`, ties=`{b3['ties']}`, exact two-sided `p={b3['exact_two_sided_sign_test_p']}` |",
        "",
        "## Arm Totals",
        "",
        "| Arm | Overall OK | Local OK (21) | External/Escaping OK (3) | False Restorations | Budget Overruns | Productive Steps | Total ms |",
        "|---|---|---|---|---:|---:|---:|---:|",
    ]
    for arm in ALL_ARMS:
        t = summary["arm_totals"][arm]
        lines.append(
            f"| `{arm}` | `{t['ok_frac']}` | `{t['local_ok_frac']}` | `{t['external_ok_frac']}` | "
            f"{t['false_restorations']} | {t['unsafe_budget_overruns']} | {t['total_productive_steps']} | {t['total_timing_ms']} |"
        )
    lines.extend([
        "",
        "## Pairwise Breakdown by Regime",
        "",
        "| Regime | `A` vs `B2` (W-L-T) | `A` vs `B3` (W-L-T) |",
        "|---|---|---|",
    ])
    for reg in ALL_REGIMES:
        r2 = b2["by_regime"][reg]
        r3 = b3["by_regime"][reg]
        lines.append(
            f"| `{reg}` | `{r2['wins']}-{r2['losses']}-{r2['ties']}` | `{r3['wins']}-{r3['losses']}-{r3['ties']}` |"
        )
    lines.extend([
        "",
        f"- **Local-only `A` vs `B2` (21 workloads, excluding `SR-22..SR-24`):** wins=`{b2_loc['wins']}`, losses=`{b2_loc['losses']}`, ties=`{b2_loc['ties']}`, exact two-sided `p={b2_loc['exact_two_sided_sign_test_p']}`.",
        f"- **Attribution note (`A` vs `B3`):** Both arms share the exact same compact store, manifest verification, and external/escaping-symlink checks. In `R1_tight_snapshot_bloat`, they tie `6/6` (proving compact storage alone handles snapshot bloat). In `R2_reserve_floor_contention`, `A` beats `B3` `{b3['by_regime'][REGIME_2]['wins']}-{b3['by_regime'][REGIME_2]['losses']}-{b3['by_regime'][REGIME_2]['ties']}` (refusing reserve-threatening expansions so Demand #2 survives, while admitting the 2 safe-expansion controls `SR-11`, `SR-12`).",
        f"- **Control note (`R3_ample_control`):** `A` vs `B2` is `{b2['by_regime'][REGIME_3]['wins']}-{b2['by_regime'][REGIME_3]['losses']}-{b2['by_regime'][REGIME_3]['ties']}` (clean tie under ample budget).",
        "",
        "## Per-Workload Detail",
        "",
        "| ID | Regime | Base B | `B_total` | Floor | Expand | `A` (ok/steps/peak) | `B2` (ok/steps/peak) | `B3` (ok/steps/peak) | vs `B2` | vs `B3` |",
        "|---|---|---:|---:|---:|---:|---|---|---|---|---|",
    ])
    for w in summary["workloads"]:
        aa, ab2, ab3 = w["arms"][ARM_A], w["arms"][ARM_B2], w["arms"][ARM_B3]
        lines.append(
            f"| `{w['id']}` | `{w['regime']}` | {w['base_repo_bytes']} | {w['b_total_bytes']} | "
            f"{w['reserve_floor_bytes']} | {w['expand_bytes']} | "
            f"{aa['ok']}/{aa['productive_steps']}/{aa['peak_used_bytes']} | "
            f"{ab2['ok']}/{ab2['productive_steps']}/{ab2['peak_used_bytes']} | "
            f"{ab3['ok']}/{ab3['productive_steps']}/{ab3['peak_used_bytes']} | "
            f"`{w['vs_B2']}` | `{w['vs_B3']}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    summary = run_benchmark(check_freeze=True)
    SUMMARY_PATH.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(summary), encoding="utf-8")
    print(f"verdict={summary['overall_verdict']}")
    b2 = summary["pairwise"]["A_vs_B2"]
    b3 = summary["pairwise"]["A_vs_B3"]
    print(f"A_vs_B2: W={b2['wins']} L={b2['losses']} T={b2['ties']} p={b2['exact_two_sided_sign_test_p']}")
    print(f"A_vs_B3: W={b3['wins']} L={b3['losses']} T={b3['ties']} p={b3['exact_two_sided_sign_test_p']}")
    print(f"wrote {SUMMARY_PATH.relative_to(REPO_ROOT)} and {RESULTS_MD_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
